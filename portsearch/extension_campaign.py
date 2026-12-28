"""Checked k3 extension chains. Only a fresh E012 replay licenses full-scope totals."""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import cache, lru_cache
import gzip
from hashlib import file_digest, sha256
import json
from math import perm
import os
from pathlib import Path
import struct
import subprocess
import tempfile
from time import perf_counter
import zlib

from . import skeleton_campaign as sc
from . import xyw_frontier
from .support import _build_native


_BUFFER = 256 * 1024
_OPEN = struct.Struct('<3x3s6x3s3x6s9s')  # internal x, y; six w and nine z slots
_COUNT = struct.Struct('<Q')
_SELECTED = [3, 4, 5, 9, 10, 11, 15, 16, 17]
_W_SOURCES = bytes((0, 1, 2, 15, 16, 17, 18, 19, 20))


@cache
def _charts():
    _, active = sc._partition()
    return tuple(active)


def _blocks(stream, size=_BUFFER):
    while block := stream.read(size):
        yield block


def _queue_inputs(path, weights):
    # The producer indexes its graph directly. Check the encoding and disjoint
    # chart/attachment order before invoking it, even on an unaudited queue.
    previous = None
    with path.open('rb') as src:
        while row := src.read(19):
            key = row[3:6], row[12:15]
            order = (*key, row[6:12])
            if (len(row) != 19 or key not in weights or (previous and previous >= order)
                    or sorted(row[:9]) != _SELECTED or sorted(row[9:18]) != _SELECTED
                    or not (row[0] < row[1] < row[2] and row[6] < row[7] < row[8]
                            and row[15] < row[16] < row[17])):
                raise ValueError(f'Invalid or overlapping x/y tasks in {path}')
            previous = order
            n = sc._W_OPEN
            if row[18]:
                length = src.read(2)
                n = int.from_bytes(length, 'little')
                if row[18] != 1 or len(length) != 2 or not 0 < n < sc._W_OPEN:
                    raise ValueError(f'Invalid w list length in {path}')
                # The checker also enforces strict tuple order and acyclicity.
                tuples = src.read(6*n)
                if len(tuples) != 6*n or tuples.translate(None, _W_SOURCES):
                    raise ValueError(f'Invalid w sources in {path}')
            yield weights[key], n * sc._Z_OPEN


@lru_cache(maxsize=16384)
def _completions(slots):
    """Independent per-input upper bound for a refinement, by path contraction."""
    free = slots.count(255)
    if not free:
        return 1
    n = 9 - len(slots) + free
    # Only the three common vertices can return to an unused source. Follow
    # their outgoing edges through the matching already validated by replay.
    first = 15 if len(slots) == 6 else 12
    returning = 0
    for i in range(3, 6):
        if slots[i] != 255:
            continue
        while 3 <= i < 6:
            i = slots.find(first + i - 3)
            if i == -1:
                returning += 1
                break
    return (n-returning) * perm(n-1, free-1)


def _resume_inputs(path, weights):
    with path.open('rb') as src:
        for block in _blocks(src, 8192 * _OPEN.size):
            for x, y, w, z in _OPEN.iter_unpack(block):
                yield weights[x, y], _completions(w) * _completions(z)


def _tally(inputs, counts, expected, opened):
    # Native counts are per input, NOT per output leaf. Never multiply one
    # aggregate by a shard-wide weight: stabilizers vary within a block.
    total = remaining = positive = 0
    with counts.open('rb') as stream:
        for weight, bound in inputs:
            data = stream.read(_COUNT.size)
            if len(data) != _COUNT.size or bound <= 0:
                raise ValueError('Missing checker count or empty extension input')
            count, = _COUNT.unpack(data)
            if count > bound:
                raise ValueError('Extension exceeds its input region')
            total += weight * bound
            remaining += weight * count
            positive += count > 0
        if stream.read(1) or total != expected:
            raise ValueError('Extension count stream disagrees with prior frontier')
    records, tail = divmod(opened.stat().st_size, _OPEN.size)
    if tail or not positive <= records <= remaining // sc._NAMES:
        raise ValueError('Inconsistent extension OPEN stream')
    return remaining, records


def _same(left, right, digest=None):
    for block in _blocks(left):
        if right.read(len(block)) != block:
            return False
        if digest is not None:
            digest.update(block)
    return not right.read(1)


def _read_gzip(path, raw, *, compare=False):
    digest = sha256()
    try:
        # gzip.open treats a zero-byte file as an empty decompressed stream.
        if not path.stat().st_size:
            raise ValueError(f'Missing gzip member in {path}')
        with gzip.open(path, 'rb') as src, raw.open('rb' if compare else 'wb') as dst:
            if compare:
                if not _same(dst, src, digest):
                    raise ValueError(f'OPEN stream differs from checker replay: {path}')
            else:
                for block in _blocks(src):
                    digest.update(block)
                    dst.write(block)
    except (EOFError, zlib.error, gzip.BadGzipFile) as exc:
        raise ValueError(f'Corrupt extension stream: {path}') from exc
    return digest.hexdigest()


def _sync(directory):
    fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def _publish(raw, target):
    digest = sha256()
    fd, tmp = tempfile.mkstemp(dir=target.parent, prefix='.writing-')
    try:
        with os.fdopen(fd, 'wb') as file, raw.open('rb') as src:
            with gzip.GzipFile(filename='', fileobj=file, mode='wb', compresslevel=3, mtime=0) as out:
                for block in _blocks(src):
                    digest.update(block)
                    out.write(block)
            file.flush()
            os.fsync(file.fileno())
        os.replace(tmp, target)
        _sync(target.parent)
    finally:
        Path(tmp).unlink(missing_ok=True)
    return digest.hexdigest()


def _rounds(directory):
    if not directory.exists():
        return 0
    streams = {path.name for path in directory.iterdir() if path.name.endswith('.gz')}
    count = sum(not name.endswith('.open.gz') for name in streams)
    for index in range(count):
        for suffix in ('.gz', '.open.gz'):
            name = f'{index:03}{suffix}'
            if name not in streams:
                raise ValueError(f'Missing extension stage file: {directory / name}')
            streams.remove(name)
    # The proof is the commit marker. A crash may leave only its OPEN file;
    # ignore that uncommitted output and replace it on the next publication.
    if streams - {f'{count:03}.open.gz'}:
        raise ValueError(f'Gap in extension chain: {directory}')
    return count


def _native(command, output, proof=None):
    with output.open('wb') as dst:
        result = subprocess.run(command, stdin=proof, stdout=dst, stderr=subprocess.PIPE)
    if result.returncode:
        message = result.stderr.decode(errors='replace').strip()
        raise ValueError(f'Extension failed on {command[1]}: {message or result.returncode}')
    return result.stderr


def _chain(queue, directory, rounds, weights, record, checker, search, scratch):
    inputs = list(_queue_inputs(queue, weights))
    initial = sum(weight * bound for weight, bound in inputs)
    if initial != record['open_named'] or len(inputs) != record['tasks']:
        raise ValueError(f'Wrong initial extension mass: {queue}')
    tasks = queue
    remaining, records = initial, len(inputs)
    proof, counts = scratch / 'proof', scratch / 'counts'
    stages = []
    for index in range(rounds + len(search)):
        new = index >= rounds
        if not records:
            if new:
                break
            raise ValueError(f'Extension stage after closure: {directory}')
        start = perf_counter()
        cert = directory / f'{index:03}.gz'
        frontier = directory / f'{index:03}.open.gz'
        opened = scratch / f'open-{index % 2}'
        stage = {'round': index, 'inputs': records, 'input_named': remaining}
        if new:
            binary, *options = search[index-rounds]
            stage['budgets'] = list(map(int, options))
            command = [binary, tasks, *options, 'resume' if index else 'queue']
            stage['producer'] = json.loads(_native(command, proof))
        else:
            stage['proof_sha256'] = _read_gzip(cert, proof)
        prepared = perf_counter()
        command = [checker, tasks, opened]
        if index:
            command.append('resume')
            inputs = _resume_inputs(tasks, weights)
        with proof.open('rb') as src:
            _native(command, counts, src)
        remaining, records = _tally(inputs, counts, remaining, opened)
        checked = perf_counter()
        if new:
            if not directory.exists():
                directory.mkdir()
                _sync(directory.parent)
            stage['open_sha256'] = _publish(opened, frontier)
            stage['proof_sha256'] = _publish(proof, cert)
        else:
            stage['open_sha256'] = _read_gzip(frontier, opened, compare=True)
        stage.update(open_named=remaining, open_records=records,
                     proof_bytes=proof.stat().st_size, proof_gzip_bytes=cert.stat().st_size,
                     open_gzip_bytes=frontier.stat().st_size,
                     worker_seconds={'search' if new else 'load': prepared-start,
                                     'check': checked-prepared,
                                     'publish' if new else 'compare': perf_counter()-checked})
        stages.append(stage)
        # Always use the current checker's output, never a saved OPEN file.
        tasks = opened
    return {'queue_sha256': record['sha256'], 'tasks': record['tasks'], 'initial_named': initial,
            'open_named': remaining, 'open_records': records, 'written': len(stages)-rounds,
            'stages': stages}


def _campaign(state, manifest, workers, *, regenerated=None, search=(), plan=False, start=0, stop=785):
    active = _charts()
    names = {f'{i:04}.bin': i for i in range(0, len(active), sc._BLOCK)}
    queue, stages = state / 'queue', state / 'stages'
    shards = manifest['shards']
    if (manifest['schema'] != 'portsearch-k3-xyw-frontier-v1' or names.keys() != shards.keys()
            or names.keys() != {path.name for path in queue.glob('*.bin') if path.is_file()}
            or sum(row['open_named'] for row in shards.values()) != manifest['open_named']):
        raise ValueError('Missing or inconsistent extension queue shards')
    if stages.exists():
        for directory in stages.iterdir():
            if directory.name + '.bin' not in names or not directory.is_dir() or directory.is_symlink():
                raise ValueError(f'Unexpected extension directory: {directory}')
    elif search:
        stages.mkdir()
        _sync(state)
    jobs = []
    for name, i in names.items():
        path = queue / name
        directory = stages / path.stem
        rounds = _rounds(directory)
        if not start <= i < stop:
            continue
        jobs.append((path, directory, rounds, i))

    def process(job):
        path, directory, rounds, i = job
        record = shards[path.name]
        if regenerated is not None:
            with path.open('rb') as stored, (regenerated / path.name).open('rb') as fresh:
                if not _same(stored, fresh):
                    raise ValueError(f'Queue differs from regenerated E012 frontier: {path}')
            path = regenerated / path.name
        else:
            with path.open('rb') as src:
                digest = file_digest(src, 'sha256')
            if digest.hexdigest() != record['sha256']:
                raise ValueError(f'Queue differs from generation report: {path}')
        weights = {(bytes(x), bytes(y)): weight * sc._NAMES
                   for x, y, weight in active[i:i+sc._BLOCK]}
        with tempfile.TemporaryDirectory() as tmp:
            remaining = search[rounds:] if plan else search
            result = _chain(path, directory, rounds, weights, record, checker, remaining, Path(tmp))
        return directory.name, result

    checker = _build_native('extension_check', 'extension-check')
    with ThreadPoolExecutor(max_workers=workers) as pool:
        results = dict(pool.map(process, jobs))
    totals = Counter(stage_count=0, checked_inputs=0, proof_bytes=0, proof_gzip_bytes=0, open_gzip_bytes=0)
    seconds, work = Counter(), Counter()
    digest = sha256()
    for name, result in results.items():
        totals.update({k: result[k] for k in ('tasks', 'initial_named', 'open_named', 'open_records', 'written')})
        digest.update(name.encode() + bytes.fromhex(result['queue_sha256']))
        digest.update(struct.pack('<Q', len(result['stages'])))
        totals['stage_count'] += len(result['stages'])
        for stage in result['stages']:
            digest.update(bytes.fromhex(stage['proof_sha256'] + stage['open_sha256']))
            seconds.update(stage['worker_seconds'])
            work.update(stage.get('producer', {}))
            totals['checked_inputs'] += stage['inputs']
            totals.update({k: stage[k] for k in ('proof_bytes', 'proof_gzip_bytes', 'open_gzip_bytes')})
    return {'schema': 'portsearch-k3-extension-v1', 'workers': workers, **totals,
            'extension_excluded': totals['initial_named']-totals['open_named'],
            'worker_seconds': dict(seconds), 'producer': dict(work),
            'sha256': digest.hexdigest(), 'shards': results}


def run(state: Path, *, depth, effort=5, order=0, work=100000, table_rows=0,
        workers=1, start=0, stop=785) -> dict:
    """Append at most one checked stage per selected queue shard, not a full-scope audit."""
    started = perf_counter()
    options = depth, effort, order, work, table_rows
    if (any(type(x) is not int for x in (*options, workers, start, stop)) or workers < 1
            or not 0 <= depth <= 15 or not 0 <= effort <= 40 or not 0 <= order <= 9
            or not 0 <= table_rows <= 65535
            or not 0 <= work < 2**64 or not 0 <= start < stop <= 785
            or start + (-start % sc._BLOCK) >= stop):
        raise ValueError('Invalid extension search bounds')
    state = Path(state)
    with sc._lock(state, False), sc._lock(state / 'queue', True):
        manifest = json.loads((state / 'queue.json').read_bytes())
        search = (_build_native('extension_search', 'extension-search'), *map(str, options))
        result = _campaign(state, manifest, workers, search=(search,), start=start, stop=stop)
        return {**result, 'status': 'CHECKED_PARTIAL_QUEUE' if result['open_named'] else 'CHECKED_EXCLUDED_QUEUE',
                'start': start, 'stop': stop, 'depth': depth, 'effort': effort, 'order': order,
                'work': work, 'table_rows': table_rows, 'elapsed_seconds': perf_counter()-started}


def audit(state: Path, *, base: Path, workers=1) -> dict:
    """Regenerate the entire E012 partition and independently replay all committed stages."""
    if type(workers) is not int or workers < 1:
        raise ValueError('Worker count must be positive')
    started = perf_counter()
    state = Path(state)
    with sc._lock(state, True), sc._lock(state / 'queue', True), tempfile.TemporaryDirectory() as tmp:
        manifest = xyw_frontier.generate(Path(base), Path(tmp), workers)
        result = _campaign(state, manifest, workers, regenerated=Path(tmp))
        remaining = result['open_named']
        if result['initial_named'] != manifest['open_named'] or not 0 <= remaining <= sc._TOTAL:
            raise ValueError('Inconsistent full k3 extension coverage')
        from .persistence import implementation_fingerprint
        return {**result, 'status': 'CHECKED_PARTIAL_FULL_K3' if remaining else 'CHECKED_EXCLUDED_FULL_K3',
                'scope': {'inventory': [3]*7, 'field': 'F2', 'marking': 'phase41', 'girth': 1,
                          'connectivity': 'any', 'goal': 'TF_and_D_nonzero'},
                'proof_level': 'Independent executable replay, not Lean',
                'external_theorem': 'Nielsen–Soelberg Theorem 1.4 (support sum >= 16)',
                'implementation_sha256': implementation_fingerprint(),
                'charts': manifest['charts'], 'xy_processed': manifest['xy_processed'],
                'open_xyw_at_entry': manifest['open_xyw'],
                'skeleton_excluded': sc._TOTAL-manifest['open_named'],
                'raw_named': sc._TOTAL, 'checked_excluded': sc._TOTAL-remaining,
                'base_seconds': manifest['elapsed_seconds'], 'elapsed_seconds': perf_counter()-started}


# Per-shard round number is the restart cursor, not a proof of closure.
# depth, overlap budget, order, split budget per root, Cayley definitions.
_PLAN = ((6, 5, 0, 100000, 0),
         (6, 6, 0, 0, 48),
         (6, 36, 0, 0, 1024),
         (6, 5, 0, 0, 8192),
         (15, 5, 0, 5000, 128))


def solve(state: Path, *, workers=1):
    """Build the partition, run a finite proof portfolio, then audit from disk."""
    from .cli import _write_checkpoint
    started = perf_counter()
    state = Path(state)
    base = state / 'base'
    skeleton = sc.campaign(base, workers=workers, depth=6)
    with sc._lock(state, False):
        manifest_path = state / 'queue.json'
        if not manifest_path.exists():
            manifest = xyw_frontier.generate(base, state / 'queue', workers)
            _write_checkpoint(manifest_path, manifest)
        else:
            manifest = json.loads(manifest_path.read_bytes())
        prepared = perf_counter()
        binary = _build_native('extension_search', 'extension-search')
        search = [(binary, *map(str, options)) for options in _PLAN]
        with sc._lock(state / 'queue', True):
            run_result = _campaign(state, manifest, workers, search=search, plan=True)
    searched = perf_counter()
    verified = audit(state, base=base, workers=workers)
    if verified['sha256'] != run_result['sha256'] or verified['open_named'] != run_result['open_named']:
        raise ValueError('Published extension campaign changed before independent replay')
    return {'audit': verified, 'skeleton': skeleton, 'extensions': run_result,
            'prepare_seconds': prepared-started, 'extension_seconds': searched-prepared,
            'elapsed_seconds': perf_counter()-started}
