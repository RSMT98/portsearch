"""Disjoint full-scope k3 coverage. A missing shard is always open work."""

from collections import Counter
from contextlib import contextmanager
from concurrent.futures import ThreadPoolExecutor
import fcntl
import gzip
from itertools import combinations, permutations
from math import factorial, perm
import os
from pathlib import Path
import struct
import subprocess
import tempfile
from time import perf_counter
import zlib

from .skeleton import attachments, charts
from .skeleton_verify import verify_charts
from .support import _build_native

_MAGIC = b'portsearch-k3-xyw-v1\n'
_REFINEMENT = b'portsearch-k3-character-v2\n'
_SINGLETON = b'portsearch-k3-singleton-v3\n'
_BLOCK = 5
_PAIRINGS = 2400
_W_OPEN = perm(9, 6) * 6 // 9
_Z_OPEN = factorial(9) * 6 // 9
# Type 0,2,6 names, then the three unassigned w targets of type 4.
_NAMES = factorial(3)**4
_TOTAL = factorial(9)**4


def _cycle(sources, start):
    # Only types 1 and 3 can lie on pure x and pure y cycles respectively.
    for i in range(3):
        v = start + i
        for _ in range(3):
            if not start <= v < start + 3:
                break
            v = sources[v-start]
        else:
            if start <= v < start + 3:
                return True
    return False


def _inputs(rows):
    data = bytearray()
    for x, y, _ in rows:
        domain = (3, 4, 5, 9, 10, 11, 15, 16, 17)
        left = [v for v in domain if v not in x]
        right = [v for v in domain if v not in y]
        for xs, ys in attachments(3, x, y):
            data.extend(v for v in left if v not in xs)
            data.extend(x + xs + ys + y)
            data.extend(v for v in right if v not in ys)
    return data


def _run(command, data):
    process = subprocess.run(command, input=data, capture_output=True)
    if process.returncode:
        raise ValueError(f'Native skeleton worker exited {process.returncode}: '
                         + process.stderr[-1000:].decode(errors='replace'))
    return process.stdout


def _audit(checker, rows, proof, *, on_report=None):
    # The checker echoes the graph it actually proved. Bind the stream, in
    # order, to the full product of two independently enumerated injections.
    report = _run([checker], proof)
    if len(report) != 22 * _PAIRINGS * len(rows):
        raise ValueError('Missing or extra x/y cases')
    selected = {3, 4, 5, 9, 10, 11, 15, 16, 17}
    offset = count = mass = 0
    whole = bytearray()
    weights = []
    for x, y, weight in rows:
        X, Y = selected.difference(x), selected.difference(y)
        tails = [bytes(p + y + tuple(sorted(Y.difference(p)))) for p in permutations(sorted(Y), 3)]
        for xs in combinations(sorted(X), 3):
            start = bytes(tuple(sorted(X.difference(xs))) + x + xs)
            for tail in tails:
                if not report.startswith(start + tail, offset):
                    raise ValueError('Wrong x/y graph or attachment order')
                remaining, = struct.unpack_from('<I', report, offset + 18)
                if remaining > _W_OPEN:
                    raise ValueError('Invalid open w count')
                if remaining == _W_OPEN:
                    whole.extend(start + tail)
                    weights.append(weight)
                count += bool(remaining)
                mass += remaining * weight
                offset += 22
    if on_report is not None:
        on_report(report)
    return count, mass, whole, weights


def _refinement(checker, data, whole, weights, mode='refine', *, on_report=None):
    report = _run([checker, mode], data)
    if len(report) != 22 * len(weights):
        raise ValueError('Missing or extra character refinements')
    closed = removed = 0
    for i, (graph, remaining) in enumerate(struct.iter_unpack('<18sI', report)):
        if not whole.startswith(graph, i * 18) or remaining > _W_OPEN:
            raise ValueError('Wrong refinement scope or count')
        closed += not remaining
        removed += (_W_OPEN-remaining)*weights[i]
    if on_report is not None:
        on_report(report)
    return closed, removed


def _publish(path, depth, data, magic=_MAGIC):
    descriptor, tmp = tempfile.mkstemp(dir=path.parent, prefix=path.name + '.')
    try:
        with os.fdopen(descriptor, 'wb') as file:
            with gzip.GzipFile(filename='', mode='wb', fileobj=file, compresslevel=3, mtime=0) as out:
                out.write(magic + bytes([depth]))
                out.write(data)
            file.flush()
            os.fsync(file.fileno())
        os.replace(tmp, path)
        directory = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(directory)
        finally:
            os.close(directory)
    finally:
        Path(tmp).unlink(missing_ok=True)


def _read(path, magic=_MAGIC):
    try:
        with gzip.open(path, 'rb') as file:
            if file.read(len(magic)) != magic:
                raise ValueError('Wrong skeleton shard version')
            depth = file.read(1)
            if not depth or depth[0] > 6:
                raise ValueError('Invalid skeleton shard depth')
            return depth[0], file.read()
    except (EOFError, zlib.error, gzip.BadGzipFile) as exc:
        raise ValueError(f'Corrupt skeleton shard: {path}') from exc


def _partition():
    catalogue = list(charts(3))
    verify_charts(3, catalogue)
    active = [row for row in catalogue if not (_cycle(row[0], 3) or _cycle(row[1], 9))]
    # Independent cycle count: six chains ending outside the common three
    # vertices, including chains with no interior vertex, per label.
    if sum(row[2] for row in active) != (perm(9, 3) * 6 // 9)**2:
        raise ValueError('Inconsistent pure-cycle reduction')
    return len(catalogue), active


@contextmanager
def _lock(state, reading):
    directory = os.open(state, os.O_RDONLY | os.O_DIRECTORY)
    try:
        mode = fcntl.LOCK_SH if reading else fcntl.LOCK_EX
        fcntl.flock(directory, mode | fcntl.LOCK_NB)
        yield
    finally:
        os.close(directory)


def campaign(state, *, workers=1, depth=None, limit=None):
    """Publish at most limit new/deepened shards, or audit only if depth=None."""
    if type(workers) is not int or workers < 1:
        raise ValueError('Worker count must be positive')
    if depth is not None and (type(depth) is not int or not 0 <= depth <= 6):
        raise ValueError('Expected a w depth from 0 to 6')
    if limit is not None and (type(limit) is not int or limit < 0):
        raise ValueError('Shard limit must be nonnegative')
    started = perf_counter()
    state = Path(state)

    if depth is not None:
        state.mkdir(parents=True, exist_ok=True)
    with _lock(state, depth is None):
        total, active = _partition()
        checker = _build_native('skeleton_check', 'xyw-check')
        producer = None if depth is None else _build_native('skeleton_search', 'xyw-search')
        jobs = []
        pending = mass = 0
        for start in range(0, len(active), _BLOCK):
            rows = active[start:start+_BLOCK]
            path = state / f'xyw-v1-{start:04}.gz'
            delta = state / f'singleton-v3-{start:04}.gz'
            previous = state / f'character-v2-{start:04}.gz'
            old = -1
            if path.exists():
                with gzip.open(path, 'rb') as file:
                    header = file.read(len(_MAGIC)+1)
                    if len(header) != len(_MAGIC)+1 or header[:-1] != _MAGIC or header[-1] > 6:
                        raise ValueError('Invalid skeleton shard header')
                    old = header[-1]
            if (delta.exists() or previous.exists()) and old != 6:
                raise ValueError('Refinement without a depth-six base shard')
            update = depth is not None and limit != 0 and (
                old < depth or (depth == 6 and not delta.exists()))
            if update and limit is not None:
                limit -= 1
            if old < 0 and not update:
                pending += len(rows)
                mass += sum(row[2] for row in rows) * _PAIRINGS * _W_OPEN
            else:
                jobs.append((path, delta, rows, update, old, previous))

        def process(job):
            path, delta, rows, update, old, previous = job
            begin = perf_counter()
            replace = update and old < depth
            if replace:
                data = _run([producer, str(depth)], _inputs(rows))
                level = depth
            else:
                level, data = _read(path)
            produced = perf_counter()
            count, units, whole, weights = _audit(checker, rows, data)
            checked = perf_counter()
            prepare, replay = produced-begin, checked-produced
            if replace:
                _publish(path, level, data)
            saved = perf_counter()-checked
            size = path.stat().st_size
            latest = update or delta.exists()
            refine = level == 6 and (latest or previous.exists())
            if refine:
                begin = perf_counter()
                if update:
                    extra = _run([producer, '7'], whole)
                else:
                    if not latest:
                        delta = previous
                    version, extra = _read(delta, _SINGLETON if latest else _REFINEMENT)
                    if version != 6:
                        raise ValueError('Invalid refinement depth')
                produced = perf_counter()
                closed, removed = _refinement(checker, extra, whole, weights,
                                              'singleton' if latest else 'refine')
                checked = perf_counter()
                prepare += produced-begin
                replay += checked-produced
                count -= closed
                units -= removed
                if update:
                    _publish(delta, level, extra, _SINGLETON)
                saved += perf_counter()-checked
                size += delta.stat().st_size
            return level, count, units, size, prepare, replay, saved, refine, refine and latest

        levels = Counter()
        open_xy = size = refined = singleton = 0
        preparation = replay = persistence = 0.0
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for level, count, units, nbytes, build, check, save, refine, latest in pool.map(process, jobs):
                singleton += latest
                refined += refine
                levels[level] += 1
                open_xy += count
                mass += units
                size += nbytes
                preparation += build
                replay += check
                persistence += save
        remaining = mass * _NAMES * _Z_OPEN
        return {'schema': 'portsearch-k3-xyw-audit-v3',
                'status': 'CHECKED_PARTIAL_FULL_K3' if remaining else 'CHECKED_EXCLUDED_FULL_K3',
                'charts': total, 'cycle_free_charts': len(active), 'unprocessed_charts': pending,
                'xy_processed': (len(active)-pending)*_PAIRINGS, 'xy_with_open_w': open_xy,
                'shards_by_requested_depth': dict(levels), 'written': sum(job[3] for job in jobs),
                'character_refinements': refined, 'singleton_refinements': singleton,
                'raw_named': _TOTAL, 'checked_excluded': _TOTAL-remaining, 'open_named': remaining,
                'workers': workers, 'shard_bytes': size, 'elapsed_seconds': perf_counter()-started,
                'worker_seconds': {'prepare_or_load': preparation, 'replay': replay, 'publish': persistence}}


def z_tail(initial, state, *, audit=False):
    """Cover the nine z ports for one fixed named x/y/w matching."""
    from .verify import verify_graph
    graph = verify_graph(initial)
    if (graph.inventory != (3,)*7 or list(graph.types) != [v//3 for v in range(21)]
            or len(initial['edges']) != 27):
        raise ValueError('Expected a type-ordered uniform k3 graph with exactly x/y/w fixed')
    domains = ((4, range(9)), (3, (6, 7, 8, 9, 10, 11, 18, 19, 20)),
               (7, (6, 7, 8, 15, 16, 17, 12, 13, 14)))
    incoming = [graph.adj[v][port] for port, targets in domains for v in targets]
    if -1 in incoming:
        raise ValueError('Missing fixed x/y/w edge')
    row = bytes(incoming)
    state = Path(state)
    magic = b'portsearch-k3-z-v1\n'
    if audit:
        version, data = _read(state, magic)
        if version != 0:
            raise ValueError('Invalid z-tail header')
    else:
        if state.exists():
            raise ValueError('Choose a new z proof path or use k3-z-audit')
        data = _run([_build_native('skeleton_search', 'xyw-search'), 'z'], row)
    report = _run([_build_native('skeleton_check', 'xyw-check'), 'z'], data)
    if len(report) != 31 or report[:27] != row:
        raise ValueError('Wrong z-tail scope')
    remaining = int.from_bytes(report[27:], 'little')
    if not audit:
        state.parent.mkdir(parents=True, exist_ok=True)
        _publish(state, 0, data, magic)
    return {'schema': 'portsearch-k3-z-audit-v1', 'raw_named': factorial(9),
            'checked_excluded': factorial(9)-remaining, 'open_named': remaining,
            'status': 'CHECKED_PARTIAL_Z' if remaining else 'CHECKED_EXCLUDED_Z'}
