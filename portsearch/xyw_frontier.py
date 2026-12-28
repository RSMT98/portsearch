"""Materialize the disjoint uniform B(3) frontier from checked v1 + v3 trees."""

from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import struct
import tempfile
from time import perf_counter

from . import skeleton_campaign as sc
from .support import _build_native


def _tools():
    return (_build_native('skeleton_check', 'xyw-check'),
            _build_native('xyw_decode', 'xyw-decode'))


def _load(path, magic):
    try:
        depth, proof = sc._read(path, magic)
    except FileNotFoundError as exc:
        raise ValueError(f'Missing frontier source: {path}') from exc
    if depth != 6 or not proof:
        raise ValueError(f'Expected a nonempty depth-six shard: {path}')
    return proof


def _records(command, proof, report):
    # The independent decoder walks the tree, not the producer's frontier.
    # Compare every graph AND every open count before using any of its tuples.
    data = sc._run(command, proof)
    if not data.startswith(report):
        raise ValueError('Decoded x/y graph or w count disagrees with skeleton replay')
    offset = len(report)
    view = memoryview(data)
    for graph, n in struct.iter_unpack('<18sI', report):
        if 0 < n < sc._W_OPEN:
            end = offset + 6*n
            yield graph, n, view[offset:end]
            offset = end
        else:
            yield graph, n, None
    if offset != len(data):
        raise ValueError('Wrong number of decoded w tuples')


def _extract(state, start, rows, checker, decoder):
    base = _load(state / f'xyw-v1-{start:04}.gz', sc._MAGIC)
    extra = _load(state / f'singleton-v3-{start:04}.gz', sc._SINGLETON)
    reports = []
    count, units, whole, weights = sc._audit(checker, rows, base, on_report=reports.append)
    closed, removed = sc._refinement(checker, extra, whole, weights, 'singleton',
                                     on_report=reports.append)
    original = _records([decoder], base, reports[0])
    refined = _records([decoder, 'singleton'], extra, reports[1])
    tasks = full = choices = mass = 0
    output = bytearray()
    for index, (graph, n, tuples) in enumerate(original):
        if n == sc._W_OPEN:
            replacement, n, tuples = next(refined)
            if graph != replacement:
                raise ValueError('Wrong refinement order')
        if not n:
            continue
        tasks += 1
        choices += n
        mass += rows[index // sc._PAIRINGS][2] * n
        output.extend(graph)
        if n == sc._W_OPEN:
            full += 1
            output.append(0)
        else:
            output.extend(struct.pack('<BH', 1, n))
            output.extend(tuples)
    if next(refined, None) is not None or tasks != count - closed or mass != units - removed:
        raise ValueError('Materialized frontier disagrees with checked coverage')
    return output, {'tasks': tasks, 'whole': full, 'partial': tasks-full, 'open_xyw': choices,
                    'open_named': mass * sc._NAMES * sc._Z_OPEN, 'bytes': len(output)}


def shard(state: Path, start: int) -> bytes:
    """Return one checked block in chart/attachment order; no header or padding.

    Each task is 18 x/y source bytes followed by a zero for all acyclic w,
    or a one, a little-endian uint16 count and that many six-source tuples
    in lexicographic order (targets 6, 7, 8, 15, 16, 17).
    """
    if type(start) is not int or start < 0 or start % sc._BLOCK:
        raise ValueError('Invalid frontier shard start')
    state = Path(state)
    with sc._lock(state, True):
        _, active = sc._partition()
        if start >= len(active):
            raise ValueError('Invalid frontier shard start')
        data, _ = _extract(state, start, active[start:start+sc._BLOCK], *_tools())
        return bytes(data)


def _publish(path, data):
    descriptor, tmp = tempfile.mkstemp(dir=path.parent, prefix=path.name + '.')
    try:
        with os.fdopen(descriptor, 'wb') as file:
            file.write(data)
            file.flush()
            os.fsync(file.fileno())
        os.replace(tmp, path)
    finally:
        Path(tmp).unlink(missing_ok=True)


def generate(state: Path, dest: Path, workers: int = 1) -> dict:
    """Replay the full source once and atomically publish each block, even empty ones."""
    if type(workers) is not int or workers < 1:
        raise ValueError('Worker count must be positive')
    started = perf_counter()
    state, dest = Path(state), Path(dest)
    dest.mkdir(parents=True, exist_ok=True)
    with sc._lock(state, True), sc._lock(dest, False):
        charts, active = sc._partition()
        tools = _tools()

        def process(start):
            name = f'{start:04}.bin'
            data, record = _extract(state, start, active[start:start+sc._BLOCK], *tools)
            _publish(dest / name, data)
            record['sha256'] = sha256(data).hexdigest()
            return name, record

        with ThreadPoolExecutor(max_workers=workers) as pool:
            shards = dict(pool.map(process, range(0, len(active), sc._BLOCK)))
        directory = os.open(dest, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(directory)
        finally:
            os.close(directory)
        totals = {key: sum(record[key] for record in shards.values())
                  for key in ('tasks', 'whole', 'partial', 'open_xyw', 'open_named', 'bytes')}
        return {'schema': 'portsearch-k3-xyw-frontier-v1', 'charts': charts,
                'cycle_free_charts': len(active), 'xy_processed': len(active) * sc._PAIRINGS,
                'raw_named': sc._TOTAL, **totals, 'shards': shards, 'workers': workers,
                'elapsed_seconds': perf_counter()-started}
