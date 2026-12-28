"""Bounded ordinary relator completion with independent, forest-aware receipts."""

from collections import deque
import hashlib
import json
from time import perf_counter


INV = (4, 3, 5, 1, 0, 2, 7, 6)
POS = (0, 1, 2, 6)
ROOTS = ((2,), (6,), (0, 3), (0, 5, 3))


class _Limit(Exception):
    pass


class _Work:
    def __init__(self, maximum):
        self.maximum = maximum
        self.used = 0
        self.scans = 0

    def edge(self, table, vertex, label):
        if self.used == self.maximum:
            raise _Limit
        self.used += 1
        return table[vertex][label]


def _graph(value):
    if not isinstance(value, (list, tuple)) or not value:
        raise ValueError("A source must be a nonempty transition sequence")
    size = len(value)
    rows = []
    for row in value:
        if not isinstance(row, (list, tuple)) or len(row) != 8:
            raise ValueError("Every source row needs eight fixed-label entries")
        if any(type(target) is not int or not -1 <= target < size for target in row):
            raise ValueError("A source target must be -1 or an integer vertex")
        rows.append(tuple(row))
    for source, row in enumerate(rows):
        for label, target in enumerate(row):
            if target >= 0 and rows[target][INV[label]] != source:
                raise ValueError("Source inverse edges disagree")
    return tuple(rows)


def _sha(table):
    return hashlib.sha256(
        json.dumps(table, separators=(",", ":"), ensure_ascii=True).encode("ascii")
    ).hexdigest()


def _physical(source, label, target):
    return (source, label, target) if label in POS else (target, INV[label], source)


def _tree_path(start, end, parents, labels, depth):
    left, right = start, end
    up, down = [], []
    left_vertices, right_vertices = [left], [right]
    while left != right:
        if depth[left] >= depth[right]:
            up.append(INV[labels[left]])
            left = parents[left]
            left_vertices.append(left)
        else:
            down.append(labels[right])
            right = parents[right]
            right_vertices.append(right)
    return up + down[::-1], left_vertices + right_vertices[-2::-1]


def _basis(table):
    size = len(table)
    parents, labels, depth = [-1] * size, [-1] * size, [0] * size
    tree_edges = set()
    for root in range(size):
        if parents[root] != -1:
            continue
        parents[root] = root
        todo = [root]
        for source in todo:
            for label, target in enumerate(table[source]):
                if target >= 0 and parents[target] == -1:
                    parents[target] = source
                    labels[target] = label
                    depth[target] = depth[source] + 1
                    tree_edges.add(_physical(source, label, target))
                    todo.append(target)
    result = []
    for source, row in enumerate(table):
        for label in POS:
            target = row[label]
            if target < 0 or (source, label, target) in tree_edges:
                continue
            word, vertices = _tree_path(target, source, parents, labels, depth)
            result.append({
                "edge": [source, label, target],
                "word": [label] + word,
                "vertices": [source] + vertices,
            })
    return result


def _scan(table, word, start, work):
    left = start
    for offset, label in enumerate(word):
        target = work.edge(table, left, label)
        if offset == 0:
            work.scans += 1
        if target == -1:
            right = start
            for suffix in range(len(word) - 1, offset, -1):
                right = work.edge(table, right, INV[word[suffix]])
                if right == -1:
                    return None
            return {"kind": "edge", "gap": offset, "edge": [left, label, right]}
        left = target
    if left != start:
        return {"kind": "join", "end": left}
    return None


def _force(table, step):
    """Augment port rows and take their least congruence by a union queue."""
    size = len(table)
    ports = [list(row) for row in table]
    parents, weights = list(range(size)), [1] * size
    pending = deque()

    def find(vertex):
        while parents[vertex] != vertex:
            parents[vertex] = parents[parents[vertex]]
            vertex = parents[vertex]
        return vertex

    if step["kind"] == "join":
        pending.append((step["start"], step["end"]))
    else:
        source, label, target = step["edge"]
        for source, label, target in (
            (source, label, target), (target, INV[label], source)
        ):
            previous = ports[source][label]
            if previous == -1:
                ports[source][label] = target
            else:
                pending.append((previous, target))
    while pending:
        left, right = pending.popleft()
        left, right = find(left), find(right)
        if left == right:
            continue
        if weights[left] < weights[right]:
            left, right = right, left
        parents[right] = left
        weights[left] += weights[right]
        for label, target in enumerate(ports[right]):
            if target == -1:
                continue
            previous = ports[left][label]
            if previous == -1:
                ports[left][label] = target
            else:
                pending.append((previous, target))
    names = {}
    image = []
    for vertex in range(size):
        representative = find(vertex)
        if representative not in names:
            names[representative] = len(names)
        image.append(names[representative])
    quotient = tuple(
        tuple(-1 if target == -1 else image[target] for target in ports[representative])
        for representative in names
    )
    return quotient, image


def _power(table, work):
    size = len(table)
    for root in ROOTS:
        action = [-1] * size
        for start in range(size):
            vertex = start
            for label in root:
                vertex = work.edge(table, vertex, label)
                if vertex == -1:
                    break
            action[start] = vertex
        state = bytearray(size)
        for start in range(size):
            if state[start]:
                continue
            vertex, chain = start, []
            while vertex != -1 and state[vertex] == 0:
                state[vertex] = 1
                chain.append(vertex)
                vertex = action[vertex]
            if vertex != -1 and state[vertex] == 1:
                exponent, cursor = 1, action[vertex]
                while cursor != vertex:
                    exponent += 1
                    cursor = action[cursor]
                vertices = [vertex]
                for _ in range(exponent):
                    for label in root:
                        vertex = work.edge(table, vertex, label)
                        vertices.append(vertex)
                return {"root": list(root), "exponent": exponent, "vertices": vertices}
            for vertex in chain:
                state[vertex] = 2
    return None


def produce(transitions, max_work=200000, telemetry=None):
    """Return an ordinary-consequence receipt; a null power remains UNKNOWN."""
    if type(max_work) is not int or max_work < 0:
        raise ValueError("max_work must be a nonnegative integer")
    if telemetry is not None and type(telemetry) is not dict:
        raise ValueError("telemetry must be a caller-owned dictionary")
    began = perf_counter()
    current = _graph(transitions)
    source_sha = _sha(current)
    source_size = len(current)
    basis = _basis(current)
    basis_seconds = perf_counter() - began
    original_image = list(range(source_size))
    work = _Work(max_work)
    steps = []
    power = None
    deduction_seconds = power_seconds = 0.0
    while True:
        try:
            start = perf_counter()
            try:
                power = _power(current, work)
            finally:
                power_seconds += perf_counter() - start
            if power is not None:
                status = "power_found"
                break
            start = perf_counter()
            try:
                step = None
                for premise, record in enumerate(basis):
                    for vertex in range(len(current)):
                        step = _scan(current, record["word"], vertex, work)
                        if step is not None:
                            step.update(premise=premise, start=vertex)
                            break
                    if step is not None:
                        break
                if step is None:
                    status = "stable"
                    break
                following, image = _force(current, step)
                old_slots = sum(target >= 0 for row in current for target in row)
                new_slots = sum(target >= 0 for row in following for target in row)
                if len(following) > len(current) or (
                    len(following) == len(current) and new_slots <= old_slots
                ):
                    raise RuntimeError("A deduction failed the no-growth progress invariant")
                step["vertex_map"] = image
                original_image = [image[vertex] for vertex in original_image]
                current = following
                steps.append(step)
            finally:
                deduction_seconds += perf_counter() - start
        except _Limit:
            status = "work_budget"
            break
    receipt = {
        "schema": "portsearch-relator-completion-v1",
        "source_sha256": source_sha,
        "basis": basis,
        "steps": steps,
        "final": {
            "transitions": [list(row) for row in current],
            "original_vertex_map": original_image,
            "source_root_image": original_image[0],
            "sha256": _sha(current),
        },
        "power": power,
        "producer": {
            "status": status, "max_work": max_work, "work": work.used,
            "scans": work.scans,
            "edge_steps": sum(step["kind"] == "edge" for step in steps),
            "join_steps": sum(step["kind"] == "join" for step in steps),
            "vertices_removed": source_size - len(current),
        },
    }
    if telemetry is not None:
        telemetry.update(
            source_basis_seconds=basis_seconds,
            deduction_seconds=deduction_seconds,
            power_scan_seconds=power_seconds,
            total_seconds=perf_counter() - began,
        )
    return receipt


def propose_exclusion(transitions, max_work=200000):
    """Propose a physical-source packet; the caller must independently admit it."""
    receipt = produce(transitions, max_work=max_work)
    if receipt["power"] is None:
        return None
    return {"kind": "deduction_power", "receipt": receipt}
