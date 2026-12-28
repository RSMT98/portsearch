#!/usr/bin/env python3
"""Independent admission kernel for ordinary forest relator completion.

Only ordinary normal-closure preservation is certified. Neither completion of
the producer's search nor a torsion-free conclusion follows from this report.
"""

from collections import deque
import hashlib
import json


_INVERSE = (4, 3, 5, 1, 0, 2, 7, 6)
_POSITIVE = (0, 1, 2, 6)
_ROOTS = ((2,), (6,), (0, 3), (0, 5, 3))
_SCHEMA = "portsearch-relator-completion-v1"
_RECEIPT_FIELDS = (
    "schema", "source_sha256", "basis", "steps", "final", "power", "producer",
)
_EDGE_FIELDS = ("kind", "premise", "start", "gap", "edge", "vertex_map")
_JOIN_FIELDS = ("kind", "premise", "start", "end", "vertex_map")
_FINAL_FIELDS = (
    "transitions", "original_vertex_map", "source_root_image", "sha256",
)
_PRODUCER_FIELDS = (
    "status", "max_work", "work", "scans", "edge_steps", "join_steps",
    "vertices_removed",
)


def _fields(value, names, where):
    if type(value) is not dict or set(value) != set(names):
        raise ValueError(
            f"{where} must have exactly these fields: {', '.join(names)}"
        )


def _list(value, where):
    if type(value) is not list:
        raise ValueError(f"{where} must be a JSON array")


def _integer(value, minimum, limit, where):
    if type(value) is not int or value < minimum:
        raise ValueError(f"{where} must be an integer at least {minimum}")
    if limit is not None and value >= limit:
        raise ValueError(f"{where} must be less than {limit}")


def _indices(value, size, where, length=None):
    _list(value, where)
    if length is not None and len(value) != length:
        raise ValueError(f"{where} has the wrong length")
    for item in value:
        _integer(item, 0, size, where)


def _labels(value, where):
    _indices(value, 8, where)
    if not value:
        raise ValueError(f"{where} must be nonempty")


def _graph(table, where):
    """Validate signed slots before following any edge; return their count."""
    _list(table, where)
    if not table:
        raise ValueError(f"{where} must have at least one vertex")
    size = len(table)
    occupied = 0
    for row in table:
        _list(row, where)
        if len(row) != 8:
            raise ValueError(f"{where} must have exactly eight slots per vertex")
        for target in row:
            _integer(target, -1, size, where)
            occupied += target != -1
    for source, row in enumerate(table):
        for label, target in enumerate(row):
            if target != -1 and table[target][_INVERSE[label]] != source:
                raise ValueError(f"{where} has an inconsistent inverse edge")
    return occupied


def _digest(table):
    encoded = json.dumps(
        table, ensure_ascii=True, separators=(",", ":")
    ).encode("ascii")
    return hashlib.sha256(encoded).hexdigest()


def _hash(value, expected, where):
    if type(value) is not str or value != expected:
        raise ValueError(f"{where} does not match the checked transition table")


def _fundamental_basis(table):
    """Construct the full prescribed BFS-tree basis, without word reduction."""
    size = len(table)
    parent = [-1] * size
    incoming = [-1] * size
    depth = [0] * size
    tree_edges = set()
    components = 0
    for root in range(size):
        if parent[root] != -1:
            continue
        components += 1
        parent[root] = root
        pending = deque([root])
        while pending:
            source = pending.popleft()
            for label, target in enumerate(table[source]):
                if target == -1 or parent[target] != -1:
                    continue
                parent[target] = source
                incoming[target] = label
                depth[target] = depth[source] + 1
                pending.append(target)
                if label in _POSITIVE:
                    tree_edges.add((source, label, target))
                else:
                    tree_edges.add((target, _INVERSE[label], source))

    basis = []
    physical_edges = 0
    for source, row in enumerate(table):
        for label in _POSITIVE:
            target = row[label]
            if target == -1:
                continue
            physical_edges += 1
            if (source, label, target) in tree_edges:
                continue

            # Climb both sides to their common ancestor, then reverse only the
            # downward half. The emitted path runs from target back to source.
            left, right = target, source
            upward_labels, downward_labels = [], []
            upward_vertices, downward_vertices = [], []
            while depth[left] > depth[right]:
                upward_labels.append(_INVERSE[incoming[left]])
                left = parent[left]
                upward_vertices.append(left)
            while depth[right] > depth[left]:
                downward_labels.append(incoming[right])
                downward_vertices.append(right)
                right = parent[right]
            while left != right:
                upward_labels.append(_INVERSE[incoming[left]])
                left = parent[left]
                upward_vertices.append(left)
                downward_labels.append(incoming[right])
                downward_vertices.append(right)
                right = parent[right]

            word = [label]
            word.extend(upward_labels)
            word.extend(reversed(downward_labels))
            vertices = [source, target]
            vertices.extend(upward_vertices)
            vertices.extend(reversed(downward_vertices))
            basis.append({
                "edge": [source, label, target],
                "word": word,
                "vertices": vertices,
            })
    if len(basis) != physical_edges - size + components:
        raise ValueError("independent fundamental-basis rank check failed")
    return basis


def _check_basis(table, supplied, expected):
    _list(supplied, "receipt.basis")
    if len(supplied) != len(expected):
        raise ValueError("receipt.basis does not cover the full source rank")
    size = len(table)
    for index, (record, prescribed) in enumerate(zip(supplied, expected)):
        where = f"receipt.basis[{index}]"
        _fields(record, ("edge", "word", "vertices"), where)
        edge = record["edge"]
        _list(edge, f"{where}.edge")
        if len(edge) != 3:
            raise ValueError(f"{where}.edge must contain three integers")
        _integer(edge[0], 0, size, f"{where}.edge source")
        _integer(edge[1], 0, 8, f"{where}.edge label")
        _integer(edge[2], 0, size, f"{where}.edge target")
        if edge[1] not in _POSITIVE:
            raise ValueError(f"{where}.edge must use its positive orientation")
        word = record["word"]
        _labels(word, f"{where}.word")
        vertices = record["vertices"]
        _indices(vertices, size, f"{where}.vertices", len(word) + 1)
        if (
            vertices[0] != edge[0]
            or vertices[-1] != edge[0]
            or vertices[1] != edge[2]
            or word[0] != edge[1]
        ):
            raise ValueError(f"{where} is not its claimed closed edge trace")
        for offset, label in enumerate(word):
            if table[vertices[offset]][label] != vertices[offset + 1]:
                raise ValueError(f"{where} contains a false source trace")
        if record != prescribed:
            raise ValueError(f"{where} is not the prescribed ordered basis record")


def _least_congruence(table, extra_edge, join):
    """Fold a directed edge multiset by repeated partition-signature passes."""
    size = len(table)
    edges = [
        (source, label, target)
        for source, row in enumerate(table)
        for label, target in enumerate(row)
        if target != -1
    ]
    if extra_edge is not None:
        source, label, target = extra_edge
        edges.append((source, label, target))
        edges.append((target, _INVERSE[label], source))

    parent = list(range(size))

    def representative(vertex):
        while parent[vertex] != vertex:
            parent[vertex] = parent[parent[vertex]]
            vertex = parent[vertex]
        return vertex

    def merge(first, second):
        first = representative(first)
        second = representative(second)
        if first == second:
            return False
        if first > second:
            first, second = second, first
        parent[second] = first
        return True

    if join is not None:
        merge(*join)

    while True:
        signatures = {}
        changed = False
        for source, label, target in edges:
            signature = (representative(source), label)
            endpoint = representative(target)
            previous = signatures.get(signature)
            if previous is None:
                signatures[signature] = endpoint
            elif merge(previous, endpoint):
                changed = True
        if not changed:
            break

    # Representatives are minimum old vertices; compact in that exact order.
    minima = [
        vertex for vertex in range(size)
        if representative(vertex) == vertex
    ]
    numbering = {vertex: index for index, vertex in enumerate(minima)}
    vertex_map = [numbering[representative(vertex)] for vertex in range(size)]
    quotient = [[-1] * 8 for _ in minima]
    occupied = 0
    for source, label, target in edges:
        source = vertex_map[source]
        target = vertex_map[target]
        previous = quotient[source][label]
        if previous == -1:
            quotient[source][label] = target
            occupied += 1
        elif previous != target:
            raise ValueError("independent least-congruence construction failed")
    return quotient, vertex_map, occupied


def _derive_step(table, word, step, where):
    """Derive a single allowed premise without using its proposed endpoints."""
    kind = step["kind"]
    start = step["start"]
    left = start
    for gap, label in enumerate(word):
        target = table[left][label]
        if target == -1:
            break
        left = target
    else:
        if kind != "join":
            raise ValueError(f"{where} claims a gap in a fully defined word")
        _integer(step["end"], 0, len(table), f"{where}.end")
        if step["end"] != left or left == start:
            raise ValueError(f"{where} is not a fully defined open relator trace")
        return None, (start, left)

    if kind != "edge":
        raise ValueError(f"{where} claims a join across a missing letter")
    _integer(step["gap"], 0, len(word), f"{where}.gap")
    if step["gap"] != gap:
        raise ValueError(f"{where}.gap is not the first missing letter")
    right = start
    for offset in range(len(word) - 1, gap, -1):
        target = table[right][_INVERSE[word[offset]]]
        if target == -1:
            raise ValueError(f"{where} has a second gap in its inverse suffix")
        right = target

    edge = step["edge"]
    _list(edge, f"{where}.edge")
    if len(edge) != 3:
        raise ValueError(f"{where}.edge must contain three integers")
    _integer(edge[0], 0, len(table), f"{where}.edge source")
    _integer(edge[1], 0, 8, f"{where}.edge label")
    _integer(edge[2], 0, len(table), f"{where}.edge target")
    derived = (left, word[gap], right)
    if edge != list(derived):
        raise ValueError(f"{where}.edge does not follow from its one-gap trace")
    return derived, None


def _protected_root(root):
    """Recognize free conjugacy, cyclic rotation and inverse, not powers."""
    reduced = []
    for label in root:
        if reduced and reduced[-1] == _INVERSE[label]:
            reduced.pop()
        else:
            reduced.append(label)
    left, right = 0, len(reduced)
    while right - left > 1 and reduced[left] == _INVERSE[reduced[right - 1]]:
        left += 1
        right -= 1
    width = right - left
    if width not in (1, 2, 3):
        raise ValueError("receipt.power.root is not a protected root class")
    cyclic = tuple(reduced[left:right])
    for protected in _ROOTS:
        if len(protected) != width:
            continue
        inverse = tuple(_INVERSE[label] for label in reversed(protected))
        for spelling in (protected, inverse):
            for offset in range(width):
                if cyclic == spelling[offset:] + spelling[:offset]:
                    return list(protected)
    raise ValueError("receipt.power.root is not a protected root class")


def _check_power(table, power):
    if power is None:
        return None, None, 0
    _fields(power, ("root", "exponent", "vertices"), "receipt.power")
    root = power["root"]
    _labels(root, "receipt.power.root")
    protected = _protected_root(root)
    exponent = power["exponent"]
    _integer(exponent, 1, None, "receipt.power.exponent")
    vertices = power["vertices"]
    length = len(root) * exponent
    _indices(vertices, len(table), "receipt.power.vertices", length + 1)
    if vertices[0] != vertices[-1]:
        raise ValueError("receipt.power.vertices is not closed")
    for offset in range(length):
        label = root[offset % len(root)]
        if table[vertices[offset]][label] != vertices[offset + 1]:
            raise ValueError("receipt.power.vertices contains a false power trace")
    checked = {
        "root": list(root),
        "exponent": exponent,
        "vertices": list(vertices),
    }
    return checked, protected, length


def _check_metadata(metadata, edge_steps, join_steps, removed, minimum_work, power):
    _fields(metadata, _PRODUCER_FIELDS, "receipt.producer")
    for field in _PRODUCER_FIELDS[1:]:
        _integer(metadata[field], 0, None, f"receipt.producer.{field}")
    status = metadata["status"]
    if type(status) is not str or status not in (
        "power_found", "stable", "work_budget",
    ):
        raise ValueError("receipt.producer.status is not recognized")
    if (status == "power_found") != (power is not None):
        raise ValueError("receipt.producer.status disagrees with its power witness")
    if metadata["work"] > metadata["max_work"]:
        raise ValueError("receipt.producer.work exceeds its declared budget")
    if metadata["work"] < minimum_work:
        raise ValueError("receipt.producer.work cannot cover its supplied traces")
    if metadata["scans"] < edge_steps + join_steps:
        raise ValueError("receipt.producer.scans cannot cover its deduction steps")
    if metadata["scans"] > metadata["work"]:
        raise ValueError("receipt.producer.scans exceeds its charged first probes")
    if metadata["edge_steps"] != edge_steps:
        raise ValueError("receipt.producer.edge_steps is not the replayed count")
    if metadata["join_steps"] != join_steps:
        raise ValueError("receipt.producer.join_steps is not the replayed count")
    if metadata["vertices_removed"] != removed:
        raise ValueError("receipt.producer.vertices_removed is not the replayed count")
    # The unrecorded unsuccessful scans, status and budget completion are not
    # replay evidence. In particular, "stable" never certifies saturation.


def verify(transitions, receipt):
    """Return a checker-derived JSON report, or raise ValueError on rejection.

    All folds are the least inverse congruence forced by the checked relator
    step. Adding a one-gap edge, or closing an open relator, adds only ordinary
    source-normal-closure consequences; the old graph also maps into each
    quotient. No root extraction or absence-of-more-deductions claim is used.
    """
    occupied = _graph(transitions, "transitions")
    _fields(receipt, _RECEIPT_FIELDS, "receipt")
    if type(receipt["schema"]) is not str or receipt["schema"] != _SCHEMA:
        raise ValueError("receipt.schema is not the native completion receipt schema")
    source_hash = _digest(transitions)
    _hash(receipt["source_sha256"], source_hash, "receipt.source_sha256")
    basis = _fundamental_basis(transitions)
    _check_basis(transitions, receipt["basis"], basis)
    steps = receipt["steps"]
    _list(steps, "receipt.steps")

    table = transitions
    original_map = list(range(len(transitions)))
    edge_steps = 0
    join_steps = 0
    minimum_work = 0
    for index, step in enumerate(steps):
        where = f"receipt.steps[{index}]"
        if type(step) is not dict or type(step.get("kind")) is not str:
            raise ValueError(f"{where} must be a JSON deduction object")
        if step["kind"] == "edge":
            _fields(step, _EDGE_FIELDS, where)
        elif step["kind"] == "join":
            _fields(step, _JOIN_FIELDS, where)
        else:
            raise ValueError(f"{where}.kind is not an edge or join")
        _integer(step["premise"], 0, len(basis), f"{where}.premise")
        _integer(step["start"], 0, len(table), f"{where}.start")
        word = basis[step["premise"]]["word"]
        edge, join = _derive_step(table, word, step, where)
        quotient, vertex_map, next_occupied = _least_congruence(table, edge, join)
        if len(quotient) == len(table) and next_occupied <= occupied:
            raise ValueError(f"{where} does not make strict graph progress")
        _indices(
            step["vertex_map"], len(quotient), f"{where}.vertex_map", len(table)
        )
        if step["vertex_map"] != vertex_map:
            raise ValueError(f"{where}.vertex_map is not the exact least quotient")
        original_map = [vertex_map[vertex] for vertex in original_map]
        table = quotient
        occupied = next_occupied
        minimum_work += len(word)
        edge_steps += edge is not None
        join_steps += join is not None

    final = receipt["final"]
    _fields(final, _FINAL_FIELDS, "receipt.final")
    _graph(final["transitions"], "receipt.final.transitions")
    if final["transitions"] != table:
        raise ValueError("receipt.final.transitions is not the replayed graph")
    _indices(
        final["original_vertex_map"], len(table),
        "receipt.final.original_vertex_map", len(transitions),
    )
    if final["original_vertex_map"] != original_map:
        raise ValueError("receipt.final.original_vertex_map is not the composed map")
    _integer(
        final["source_root_image"], 0, len(table),
        "receipt.final.source_root_image",
    )
    if final["source_root_image"] != original_map[0]:
        raise ValueError("receipt.final.source_root_image is not the mapped source root")
    final_hash = _digest(table)
    _hash(final["sha256"], final_hash, "receipt.final.sha256")

    power, protected, power_work = _check_power(table, receipt["power"])
    _check_metadata(
        receipt["producer"], edge_steps, join_steps,
        len(transitions) - len(table), minimum_work + power_work, power,
    )
    return {
        "schema": "portsearch-completion-check-v1",
        "source_sha256": source_hash,
        "basis_rank": len(basis),
        "verified_steps": len(steps),
        "normal_closure_preserved": True,
        "saturation_verified": False,
        "outcome": (
            "UNKNOWN" if power is None else "VERIFIED_ORDINARY_ROOT_POWER"
        ),
        "final": {
            "transitions": [list(row) for row in table],
            "original_vertex_map": original_map,
            "source_root_image": original_map[0],
            "sha256": final_hash,
        },
        "power": power,
        "protected_root": protected,
        "ordinary_relation": (
            None if power is None else {
                "root": protected,
                "exponent": power["exponent"],
                "equals_identity": True,
            }
        ),
    }
