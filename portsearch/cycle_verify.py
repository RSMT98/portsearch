"""Literal replay of marked, ordinary graph-presentation equivalences.

The relators are labels of all closed paths in *all* components, imposed
in one free group. A closed lift supplies a relator even in a different
component from the other lift. An open lift with that spelling licenses
identifying its endpoints: the only added generator of the fundamental
group is represented by that path, already trivial modulo the relators.
Ordinary inverse-port folds then preserve the closed-label normal closure.

For deletion, cutting the first lift at its unique crossing gives a path
between the edge endpoints avoiding that edge. Choose a spanning forest
avoiding it. The first lift contains the one extra fundamental generator
exactly once, and its label still occurs on the second lift. Hence no
relator is lost. A leaf contributes only freely cancelling excursions.
Neither argument extracts roots or assumes torsion-freeness.
"""

from .verify import _fields, _fingerprint, _integer, _INV, _physical, _POS, _word, verify_graph


def _array(value, name, size=None):
    if type(value) is not list or (size is not None and len(value) != size):
        raise ValueError(f"Invalid array in {name}")
    return value


def _edge(rows, value):
    label, u, v = _array(value, "edge", 3)
    _integer(label, "Edge label", maximum=7)
    _integer(u, "Edge source", maximum=len(rows) - 1)
    _integer(v, "Edge target", maximum=len(rows) - 1)
    if label not in _POS or rows[u][label] != v or rows[v][_INV[label]] != u:
        raise ValueError("Not a current positive relation edge")
    return label, u, v


def _lift(rows, start, end, word, removed=None):
    vertex = _integer(start, "Lift start", maximum=len(rows) - 1)
    _integer(end, "Lift end", maximum=len(rows) - 1)
    crossings = 0
    for label in word:
        target = rows[vertex][label]
        if target == -1:
            raise ValueError("A lift traverses a missing relation edge")
        if removed is not None and _physical(label, vertex, target) == removed:
            crossings += 1
        vertex = target
    if vertex != end:
        raise ValueError("A lift does not reach its stated endpoint")
    return crossings


def _fold(rows, start, end):
    """Least deterministic quotient, replayed from the original signed germs.

    Only a collision of two equal-label germs in an already proved block
    can add another identification. Index one destination per such label.
    Move the smaller block, so each vertex changes owners at most log2(n)
    times. Then rebuild the entire image from the input, not the index.
    """
    owner = list(range(len(rows)))
    blocks = {}  # Non-singleton owner -> (members, destination index)
    pending = [(start, end)]
    while pending:
        u, v = pending.pop()
        a, b = owner[u], owner[v]
        if a == b:
            continue
        if b in blocks and (a not in blocks or len(blocks[b][0]) > len(blocks[a][0])):
            a, b = b, a
        if a not in blocks:
            blocks[a] = ([a], rows[a].copy())
        members, destinations = blocks[a]
        moved = blocks.pop(b)[0] if b in blocks else (b,)
        members.extend(moved)
        for u in moved:
            owner[u] = a
        for u in moved:
            for label, target in enumerate(rows[u]):
                if target < 0:
                    continue
                previous = destinations[label]
                if previous < 0:
                    destinations[label] = target
                elif owner[previous] != owner[target]:
                    pending.append((previous, target))

    names = {}
    for u, block in enumerate(owner):
        owner[u] = names.setdefault(block, len(names))
    result = [[-1] * 8 for _ in names]
    for u, row in enumerate(rows):
        output = result[owner[u]]
        for label, v in enumerate(row):
            if v >= 0:
                if output[label] not in (-1, owner[v]):
                    raise ValueError("Incomplete ordinary inverse-port closure")
                output[label] = owner[v]
    return result, owner


def _output(rows, image, packet):
    claimed = _array(packet["vertex_map"], "vertex map", len(image))
    for i, v in enumerate(claimed):
        if _integer(v, "Vertex image") != image[i]:
            raise ValueError("The claimed map is not the proved ordinary quotient")
    reduced = packet["reduced_graph"]
    _fields(reduced, ("vertices", "edges"), "reduced relation graph")
    if _integer(reduced["vertices"], "Reduced vertex count") != len(rows):
        raise ValueError("Wrong vertex count in the reduced graph")
    # Check every signed germ, not just the supplied positive edge subset.
    edges = _array(reduced["edges"], "reduced edges")
    previous = None
    for value in edges:
        edge = _edge(rows, value)
        if previous is not None and edge <= previous:
            raise ValueError("Reduced edges must be distinct and sorted")
        previous = edge
    germs = 0
    for u, row in enumerate(rows):
        for label, v in enumerate(row):
            if v >= 0:
                if rows[v][_INV[label]] != u:
                    raise ValueError("Reduced graph is not immersed")
                germs += 1
    if germs != 2 * len(edges):
        raise ValueError("The reduced graph omits relation edges")
    return len(edges)


def _producer_status(producer, steps, minimum_pairs):
    # An external literal proof may omit discovery telemetry by setting it
    # to null. Neither counters nor stop reasons are mathematical evidence.
    if producer is None:
        return None
    _fields(producer, ("max_steps", "pair_budget", "pairs_examined", "status"), "producer")
    limit = _integer(producer["max_steps"], "Step budget", minimum=steps)
    budget = _integer(producer["pair_budget"], "Pair budget")
    pairs = _integer(producer["pairs_examined"], "Examined pairs",
                     minimum=minimum_pairs, maximum=budget)
    status = producer["status"]
    if status not in ("step_budget", "pair_budget", "no_witness_found"):
        raise ValueError("Unknown cycle search stop reason")
    if (status == "step_budget") != (steps == limit) or (status == "pair_budget" and pairs != budget):
        raise ValueError("The reported search stop disagrees with the budgets")
    return status


def verify_cycle_reduction(graph_dump, packet):
    """Verify a v1 packet, raising ValueError on an invalid source or proof.

    Witnesses use the current vertex names and signed letters. Immersion
    determines every traversed edge uniquely, including its orientation.
    The summary certifies only equivalence to the specified physical source,
    never completeness of the producer's discovery procedure.
    """
    graph = verify_graph(graph_dump)
    _fields(packet, ("schema", "source_sha256", "steps", "vertex_map", "reduced_graph", "producer"),
            "cycle reduction")
    if packet["schema"] != "portsearch-cycle-reduction-v1":
        raise ValueError("Unsupported cycle reduction schema")
    if packet["source_sha256"] != _fingerprint(graph.dump()):
        raise ValueError("The reduction is bound to another physical graph")
    rows = graph.adj
    image = list(range(len(rows)))
    steps = _array(packet["steps"], "reduction steps")
    cycles = leaves = folds = traversals = 0
    for step in steps:
        if type(step) is not dict or step.get("kind") not in (
            "leaf", "equal_closed_lifts", "ordinary_fold"
        ):
            raise ValueError("Unsupported ordinary reduction rule")
        kind = step["kind"]
        if kind == "leaf":
            _fields(step, ("kind", "vertex", "remove_edge"), "leaf deletion")
            edge = _edge(rows, step["remove_edge"])
            v = _integer(step["vertex"], "Leaf", maximum=len(rows) - 1)
            if v not in edge[1:] or sum(t >= 0 for t in rows[v]) != 1:
                raise ValueError("A leaf must have exactly the claimed incident edge")
            leaves += 1
        else:
            if kind == "ordinary_fold":
                _fields(step, ("kind", "word", "closed_start", "open_start", "open_end"), "ordinary fold")
            else:
                _fields(step, ("kind", "word", "starts", "remove_edge"), "equal-cycle deletion")
            word = _word(_array(step["word"], "lift word"), nonempty=True)
            traversals += 2 * len(word)
            if kind == "ordinary_fold":
                closed, start, end = step["closed_start"], step["open_start"], step["open_end"]
                _lift(rows, closed, closed, word)
                _lift(rows, start, end, word)
                if start == end:
                    raise ValueError("An ordinary fold needs distinct open endpoints")
                rows, names = _fold(rows, start, end)
                image = [names[v] for v in image]
                folds += 1
                continue
            edge = _edge(rows, step["remove_edge"])
            a, b = _array(step["starts"], "closed lift starts", 2)
            if a == b or _lift(rows, a, a, word, edge) != 1 or _lift(rows, b, b, word, edge) != 0:
                raise ValueError("Deletion requires one crossing in the first lift and none in the second")
            cycles += 1
        label, u, v = edge
        rows[u][label] = rows[v][_INV[label]] = -1
    remaining = _output(rows, image, packet)
    status = _producer_status(packet["producer"], len(steps), 2*folds + cycles)
    return {
        "conclusion": "IDENTICAL_CLOSED_LABEL_NORMAL_CLOSURE",
        "source_sha256": packet["source_sha256"], "generator_maps": "identity",
        "original_vertices": len(graph.types), "original_edges": len(graph.edges),
        "remaining_vertices": len(rows), "remaining_edges": remaining,
        "equal_cycle_deletions": cycles, "leaf_deletions": leaves,
        "ordinary_folds": folds, "literal_lift_steps": traversals,
        "immersed": True, "producer_status": status, "group_status": "UNKNOWN",
        "transport": "fixed_source_presentation_only",
    }
