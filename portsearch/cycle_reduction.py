"""Bounded discovery of ordinary, marked presentation equivalences.

Only the relation graph changes. Keep the physical B graph and its factor
words; the reduced graph is not a B matching. Admit a packet only through
``cycle_verify.verify_cycle_reduction``. A search stop is not a proof of
irreducibility, absence of torsion, or nonvanishing.
"""

from collections import Counter, deque

from .core import _quotient, _tree_word
from .model import INV, POS, physical_edge
from .verify import verify_graph
from .words import fingerprint

DEFAULT_MAX_STEPS = 4096
DEFAULT_PAIR_BUDGET = 200_000


def _lift(rows, start, word):
    edges = Counter()
    vertex = start
    for label in word:
        target = rows[vertex][label]
        edges[physical_edge(vertex, label, target)] += 1
        vertex = target
    return edges


def _cycle(rows, left, right, word):
    a, b = _lift(rows, left, word), _lift(rows, right, word)
    for first, second, starts in ((a, b, [left, right]), (b, a, [right, left])):
        for edge, count in first.items():
            if count == 1 and edge not in second:
                return {"kind": "equal_closed_lifts", "starts": starts,
                        "word": word, "remove_edge": list(edge)}
    return None  # In particular, do not remove a power on its own evidence.


def _witness(rows, active, budget):
    """Search ordered off-diagonal pairs, charging even incomplete components.

    A repeated coordinate gives a closed and an open lift; a non-tree edge
    gives two closed lifts. Swapping the two factors gives the same choices,
    so we needn't start another search in the transposed component.
    """
    n = len(rows)
    parents = {}
    for i in active:
        for j in active:
            if i >= j or i*n + j in parents or j*n + i in parents:
                continue
            if len(parents) == budget:
                return None, budget, "pair_budget"
            root = i*n + j
            parents[root] = (-1, -1, 0)
            queue = deque([root])
            first, second = {i: root}, {j: root}
            while queue:
                state = queue.popleft()
                u, v = divmod(state, n)
                parent, incoming, depth = parents[state]
                for label, x in enumerate(rows[u]):
                    y = rows[v][label]
                    if x < 0 or y < 0:
                        continue
                    target = x*n + y
                    if target in parents:
                        # Read each chord once, in its positive direction. A
                        # parallel edge need not be the reverse tree edge.
                        if label not in POS or (target == parent and INV[label] == incoming):
                            continue
                        word = [label] + _tree_word(parents, target, state)
                        step = _cycle(rows, u, v, word)
                        if step:
                            return step, len(parents), None
                        continue
                    if len(parents) == budget:
                        return None, budget, "pair_budget"
                    parents[target] = (state, label, depth + 1)
                    if x in first or y in second:
                        if x in first:
                            earlier = first[x]
                            closed, start, end = x, earlier % n, y
                        else:
                            earlier = second[y]
                            closed, start, end = y, earlier // n, x
                        return {"kind": "ordinary_fold", "closed_start": closed,
                                "open_start": start, "open_end": end,
                                "word": _tree_word(parents, earlier, target)}, len(parents), None
                    first[x] = second[y] = target
                    queue.append(target)
    return None, len(parents), "no_witness_found"


def _degrees(rows):
    active = {}
    leaves = deque()
    for vertex, row in enumerate(rows):
        degree = sum(target >= 0 for target in row)
        if degree:
            active[vertex] = degree
        if degree == 1:
            leaves.append(vertex)
    return active, leaves


def reduce_cycles(graph_dump, *, max_steps=DEFAULT_MAX_STEPS, pair_budget=DEFAULT_PAIR_BUDGET):
    """Return a JSON proof proposal for a partial or complete physical graph.

    ``max_steps`` counts individual deletions and closed/open witnesses.
    Each such witness includes *all* forced inverse-port folds, even at the
    last step. ``pair_budget`` counts product states discovered cumulatively
    across all searches. Leaf pruning uses no pairs. All step coordinates
    refer to the current immersed graph; folds number classes in order of
    first occurrence. Deletions leave isolated vertices in place.
    """
    for name, value in (("max_steps", max_steps), ("pair_budget", pair_budget)):
        if type(value) is not int or value < 0:
            raise ValueError(f"{name} must be a nonnegative integer")
    graph = verify_graph(graph_dump)
    source = fingerprint(graph.dump())
    rows = graph.adj  # Private working copy constructed by input validation.
    image = list(range(len(rows)))
    active, leaves = _degrees(rows)
    steps = []
    pairs = 0
    while len(steps) < max_steps:
        if leaves:
            vertex = leaves.popleft()
            if vertex not in active:  # Both ends of a one-edge tree were queued.
                continue
            label = next(a for a, v in enumerate(rows[vertex]) if v >= 0)
            edge = physical_edge(vertex, label, rows[vertex][label])
            step = {"kind": "leaf", "vertex": vertex, "remove_edge": list(edge)}
        else:
            step, used, status = _witness(rows, active, pair_budget - pairs)
            pairs += used
            if step is None:
                break
        steps.append(step)
        if step["kind"] == "ordinary_fold":
            quotient, names = _quotient(rows, step["open_start"], step["open_end"])
            rows = [list(row) for row in quotient]
            image = [names[v] for v in image]
            active, leaves = _degrees(rows)
            continue
        label, u, v = step["remove_edge"]
        rows[u][label] = rows[v][INV[label]] = -1
        for vertex in (u, v):  # A loop contributes two different germs.
            active[vertex] -= 1
            if active[vertex] == 1:
                leaves.append(vertex)
            elif not active[vertex]:
                del active[vertex]
    else:
        status = "step_budget"
    edges = [[label, u, row[label]] for label in POS
             for u, row in enumerate(rows) if row[label] >= 0]
    return {
        "schema": "portsearch-cycle-reduction-v1", "source_sha256": source,
        "steps": steps, "vertex_map": image,
        "reduced_graph": {"vertices": len(rows), "edges": edges},
        "producer": {"max_steps": max_steps, "pair_budget": pair_budget,
                     "pairs_examined": pairs, "status": status},
    }
