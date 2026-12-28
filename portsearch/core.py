"""Proof-producing ordinary common-word folds of fixed-label inverse graphs.

The canonical form classifies the resulting labelled graph, not its group.
Only the separate replayer admits the normal-closure-preservation certificate.
"""

from collections import deque
import hashlib
import json


_INV = (4, 3, 5, 1, 0, 2, 7, 6)
_SCHEMA = "portsearch-core-fold-v1"


def _integer(value, name):
    if type(value) is not int or value < 0:
        raise ValueError(f"{name} must be a nonnegative integer")
    return value


def _graph(transitions):
    if not isinstance(transitions, (list, tuple)) or not transitions:
        raise ValueError("An inverse graph must be a nonempty transition sequence")
    size = len(transitions)
    rows = []
    for row in transitions:
        if not isinstance(row, (list, tuple)) or len(row) != 8:
            raise ValueError("Every transition row must have exactly eight labels")
        if any(type(target) is not int or not -1 <= target < size for target in row):
            raise ValueError("Transition targets must be -1 or valid integer vertices")
        rows.append(tuple(row))
    for vertex, row in enumerate(rows):
        for label, target in enumerate(row):
            if target >= 0 and rows[target][_INV[label]] != vertex:
                raise ValueError("Inverse transitions disagree")
    reached = {0}
    todo = [0]
    for vertex in todo:
        for target in rows[vertex]:
            if target >= 0 and target not in reached:
                reached.add(target)
                todo.append(target)
    if len(reached) != size:
        raise ValueError("The inverse graph must be connected")
    return tuple(rows)


def _encoding(transitions):
    return json.dumps(transitions, separators=(",", ":"), ensure_ascii=True)


def _sha256(text):
    return hashlib.sha256(text.encode("ascii")).hexdigest()


def _tree_word(parents, left, right):
    """Read the signed word between two vertices of a product BFS tree."""
    up, down = [], []
    while parents[left][2] > parents[right][2]:
        previous, label, _ = parents[left]
        up.append(_INV[label])
        left = previous
    while parents[right][2] > parents[left][2]:
        previous, label, _ = parents[right]
        down.append(label)
        right = previous
    while left != right:
        previous, label, _ = parents[left]
        up.append(_INV[label])
        left = previous
        previous, label, _ = parents[right]
        down.append(label)
        right = previous
    up.extend(reversed(down))
    return up


def _common_word(transitions, budget):
    """Return one witness, or an exact scan/budget result, counting discoveries.

    Storage grows with states actually visited, never with the square of the
    input size in advance. Both projections are checked; a repeated second
    coordinate supplies a witness with the two factors interchanged.
    """
    size = len(transitions)
    parents = {}
    for first in range(size):
        for second in range(size):
            start = first * size + second
            if first == second or start in parents:
                continue
            if len(parents) == budget:
                return None, len(parents), False
            parents[start] = (-1, -1, 0)
            todo = deque([start])
            first_projection, second_projection = {}, {}
            while todo:
                state = todo.popleft()
                left, right = divmod(state, size)
                earlier = first_projection.get(left)
                if earlier is not None:
                    return {
                        "word": _tree_word(parents, earlier, state),
                        "closed_start": left,
                        "open_start": earlier % size,
                        "open_end": right,
                    }, len(parents), True
                first_projection[left] = state
                earlier = second_projection.get(right)
                if earlier is not None:
                    return {
                        "word": _tree_word(parents, earlier, state),
                        "closed_start": right,
                        "open_start": earlier // size,
                        "open_end": left,
                    }, len(parents), True
                second_projection[right] = state
                depth = parents[state][2] + 1
                for label in range(8):
                    target_left = transitions[left][label]
                    target_right = transitions[right][label]
                    if target_left < 0 or target_right < 0:
                        continue
                    target = target_left * size + target_right
                    if target in parents:
                        continue
                    if len(parents) == budget:
                        return None, len(parents), False
                    parents[target] = (state, label, depth)
                    todo.append(target)
    return None, len(parents), True


def _quotient(transitions, left, right):
    """Queue-based least inverse-port congruence, independent of the checker."""
    size = len(transitions)
    parent = list(range(size))
    weights = [1] * size
    ports = [list(row) for row in transitions]

    def find(vertex):
        while parent[vertex] != vertex:
            parent[vertex] = parent[parent[vertex]]
            vertex = parent[vertex]
        return vertex

    pending = deque([(left, right)])
    while pending:
        left, right = pending.popleft()
        left, right = find(left), find(right)
        if left == right:
            continue
        if weights[left] < weights[right]:
            left, right = right, left
        parent[right] = left
        weights[left] += weights[right]
        for label, target in enumerate(ports[right]):
            if target < 0:
                continue
            previous = ports[left][label]
            if previous < 0:
                ports[left][label] = target
            else:
                pending.append((previous, target))
    # First occurrence is the minimum old vertex of each class.
    classes = {}
    vertex_map = []
    for vertex in range(size):
        root = find(vertex)
        if root not in classes:
            classes[root] = len(classes)
        vertex_map.append(classes[root])
    quotient = tuple(
        tuple(-1 if target < 0 else vertex_map[target] for target in ports[root])
        for root in classes
    )
    return quotient, vertex_map


def _canonicalize(transitions):
    """Minimum signed-label BFS encoding over all roots, with labels fixed."""
    size = len(transitions)
    best, best_map = None, None
    for root in range(size):
        vertex_map = [-1] * size
        vertex_map[root] = 0
        order = [root]
        for vertex in order:
            for target in transitions[vertex]:
                if target >= 0 and vertex_map[target] < 0:
                    vertex_map[target] = len(order)
                    order.append(target)
        encoded = tuple(
            tuple(-1 if target < 0 else vertex_map[target] for target in transitions[vertex])
            for vertex in order
        )
        if best is None or encoded < best:
            best, best_map = encoded, vertex_map
    return best, best_map


def fold_core(transitions, max_product_states=200000, max_merges=None):
    """Produce a finite ordinary-fold receipt without modifying the input.

    ``max_product_states`` bounds product-state discoveries across all searches,
    including unsuccessful partial searches. ``max_merges`` bounds common-word
    witness steps, not the additional identifications forced by congruence.
    A partial receipt is still replayable but is not a saturation certificate.
    Canonicalization changes only vertex names and the choice of loop basepoint;
    it never permutes, inverts, or removes generator labels.
    """
    max_product_states = _integer(max_product_states, "max_product_states")
    if max_merges is not None:
        max_merges = _integer(max_merges, "max_merges")
    current = _graph(transitions)
    source_sha256 = _sha256(_encoding(current))
    original_map = list(range(len(current)))
    steps = []
    product_states = searches = witness_letters = 0
    while True:
        if max_merges is not None and len(steps) == max_merges:
            status = "merge_budget"
            break
        searches += 1
        witness, visited, complete = _common_word(
            current, max_product_states - product_states
        )
        product_states += visited
        if witness is None:
            status = "stable" if complete else "product_state_budget"
            break
        current, vertex_map = _quotient(
            current, witness["open_start"], witness["open_end"]
        )
        original_map = [vertex_map[vertex] for vertex in original_map]
        witness_letters += len(witness["word"])
        steps.append(witness)
    canonical, canonical_map = _canonicalize(current)
    original_map = [canonical_map[vertex] for vertex in original_map]
    key = _encoding(canonical)
    return {
        "schema": _SCHEMA,
        "source_sha256": source_sha256,
        "steps": steps,
        "core": {"transitions": [list(row) for row in canonical]},
        "original_vertex_map": original_map,
        "source_root_image": original_map[0],
        "canonical_key": key,
        "canonical_sha256": _sha256(key),
        "producer": {
            "status": status,
            "completed": status == "stable",
            "max_product_states": max_product_states,
            "max_merges": max_merges,
            "product_states": product_states,
            "searches": searches,
            "merges": len(steps),
            "witness_letters": witness_letters,
            "vertices_removed": len(original_map) - len(canonical),
        },
    }
