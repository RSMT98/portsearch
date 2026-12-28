"""Propose ordinary core-power exclusions, or UNKNOWN, for odd complete B graphs.

A returned certificate still needs independent ``verify_B_exclusion`` replay.
Neither a certificate nor failure to find one classifies torsion-freeness.
"""

from .core import fold_core
from .model import ROOTS, TYPES


_PORT_TYPES = {
    sum(1 << label for label in ports): typ for typ, ports in enumerate(TYPES)
}


def _require_odd_complete_B(transitions):
    if not isinstance(transitions, (list, tuple)) or not transitions:
        raise ValueError("A complete B graph needs a nonempty transition sequence")
    size = len(transitions)
    selected = 0
    for row in transitions:
        if not isinstance(row, (list, tuple)) or len(row) != 8:
            raise ValueError("Every B transition row must have eight labels")
        mask = 0
        for label, target in enumerate(row):
            if type(target) is not int or not -1 <= target < size:
                raise ValueError("B transition targets must be -1 or integer vertices")
            if target != -1:
                mask |= 1 << label
        typ = _PORT_TYPES.get(mask)
        if typ is None:
            raise ValueError("The source is not a complete B-port graph")
        selected += typ in (1, 3, 5)
    if selected % 2 != 1:
        raise ValueError("Core-power exclusion requires an odd selected-vertex count")
    # fold_core independently validates inverse edges and connectedness.


def _root_cycle(transitions, root):
    """Find a cycle in the partial word action; this is producer code only."""
    size = len(transitions)
    action = [-1] * size
    for start in range(size):
        vertex = start
        for label in root:
            vertex = transitions[vertex][label]
            if vertex == -1:
                break
        action[start] = vertex
    state = bytearray(size)
    for start in range(size):
        if state[start]:
            continue
        chain = []
        vertex = start
        while vertex != -1 and state[vertex] == 0:
            state[vertex] = 1
            chain.append(vertex)
            vertex = action[vertex]
        if vertex != -1 and state[vertex] == 1:
            exponent = 1
            following = action[vertex]
            while following != vertex:
                exponent += 1
                following = action[following]
            vertices = [vertex]
            for _ in range(exponent):
                for label in root:
                    vertex = transitions[vertex][label]
                    vertices.append(vertex)
            return exponent, vertices
        for vertex in chain:
            state[vertex] = 2
    return None


def propose_exclusion(transitions, max_product_states=200000, max_merges=None):
    """Return a replayable core-power certificate, or ``None`` meaning UNKNOWN.

    Only complete, connected inverse B-port graphs with odd total multiplicity
    of types 1, 3 and 5 are supported. Uniform inventories are not required.
    No B type is assigned to any folded vertex. Partial-budget folds are usable
    whenever their checked core already contains a protected-root power.
    """
    _require_odd_complete_B(transitions)
    fold = fold_core(
        transitions, max_product_states=max_product_states, max_merges=max_merges
    )
    transitions = fold["core"]["transitions"]
    for root in ROOTS:
        cycle = _root_cycle(transitions, root)
        if cycle is not None:
            exponent, vertices = cycle
            return {
                "kind": "core_power",
                "fold": fold,
                "root": list(root),
                "exponent": exponent,
                "vertices": vertices,
            }
    return None
