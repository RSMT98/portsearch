"""Girth-only Hall lookahead on a fixed, fully discovered vertex inventory.

``lookahead_pairs`` counts allowed pairs in domain rows actually constructed.
A zero row can end a label check before its other rows are constructed.
All search and distance caches are local to one invocation.
"""

from __future__ import annotations

from collections.abc import MutableMapping
from typing import TYPE_CHECKING, Any

from .model import INV, POS, TYPES

if TYPE_CHECKING:
    from .model import Graph


_COUNTERS = (
    "lookahead_calls",
    "lookahead_labels",
    "lookahead_pairs",
    "lookahead_cuts",
)


def _vertices(mask: int) -> list[int]:
    result = []
    while mask:
        bit = mask & -mask
        result.append(bit.bit_length() - 1)
        mask ^= bit
    return result


def _certificate(
    label: int,
    sources: list[int],
    neighbors: int,
    stats: MutableMapping[str, int] | None,
) -> dict[str, Any]:
    if stats is not None:
        stats["lookahead_cuts"] += 1
    return {
        "kind": "hall",
        "label": label,
        "sources": sources,
        "neighbors": _vertices(neighbors),
    }


def _deficiency(rows: list[tuple[int, int]]) -> tuple[list[int], int] | None:
    """Return the alternating reachable sets on the first failed augmentation."""
    rows.sort(key=lambda row: (row[1].bit_count(), row[0]))
    size = len(rows)
    matched: dict[int, int] = {}
    queue = [0] * size
    parent_source = [-1] * size
    parent_target = [-1] * size
    for start in range(size):
        queue[0] = start
        head, tail = 0, 1
        seen_targets = 0
        augmented = False
        while head < tail and not augmented:
            current = queue[head]
            head += 1
            options = rows[current][1] & ~seen_targets
            while options:
                bit = options & -options
                options ^= bit
                seen_targets |= bit
                target = bit.bit_length() - 1
                owner = matched.get(target)
                if owner is None:
                    while True:
                        matched[target] = current
                        if current == start:
                            break
                        target = parent_target[current]
                        current = parent_source[current]
                    augmented = True
                    break
                # Each matched source owns just one target. Since targets are
                # visited once, their owners enter this queue at most once.
                queue[tail] = owner
                tail += 1
                parent_source[owner] = current
                parent_target[owner] = target
        if not augmented:
            sources = sorted(rows[queue[index]][0] for index in range(tail))
            return sources, seen_targets
    return None


def find_obstruction(
    graph: Graph,
    girth: int,
    mode: str = "hall",
    max_ports: int = 64,
    stats: MutableMapping[str, int] | None = None,
) -> dict[str, Any] | None:
    """Certify an impossible remaining label matching, or return ``None``.

    ``empty`` checks zero rows and columns only; ``hall`` additionally checks
    general Hall deficiencies. Labels with more than ``max_ports`` remaining
    source ports are skipped. A skipped or feasible relaxation is inconclusive,
    not evidence that the graph has a valid simultaneous completion.
    """
    if mode not in ("empty", "hall"):
        raise ValueError("Lookahead mode must be 'empty' or 'hall'")
    if type(girth) is not int or girth < 1:
        raise ValueError("Girth must be a positive integer")
    if type(max_ports) is not int or max_ports < 1:
        raise ValueError("max_ports must be a positive integer")
    if (
        girth == 1
        or len(graph.types) != sum(graph.inventory)
        or graph.complete
    ):
        return None
    if stats is not None:
        for key in _COUNTERS:
            stats[key] = stats.get(key, 0)
        stats["lookahead_calls"] += 1

    adjacency = graph.adj
    free: list[list[int]] = [[] for _ in INV]
    for vertex, kind in enumerate(graph.types):
        for label in TYPES[kind]:
            if adjacency[vertex][label] < 0:
                free[label].append(vertex)
    labels = sorted(
        (len(free[label]), label)
        for label in POS
        if 0 < len(free[label]) <= max_ports
    )
    if not labels:
        return None

    radius = girth - 2
    near_masks: dict[int, int] = {}
    seen = [0] * len(adjacency) if radius else []
    queue = [0] * len(adjacency) if radius else []
    stamp = 0

    def near(source: int) -> int:
        nonlocal stamp
        if not radius:
            return 1 << source
        cached = near_masks.get(source)
        if cached is not None:
            return cached
        stamp += 1
        seen[source] = stamp
        queue[0] = source
        head, tail, layer_end = 0, 1, 1
        depth = 0
        mask = 1 << source
        while depth < radius and head < tail:
            while head < layer_end:
                current = queue[head]
                head += 1
                for neighbor in adjacency[current]:
                    if neighbor >= 0 and seen[neighbor] != stamp:
                        seen[neighbor] = stamp
                        mask |= 1 << neighbor
                        queue[tail] = neighbor
                        tail += 1
            layer_end = tail
            depth += 1
        near_masks[source] = mask
        return mask

    for _, label in labels:
        if stats is not None:
            stats["lookahead_labels"] += 1
        target_mask = 0
        for target in free[INV[label]]:
            target_mask |= 1 << target
        rows = []
        union = pairs = 0
        empty_source = None
        for source in free[label]:
            domain = target_mask & ~near(source)
            rows.append((source, domain))
            union |= domain
            pairs += domain.bit_count()
            if not domain:
                empty_source = source
                break
        if stats is not None:
            stats["lookahead_pairs"] += pairs
        if empty_source is not None:
            return _certificate(label, [empty_source], 0, stats)
        if union != target_mask:
            return _certificate(label, free[label], union, stats)
        if mode == "hall":
            failed = _deficiency(rows)
            if failed is not None:
                sources, neighbors = failed
                return _certificate(label, sources, neighbors, stats)
    return None
