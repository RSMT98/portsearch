"""Mutable partial port graph; vertex names are assigned on first discovery.

The alphabet is the Phase41--43 convention, not the earlier port pilot's:
``x, y, z, y^-1, x^-1, z^-1, w, w^-1``.
"""

from collections.abc import Sequence
from dataclasses import dataclass

INV = (4, 3, 5, 1, 0, 2, 7, 6)
POS = (0, 1, 2, 6)
TYPES = (
    (2, 4, 6),
    (0, 1, 4, 5),
    (3, 4, 7),
    (0, 1, 2, 3),
    (2, 5, 7),
    (0, 1, 6, 7),
    (3, 5, 6),
)
ROOTS = ((2,), (6,), (0, 3), (0, 5, 3))
_MASKS = tuple(sum(1 << label for label in ports) for ports in TYPES)


def physical_edge(u: int, label: int, v: int) -> tuple[int, int, int]:
    """Return (positive label, source, target), preserving loop labels."""
    return (label, u, v) if label in POS else (INV[label], v, u)


@dataclass(slots=True)
class _Undo:
    u: int
    label: int
    v: int
    cursor: int
    created: bool = False


class Graph:
    """A port matching with O(1) edge insertion/removal and no branch copies.

    ``types=None`` starts connected canonical growth at one type-0 vertex.
    Explicit ``types`` supports general partial-graph fixtures and scanners;
    it does not assert connectedness.
    """

    def __init__(self, k: int | None, types: Sequence[int] | None = None, *,
                 inventory: Sequence[int] | None = None):
        if inventory is None:
            if type(k) is not int or k <= 0 or k % 2 == 0:
                raise ValueError("k must be a positive odd integer")
            inventory = (k,) * 7
        else:
            if k is not None:
                raise ValueError("Explicit inventory requires k=None")
            if not isinstance(inventory, (list, tuple)) or len(inventory) != 7:
                raise ValueError("Inventory must have seven nonnegative counts")
            if any(type(n) is not int or n < 0 for n in inventory) or not any(inventory):
                raise ValueError("Inventory counts must be nonnegative integers, not all zero")
            for label in POS:
                if sum(n * ((label in ports) - (INV[label] in ports))
                       for n, ports in zip(inventory, TYPES)):
                    raise ValueError("Inventory does not balance signed ports")
        self.k = k
        self.inventory = tuple(inventory)
        self.types: list[int] = []
        self.adj: list[list[int]] = []
        self.counts = [0] * 7
        self.edges: list[tuple[int, int, int]] = []
        self.edge_depth: dict[tuple[int, int, int], int] = {}
        self._open: list[int] = []
        self._history: list[_Undo] = []
        self._cursor = 0
        for vertex_type in ((0,) if types is None else types):
            if type(vertex_type) is not int or not 0 <= vertex_type < 7:
                raise ValueError("vertex types must be integers from 0 through 6")
            if self.counts[vertex_type] >= self.inventory[vertex_type]:
                raise ValueError("partial graph exceeds a type quota")
            self._append_vertex(vertex_type)

    def _append_vertex(self, vertex_type: int) -> None:
        self.types.append(vertex_type)
        self.adj.append([-1] * 8)
        self._open.append(_MASKS[vertex_type])
        self.counts[vertex_type] += 1

    def next_port(self) -> tuple[int, int] | None:
        while self._cursor < len(self._open):
            mask = self._open[self._cursor]
            if mask:
                return self._cursor, (mask & -mask).bit_length() - 1
            self._cursor += 1
        return None

    def choices(self) -> list[int]:
        """All existing targets, then one fresh vertex per admissible type."""
        port = self.next_port()
        if port is None:
            return []
        inverse_bit = 1 << INV[port[1]]
        result = [v for v, mask in enumerate(self._open) if mask & inverse_bit]
        result.extend(
            -(t + 1)
            for t, mask in enumerate(_MASKS)
            if self.counts[t] < self.inventory[t] and mask & inverse_bit
        )
        return result

    def push(self, choice: int) -> tuple[int, int, int]:
        """Match the first free port; a negative choice creates a vertex."""
        if type(choice) is not int:
            raise ValueError("a target choice must be an integer")
        port = self.next_port()
        if port is None:
            raise ValueError("there is no unmatched port")
        u, label = port
        created = choice < 0
        if created:
            vertex_type = -choice - 1
            if not 0 <= vertex_type < 7:
                raise ValueError("invalid fresh vertex type")
            if self.counts[vertex_type] >= self.inventory[vertex_type]:
                raise ValueError("fresh vertex exceeds its type quota")
            if INV[label] not in TYPES[vertex_type]:
                raise ValueError("fresh vertex lacks the required inverse port")
            v = len(self.types)
            self._append_vertex(vertex_type)
        else:
            v = choice
        edge = self.add_edge(label, u, v)
        self._history[-1].created = created
        return edge

    def add_edge(self, label: int, u: int, v: int) -> tuple[int, int, int]:
        """Match two existing ports, also accepting a negative orientation."""
        if type(label) is not int or not 0 <= label < 8:
            raise ValueError("edge label must be an integer from 0 through 7")
        if any(type(w) is not int or not 0 <= w < len(self.types) for w in (u, v)):
            raise ValueError("edge endpoint is outside the graph")
        inverse = INV[label]
        if not (self._open[u] & (1 << label)):
            raise ValueError("source port is absent or already matched")
        if not (self._open[v] & (1 << inverse)):
            raise ValueError("inverse port is absent or already matched")
        self._history.append(_Undo(u, label, v, self._cursor))
        self.adj[u][label] = v
        self.adj[v][inverse] = u
        self._open[u] &= ~(1 << label)
        self._open[v] &= ~(1 << inverse)
        edge = physical_edge(u, label, v)
        self.edges.append(edge)
        self.edge_depth[edge] = len(self.edges)
        return edge

    def pop(self) -> None:
        """Undo one insertion, including a vertex created by that insertion."""
        if not self._history:
            raise ValueError("there is no inserted edge to undo")
        change = self._history.pop()
        self.adj[change.u][change.label] = -1
        self.adj[change.v][INV[change.label]] = -1
        self._open[change.u] |= 1 << change.label
        self._open[change.v] |= 1 << INV[change.label]
        self._cursor = change.cursor
        del self.edge_depth[self.edges.pop()]
        if change.created:
            vertex_type = self.types.pop()
            self.counts[vertex_type] -= 1
            self.adj.pop()
            self._open.pop()

    @property
    def complete(self) -> bool:
        return len(self.types) == sum(self.inventory) and self.next_port() is None

    def walk(self, start: int, word: Sequence[int]) -> list[int] | None:
        vertices = [start]
        v = start
        for label in word:
            v = self.adj[v][label]
            if v < 0:
                return None
            vertices.append(v)
        return vertices

    def dump(self) -> dict:
        return {
            **({"k": self.k} if self.k is not None else
               {"schema": "portsearch-graph-v2", "inventory": list(self.inventory)}),
            "types": self.types.copy(),
            "edges": [list(edge) for edge in self.edges],
        }
