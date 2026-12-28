"""Rollback filters and an independent full-scan baseline.

``steps`` counts adjacency lookups and DSU parent links; ``word_walk_steps``
counts just signed-letter lookups in word walks. ``dirty_starts`` counts
indexed word positions examined, ``full_scans`` counts rebuilds or baseline
evaluations, and ``clause_hits`` counts satisfied clauses. Counters measure
cumulative work and are not rolled back.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from typing import TYPE_CHECKING, Any

from .model import INV, POS, ROOTS
from .verify import verify_rule
from .words import fingerprint

if TYPE_CHECKING:
    from .model import Graph

Edge = tuple[int, int, int]
Word = tuple[int, ...]
Certificate = dict[str, Any]
Adjacency = Sequence[Sequence[int]]
Counters = dict[str, int]
PositionIndex = tuple[tuple[tuple[int, Word], ...], ...]


def _validate_girth(girth: int) -> None:
    if isinstance(girth, bool) or not isinstance(girth, int) or girth < 1:
        raise ValueError("Girth must be a positive integer")


def _position_index(words: Sequence[Word]) -> PositionIndex:
    positions: list[list[tuple[int, Word]]] = [[] for _ in INV]
    for word_id, word in enumerate(words):
        for position, letter in enumerate(word):
            backward_prefix = tuple(INV[x] for x in reversed(word[:position]))
            positions[letter].append((word_id, backward_prefix))
    return tuple(tuple(entries) for entries in positions)


@dataclass(frozen=True, slots=True)
class _Clause:
    rule_id: str
    words: tuple[int, ...]


@dataclass(frozen=True, slots=True)
class _RuleBook:
    clauses: tuple[_Clause, ...]
    words: tuple[Word, ...]
    watches: tuple[tuple[int, ...], ...]
    positions: PositionIndex


def _plain_proof_data(value: Any) -> bool:
    """Keep JSON-equivalent Python subclasses out of the verified-proof cache."""
    kind = type(value)
    if kind in (int, str):
        return True
    if kind in (list, tuple):
        return all(_plain_proof_data(item) for item in value)
    if kind is dict:
        return all(
            type(key) is str and _plain_proof_data(item)
            for key, item in value.items()
        )
    return False


def _admit_rules(
    rules: Iterable[dict[str, Any]], previous_book: _RuleBook | None = None
) -> _RuleBook:
    try:
        iterator = iter(rules)
    except TypeError as exc:
        raise ValueError("Rules must be an iterable of proof objects") from exc
    previous = (
        {
            clause.rule_id: tuple(previous_book.words[index] for index in clause.words)
            for clause in previous_book.clauses
        }
        if previous_book is not None
        else {}
    )
    admitted: dict[str, tuple[Word, ...]] = {}
    for rule in iterator:
        if previous:
            rule_id = fingerprint(rule)
            premises = previous.get(rule_id)
            if premises is not None and _plain_proof_data(rule):
                admitted[rule_id] = premises
                continue
        rule_id = verify_rule(rule)
        if rule_id not in admitted:
            admitted[rule_id] = tuple(tuple(word) for word in rule["premises"])
    words = tuple(sorted({word for premises in admitted.values() for word in premises}))
    word_ids = {word: index for index, word in enumerate(words)}
    clauses = tuple(
        _Clause(rule_id, tuple(word_ids[word] for word in admitted[rule_id]))
        for rule_id in sorted(admitted)
    )
    watches: list[list[int]] = [[] for _ in words]
    for clause_id, clause in enumerate(clauses):
        for word_id in clause.words:
            watches[word_id].append(clause_id)
    return _RuleBook(
        clauses,
        words,
        tuple(tuple(entries) for entries in watches),
        _position_index(words),
    )


def _endpoint(
    adjacency: Adjacency,
    start: int,
    word: Word,
    counters: Counters | None = None,
) -> int:
    vertex = start
    for letter in word:
        if counters is not None:
            counters["steps"] += 1
            counters["word_walk_steps"] += 1
        vertex = adjacency[vertex][letter]
        if vertex < 0:
            return -1
    return vertex


def _trace(
    adjacency: Adjacency,
    start: int,
    word: Word,
    counters: Counters | None = None,
) -> list[int]:
    vertices = [start]
    for letter in word:
        if counters is not None:
            counters["steps"] += 1
            counters["word_walk_steps"] += 1
        start = adjacency[start][letter]
        vertices.append(start)
    return vertices


def _clause_certificate(
    book: _RuleBook, clause_id: int, occurrences: Sequence[list[int] | None]
) -> Certificate:
    clause = book.clauses[clause_id]
    return {
        "kind": "relator_clause",
        "rule_id": clause.rule_id,
        "occurrences": [
            {"premise": index, "vertices": occurrences[word_id]}
            for index, word_id in enumerate(clause.words)
        ],
    }


class _RootAction:
    """A partial injection, with rollback connectivity and no path compression."""

    __slots__ = ("word", "parent", "size", "forward", "backward", "undo")

    def __init__(self, word: Word, vertices: int) -> None:
        self.word = word
        self.parent = list(range(vertices))
        self.size = [1] * vertices
        self.forward = [-1] * vertices
        self.backward = [-1] * vertices
        self.undo: list[tuple[int, int, int, int, int]] = []

    def ensure_vertices(self, vertices: int) -> None:
        old = len(self.parent)
        if vertices > old:
            self.parent.extend(range(old, vertices))
            self.size.extend([1] * (vertices - old))
            self.forward.extend([-1] * (vertices - old))
            self.backward.extend([-1] * (vertices - old))

    def find(self, vertex: int, counters: Counters) -> int:
        while self.parent[vertex] != vertex:
            counters["steps"] += 1
            vertex = self.parent[vertex]
        return vertex

    def add(self, source: int, target: int, counters: Counters) -> bool:
        if self.forward[source] != -1 or self.backward[target] != -1:
            raise ValueError("A root action must remain a partial injection")
        left, right = self.find(source, counters), self.find(target, counters)
        self.forward[source] = target
        self.backward[target] = source
        if left == right:
            self.undo.append((source, target, -1, -1, 0))
            return True
        if self.size[left] < self.size[right]:
            left, right = right, left
        self.undo.append((source, target, right, left, self.size[left]))
        self.parent[right] = left
        self.size[left] += self.size[right]
        return False

    def rollback(self, mark: int) -> None:
        while len(self.undo) > mark:
            source, target, child, parent, old_size = self.undo.pop()
            self.forward[source] = -1
            self.backward[target] = -1
            if child >= 0:
                self.parent[child] = child
                self.size[parent] = old_size

    def certificate(
        self, start: int, adjacency: Adjacency, counters: Counters
    ) -> Certificate:
        vertices = [start]
        current = start
        exponent = 0
        while True:
            for letter in self.word:
                counters["steps"] += 1
                counters["word_walk_steps"] += 1
                current = adjacency[current][letter]
                vertices.append(current)
            exponent += 1
            if current == start:
                return {
                    "kind": "universal_power",
                    "root": list(self.word),
                    "exponent": exponent,
                    "vertices": vertices,
                }


@dataclass(frozen=True, slots=True)
class _Frame:
    edge: Edge
    root_marks: tuple[int, ...]
    word_mark: int
    previous_violation: Certificate | None
    previous_clause: Certificate | None


def _edge_cycle(
    adjacency: Adjacency, edge: Edge, girth: int, counters: Counters
) -> Certificate | None:
    """Find a short alternate path without either orientation of ``edge``."""
    if girth <= 1:
        return None
    label, source, target = edge
    if source == target:
        return {"kind": "girth", "labels": [label], "vertices": [source, source]}
    if girth <= 2:
        return None
    parents: dict[int, tuple[int, int]] = {source: (-1, -1)}
    queue = deque([(source, 0)])
    while queue:
        vertex, distance = queue.popleft()
        if distance >= girth - 2:
            continue
        for step, neighbor in enumerate(adjacency[vertex]):
            counters["steps"] += 1
            if neighbor < 0:
                continue
            if (
                vertex == source and step == label and neighbor == target
            ) or (
                vertex == target and step == INV[label] and neighbor == source
            ):
                continue
            if neighbor in parents:
                continue
            parents[neighbor] = (vertex, step)
            if neighbor == target:
                vertices = [target]
                labels: list[int] = []
                current = target
                while current != source:
                    previous, previous_label = parents[current]
                    vertices.append(previous)
                    labels.append(previous_label)
                    current = previous
                vertices.reverse()
                labels.reverse()
                vertices.append(source)
                labels.append(INV[label])
                return {"kind": "girth", "labels": labels, "vertices": vertices}
            queue.append((neighbor, distance + 1))
    return None


class ConstraintState:
    """Track a graph modified by paired ``push``/``pop`` calls.

    Call ``push`` after adding an edge, and ``pop`` before removing it.
    Construction and rule replacement replay the existing edge order against
    private adjacency, so rollback remains valid even across a rule refresh.
    Vertex-array capacity is retained across rollback; no vertex scan occurs
    on an incremental edge update.
    """

    def __init__(
        self,
        graph: Graph,
        girth: int = 1,
        rules: Iterable[dict[str, Any]] = (),
        incremental: bool = True,
    ) -> None:
        _validate_girth(girth)
        if not isinstance(incremental, bool):
            raise ValueError("Incremental mode must be a boolean")
        self.graph = graph
        self.girth = girth
        self.incremental = incremental
        self.counters: Counters = {
            "steps": 0,
            "word_walk_steps": 0,
            "dirty_starts": 0,
            "full_scans": 0,
            "clause_hits": 0,
        }
        self._book = _admit_rules(rules)
        self._root_positions = _position_index(ROOTS)
        self._history: list[_Frame | Edge] = []
        self._roots: list[_RootAction] = []
        self._occurrences: list[list[int] | None] = []
        self._missing: list[int] = []
        self._word_undo: list[int] = []
        self._violation: Certificate | None = None
        self._clause_violation: Certificate | None = None
        if incremental:
            self._rebuild()
            self.initial_violation = self._violation
        else:
            self._history.extend(graph.edges)
            self.counters["full_scans"] += 1
            self.initial_violation = _check_full_admitted(
                graph, girth, self._book, self.counters
            )

    def _require_aligned(self) -> None:
        if len(self.graph.edges) != len(self._history):
            raise ValueError("Graph and constraint rollback depths differ")
        if self._history:
            frame = self._history[-1]
            edge = frame.edge if isinstance(frame, _Frame) else frame
            if self.graph.edges[-1] != edge:
                raise ValueError("Graph and constraint edge histories differ")

    def _rebuild(self) -> None:
        self.counters["full_scans"] += 1
        vertices = len(self.graph.adj)
        self._roots = [_RootAction(root, vertices) for root in ROOTS]
        self._occurrences = [None] * len(self._book.words)
        self._missing = [len(clause.words) for clause in self._book.clauses]
        self._word_undo = []
        self._history = []
        self._violation = None
        self._clause_violation = None
        adjacency = [[-1] * len(INV) for _ in range(vertices)]
        for edge in self.graph.edges:
            label, source, target = edge
            adjacency[source][label] = target
            adjacency[target][INV[label]] = source
            self._apply(edge, adjacency)

    def _dirty(
        self,
        positions: PositionIndex,
        edge: Edge,
        adjacency: Adjacency,
        occurrences: Sequence[list[int] | None] | None = None,
    ) -> Iterable[tuple[int, int]]:
        label, source, target = edge
        if not positions[label] and not positions[INV[label]]:
            return
        seen: set[tuple[int, int]] = set()
        for step, vertex in ((label, source), (INV[label], target)):
            for word_id, backward_prefix in positions[step]:
                if occurrences is not None and occurrences[word_id] is not None:
                    continue
                self.counters["dirty_starts"] += 1
                start = _endpoint(adjacency, vertex, backward_prefix, self.counters)
                if start < 0:
                    continue
                candidate = (word_id, start)
                if candidate not in seen:
                    seen.add(candidate)
                    yield candidate

    def _apply(self, edge: Edge, adjacency: Adjacency) -> Certificate | None:
        for root in self._roots:
            root.ensure_vertices(len(adjacency))
        self._history.append(
            _Frame(
                edge,
                tuple(len(root.undo) for root in self._roots),
                len(self._word_undo),
                self._violation,
                self._clause_violation,
            )
        )
        for root_id, start in self._dirty(self._root_positions, edge, adjacency):
            root = self._roots[root_id]
            if root.forward[start] != -1:
                continue
            target = _endpoint(adjacency, start, root.word, self.counters)
            if target >= 0 and root.add(start, target, self.counters):
                if self._violation is None:
                    self._violation = root.certificate(start, adjacency, self.counters)
        for word_id, start in self._dirty(
            self._book.positions, edge, adjacency, self._occurrences
        ):
            word = self._book.words[word_id]
            if _endpoint(adjacency, start, word, self.counters) != start:
                continue
            self._occurrences[word_id] = _trace(
                adjacency, start, word, self.counters
            )
            self._word_undo.append(word_id)
            for clause_id in self._book.watches[word_id]:
                self._missing[clause_id] -= 1
                if self._missing[clause_id] == 0:
                    self.counters["clause_hits"] += 1
                    if self._clause_violation is None:
                        self._clause_violation = _clause_certificate(
                            self._book, clause_id, self._occurrences
                        )
                        if self._violation is None:
                            self._violation = self._clause_violation
        if self._violation is None:
            self._violation = _edge_cycle(
                adjacency, edge, self.girth, self.counters
            )
        return self._violation

    def push(self, edge: Edge) -> Certificate | None:
        if (
            not isinstance(edge, (tuple, list))
            or len(edge) != 3
            or any(isinstance(value, bool) or not isinstance(value, int) for value in edge)
            or edge[0] not in POS
        ):
            raise ValueError("Push requires a normalized physical edge")
        normalized = tuple(edge)
        if (
            len(self.graph.edges) != len(self._history) + 1
            or self.graph.edges[-1] != normalized
        ):
            raise ValueError("Push must follow exactly one graph edge addition")
        if self.incremental:
            return self._apply(normalized, self.graph.adj)
        self._history.append(normalized)
        self.counters["full_scans"] += 1
        return _check_full_admitted(
            self.graph, self.girth, self._book, self.counters
        )

    def pop(self) -> None:
        self._require_aligned()
        if not self._history:
            raise ValueError("Cannot pop an empty constraint history")
        frame = self._history.pop()
        if not self.incremental:
            return
        if not isinstance(frame, _Frame):
            raise ValueError("Invalid incremental rollback frame")
        for root, mark in zip(self._roots, frame.root_marks):
            root.rollback(mark)
        while len(self._word_undo) > frame.word_mark:
            word_id = self._word_undo.pop()
            self._occurrences[word_id] = None
            for clause_id in self._book.watches[word_id]:
                self._missing[clause_id] += 1
        self._violation = frame.previous_violation
        self._clause_violation = frame.previous_clause

    def refresh_rules(
        self, rules: Iterable[dict[str, Any]]
    ) -> Certificate | None:
        self._require_aligned()
        book = _admit_rules(rules, self._book)
        self._book = book
        if self.incremental:
            self._rebuild()
            return self._clause_violation
        self.counters["full_scans"] += 1
        return _full_clauses(self.graph.adj, book, self.counters)


def _full_roots(
    adjacency: Adjacency, counters: Counters | None
) -> Certificate | None:
    vertices = len(adjacency)
    for root in ROOTS:
        action = [
            _endpoint(adjacency, vertex, root, counters)
            for vertex in range(vertices)
        ]
        colors = bytearray(vertices)
        for start in range(vertices):
            if colors[start]:
                continue
            path: list[int] = []
            current = start
            while current >= 0 and not colors[current]:
                colors[current] = 1
                path.append(current)
                current = action[current]
            if current >= 0 and colors[current] == 1:
                basepoint = current
                closed = [current]
                exponent = 0
                while True:
                    segment = _trace(adjacency, current, root, counters)
                    closed.extend(segment[1:])
                    current = action[current]
                    exponent += 1
                    if current == basepoint:
                        return {
                            "kind": "universal_power",
                            "root": list(root),
                            "exponent": exponent,
                            "vertices": closed,
                        }
            for vertex in path:
                colors[vertex] = 2
    return None


def _full_clauses(
    adjacency: Adjacency, book: _RuleBook, counters: Counters | None
) -> Certificate | None:
    if not book.clauses:
        return None
    occurrences: list[list[int] | None] = [None] * len(book.words)
    for word_id, word in enumerate(book.words):
        for start in range(len(adjacency)):
            if _endpoint(adjacency, start, word, counters) == start:
                occurrences[word_id] = _trace(adjacency, start, word, counters)
                break
    for clause_id, clause in enumerate(book.clauses):
        if all(occurrences[word_id] is not None for word_id in clause.words):
            if counters is not None:
                counters["clause_hits"] += 1
            return _clause_certificate(book, clause_id, occurrences)
    return None


def _full_girth(
    adjacency: Adjacency,
    edges: Sequence[Edge],
    girth: int,
    counters: Counters | None,
) -> Certificate | None:
    if girth <= 1:
        return None
    for label, source, target in edges:
        if source == target:
            return {"kind": "girth", "labels": [label], "vertices": [source, source]}
        # A fresh BFS for every physical edge deliberately shares no update state.
        queue = deque([source])
        distance = {source: 0}
        predecessor: dict[int, tuple[int, int]] = {}
        while queue:
            current = queue.popleft()
            if distance[current] + 1 >= girth - 1:
                continue
            for step in range(len(INV)):
                if counters is not None:
                    counters["steps"] += 1
                neighbor = adjacency[current][step]
                if neighbor < 0:
                    continue
                physical = (
                    (step, current, neighbor)
                    if step in POS
                    else (INV[step], neighbor, current)
                )
                if physical == (label, source, target) or neighbor in distance:
                    continue
                distance[neighbor] = distance[current] + 1
                predecessor[neighbor] = (current, step)
                if neighbor == target:
                    reverse_vertices = [target]
                    reverse_labels: list[int] = []
                    vertex = target
                    while vertex != source:
                        vertex, incoming = predecessor[vertex]
                        reverse_vertices.append(vertex)
                        reverse_labels.append(incoming)
                    return {
                        "kind": "girth",
                        "labels": list(reversed(reverse_labels)) + [INV[label]],
                        "vertices": list(reversed(reverse_vertices)) + [source],
                    }
                queue.append(neighbor)
    return None


def _check_full_admitted(
    graph: Graph, girth: int, book: _RuleBook, counters: Counters | None
) -> Certificate | None:
    return (
        _full_roots(graph.adj, counters)
        or _full_clauses(graph.adj, book, counters)
        or _full_girth(graph.adj, graph.edges, girth, counters)
    )


def check_full(
    graph: Graph, girth: int = 1, rules: Iterable[dict[str, Any]] = ()
) -> Certificate | None:
    """Recompute all predicates without root DSU or occurrence-update state."""
    _validate_girth(girth)
    return _check_full_admitted(graph, girth, _admit_rules(rules), None)


class CompiledFilter:
    """Reuse a checked immutable rule index across independent complete models.

    This is a producer-side accelerator, not proof admission. Every returned
    certificate still goes through the independent physical rejection checker.
    """

    def __init__(self, girth: int = 1, rules=()):
        _validate_girth(girth)
        self.girth = girth
        self._book = _admit_rules(rules)

    def replace_rules(self, rules):
        self._book = _admit_rules(rules, self._book)

    def check(self, graph):
        return _check_full_admitted(graph, self.girth, self._book, None)
