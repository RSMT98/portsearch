"""Selected x/y charts by rooted trees and directed necklaces, without named search.

Following incoming edges either ends at a type-5 root or repeats on a cycle.
The two outgoing labels distinguish child slots, so a rooted tree is rigid.
On a directed cycle only rotations preserving the labels and side trees remain.
"""

from collections.abc import Iterable, Iterator
from math import factorial, perm
import sys

_Cycle = tuple[tuple[int, str], ...]
_Component = tuple[str | _Cycle, int]  # shape and rotational stabilizer order
_Budget = tuple[int, int, bool]  # edge count, x count, rooted
_Sources = tuple[int, ...]


def _profiles(x: int, y: int, roots: int, ceiling: _Budget) -> Iterator[tuple[_Budget, ...]]:
    """Partition edge counts into nonincreasing component budgets.

    Roots not used by an edge-bearing tree are indistinguishable isolates.
    """
    if not (x or y):
        yield ()
        return
    for size in range(min(x + y, ceiling[0]), 0, -1):
        for i in range(max(0, size - y), min(x, size) + 1):
            j = size - i
            for rooted in (False, True):
                budget = size, i, rooted
                if budget > ceiling or rooted > roots:
                    continue
                for tail in _profiles(x - i, y - j, roots - rooted, budget):
                    yield (budget, *tail)


class _Catalogue:
    """Cache reusable small forms, streaming anything over half the edge budget."""

    def __init__(self, a: int):
        self.half = a
        self.trees: dict[tuple[int, int], tuple[str, ...]] = {}
        self.components: dict[_Budget, tuple[_Component, ...]] = {}

    def tree_forms(self, x: int, y: int) -> Iterable[str]:
        if x + y > self.half:
            return self._trees(x, y)
        key = x, y
        if key not in self.trees:
            self.trees[key] = tuple(self._trees(x, y))
        return self.trees[key]

    def _trees(self, x: int, y: int) -> Iterator[str]:
        # Split all descendant edges between the two branches. A nonempty
        # branch pays for its first edge before choosing its child tree.
        for i in range(x + 1):
            for j in range(y + 1):
                if (not i and j) or (j == y and i < x):
                    continue
                for left in self.tree_forms(i - 1, j) if i else ('.',):
                    for right in self.tree_forms(x - i, y - j - 1) if j < y else ('.',):
                        yield '(' + left + right + ')'

    def _beads(self, x: int, y: int) -> Iterator[tuple[int, int, int, str]]:
        # One outgoing cycle edge, optionally the opposite edge to a side tree.
        if x:
            yield 1, 0, 0, '.'
        if y:
            yield 0, 1, 1, '.'
        for i in range(1, x + 1):
            for j in range(1, y + 1):
                for tree in self.tree_forms(i - 1, j - 1):
                    yield i, j, 0, tree
                    yield i, j, 1, tree

    def _cycles(self, x: int, y: int) -> Iterator[_Component]:
        word: list[tuple[int, str]] = []

        def visit(x: int, y: int, period: int) -> Iterator[_Component]:
            # Necklace recursion: a prefix repeats its initial Lyndon word,
            # possibly ending mid-copy. The next symbol must continue that
            # repetition or exceed it (making the whole prefix Lyndon).
            if not (x or y):
                if len(word) % period == 0:
                    yield tuple(word), len(word) // period
                return
            for i, j, label, tree in self._beads(x, y):
                bead = label, tree
                if period and bead < word[-period]:
                    continue
                repeat = period and bead == word[-period]
                word.append(bead)
                yield from visit(x - i, y - j, period if repeat else len(word))
                word.pop()

        yield from visit(x, y, 0)

    def forms(self, budget: _Budget) -> Iterable[_Component]:
        if budget in self.components:
            return self.components[budget]
        size, i, rooted = budget
        if rooted:
            forms = ((tree, 1) for tree in self.tree_forms(i, size - i))
        else:
            forms = self._cycles(i, size - i)
        if size > self.half:
            return forms
        self.components[budget] = tuple(forms)
        return self.components[budget]


def charts(a: int, c: int) -> Iterator[tuple[_Sources, _Sources, int]]:
    """Yield one (x parents, y parents, named orbit size) per selected chart.

    Local type-1, type-3 and type-5 vertices occupy consecutive blocks of
    lengths a, a, c. Parent tuples are in increasing target order. No cycle,
    connectivity or parity restriction applies. Order is deterministic, not
    lexicographic in the parent tuples.
    """
    if type(a) is not int or type(c) is not int or a < 0 or c < 0 or not (a or c):
        raise ValueError('Selected counts must be nonnegative integers, not both zero')
    # Component and child generators can nest twice per internal edge.
    # Refuse unsupported depths before yielding an incomplete catalogue.
    if 4*a+64 >= sys.getrecursionlimit():
        raise ValueError('Selected chart depth exceeds the Python recursion budget')
    catalogue = _Catalogue(a)
    x: list[int] = []
    y: list[int] = []
    parents = x, y

    def edge(label: int, source: int) -> int:
        targets = parents[label]
        vertex = label * a + len(targets)
        targets.append(source)
        return vertex

    def children(source: int, tree: str, pos: int = 1) -> int:
        for label in (0, 1):
            if tree[pos] == '.':
                pos += 1
            else:
                pos = children(edge(label, source), tree, pos + 1)
        return pos + 1  # closing parenthesis

    def cycle(word: _Cycle) -> None:
        # Allocate the target of the first cycle edge before its source is
        # known, then close that edge after walking all the remaining beads.
        first = word[0][0]
        slot = len(parents[first])
        vertex = edge(first, -1)
        for i in range(1, len(word) + 1):
            label, side = word[i % len(word)]
            if side != '.':
                children(edge(1 - label, vertex), side)
            if i < len(word):
                vertex = edge(label, vertex)
        parents[first][slot] = vertex

    def fill(index: int, root: int, stabilizer: int, previous: int, copies: int
             ) -> Iterator[tuple[_Sources, _Sources, int]]:
        if index == len(profile):
            yield tuple(x), tuple(y), names // stabilizer
            return
        budget = profile[index]
        same = index > 0 and budget == profile[index - 1]
        nx, ny = len(x), len(y)
        for rank, (shape, rotations) in enumerate(catalogue.forms(budget)):
            # Nonincreasing ranks give a multiset within this budget. Each
            # additional identical component extends m! to (m+1)!.
            if same and rank > previous:
                break
            count = copies + 1 if same and rank == previous else 1
            if isinstance(shape, str):
                children(root, shape)
            else:
                cycle(shape)
            yield from fill(index + 1, root + budget[2], stabilizer * rotations * count,
                            rank, count)
            del x[nx:]
            del y[ny:]

    internal_names = factorial(a) ** 2
    for profile in _profiles(a, a, c, (2 * a, a, True)):
        # Cancel the isolated-root factorial directly from a! a! c!.
        names = internal_names * perm(c, sum(rooted for _, _, rooted in profile))
        yield from fill(0, 2 * a, 1, -1, 0)
