"""Finite controls for symbolic selected-chart exclusions and named mass."""

from itertools import combinations, permutations
from math import factorial, prod
import unittest

from portsearch.model import INV, POS, TYPES
from portsearch.selected import charts
from portsearch.selected_regions import Profile, _trees, acyclic, partition, skipped
from portsearch.selected_verify import chart_key, check


def _matchings(left, right, size):
    for xs in combinations(left, size):
        for ys in permutations(right, size):
            yield xs, ys


def _has_cycle(xs, ys):
    # Peel all paths from their initial vertices. Only cycles can remain.
    edges = dict(zip(xs, ys))
    for start in set(xs).difference(ys):
        while start in edges:
            start = edges.pop(start)
    return bool(edges)


def _spanning_trees(slots):
    # Equal labels still occur in distinct positions in combinations/permutations.
    left = [i for i, (x, _) in enumerate(slots) for _ in range(x)]
    right = [i for i, (_, y) in enumerate(slots) for _ in range(y)]
    count = 0
    for xs, ys in _matchings(left, right, len(slots) - 1):
        neighbors = [set() for _ in slots]
        for i, j in zip(xs, ys):
            neighbors[i].add(j)
            neighbors[j].add(i)
        seen, todo = set(), {0}
        while todo:
            i = todo.pop()
            seen.add(i)
            todo.update(neighbors[i] - seen)
        count += len(seen) == len(slots)
    return count


class SelectedRegionTests(unittest.TestCase):
    def test_partial_injections_with_every_overlap(self):
        for n in range(5):
            for m in range(5):
                for common in range(min(n, m) + 1):
                    left, right = range(n), range(n - common, n - common + m)
                    for edges in range(min(n, m) + 1):
                        expected = sum(not _has_cycle(x, y)
                                       for x, y in _matchings(left, right, edges))
                        self.assertEqual(acyclic(n, m, common, edges), expected,
                                         (n, m, common, edges))

    def test_isolated_roots_cross_the_support_sum_threshold(self):
        # Five terms cannot partner D; seven pass this test. A two-edge
        # matching on seven roots has 7*6*6 loops counted with multiplicity:
        # the duplicate double loops offset the 21 additional two-cycles.
        for c, expected in ((5, (200, 0, 0)), (7, (0, 252, 0))):
            p = Profile(0, 2, c)
            self.assertEqual(partition(p, (), (), chart_key(0, c, (), ())), expected)

    def test_tree_contraction_counts_distinct_physical_slots(self):
        for slots in (((0, 0),), ((0, 0), (1, 2), (2, 1)), ((0, 1), (0, 1), (2, 0)),
                      ((1, 1),) * 4, ((0, 3), (1, 0), (2, 1), (1, 1)),
                      ((1, 1), (1, 1), (2, 2), (2, 2))):
            self.assertEqual(_trees(slots), _spanning_trees(slots), slots)

    def test_named_tail_recombines_independent_port_permutations(self):
        for p in (Profile(0, 0, 1), Profile(1, 1, 1), Profile(0, 2, 3),
                  Profile(0, 1, 3), Profile(2, 3, 3), Profile(3, 2, 1),
                  Profile(3, 3, 3), Profile(5, 5, 5), Profile(7, 7, 7)):
            with self.subTest(p=p):
                vertices = [TYPES[i] for i, n in enumerate(p.inventory) for _ in range(n)]
                ports = [tuple(i for i, v in enumerate(vertices) if label in v)
                         for label in range(len(INV))]
                for label in POS:
                    self.assertEqual(len(ports[label]), len(ports[INV[label]]))
                self.assertEqual(p.raw, prod(factorial(len(ports[g])) for g in POS))
                xy = factorial(len(ports[0])) ** 2
                names = prod(factorial(p.inventory[i]) for i in (0, 2, 6))
                self.assertEqual(p.patterns * p.attachments * names, xy)
                z, w = len(ports[2]), len(ports[6])
                clean = p.patterns * p.attachments * p.tail
                self.assertEqual(clean * w * z, p.raw * (w - p.c) * (z - p.inventory[4]))
                if max(w, z) <= 7:
                    # Keep every vertex named, including type 4, for both permutations.
                    expected = names
                    for g in (2, 6):
                        expected *= sum(not _has_cycle(ports[g], targets)
                                        for targets in permutations(ports[INV[g]]))
                    self.assertEqual(p.tail, expected)

    def _pointwise(self, p, x, y, key):
        whole, cycles, bridges = partition(p, x, y, key)
        if whole:
            self.assertEqual((whole, cycles, bridges), (p.attachments, 0, 0))
            return
        left = sorted(set(range(p.selected)).difference(x))
        right = sorted(set(range(p.selected)).difference(y))
        total = cyclic = excluded = 0
        for xs, ys in _matchings(left, right, p.b):
            total += 1
            rejected = skipped(p, x, y, xs, ys)
            excluded += rejected
            if _has_cycle(xs, ys):
                cyclic += 1
                self.assertTrue(rejected, (p, x, y, xs, ys))
        self.assertEqual((total, cyclic, excluded),
                         (p.attachments, cycles, cycles + bridges), (p, x, y))

    def test_all_attachments_of_small_chart_censuses(self):
        for p in (Profile(1, 1, 1), Profile(0, 3, 7), Profile(1, 2, 5),
                  Profile(2, 3, 3), Profile(3, 1, 1), Profile(3, 2, 1)):
            with self.subTest(p=p):
                named = 0
                for x, y, weight in charts(p.a, p.c):
                    key = check(p.a, p.c, x, y, weight)
                    self._pointwise(p, x, y, key)
                    named += weight
                self.assertEqual(named, p.patterns)

    def test_bridge_hypotheses_and_overlap_at_three(self):
        p = Profile(3, 3, 3)
        # Three rooted forks: six oriented non-loop internal choices, each
        # leaving one (1,1) and two (2,2) components for the two bridges.
        rooted = (6, 7, 8)
        # Replace one fork by an xy cycle and an isolated root. All three
        # attachments must now connect components, with no internal edge.
        for x, y, expected in (
                (rooted, rooted, (0, 1200, 6 * _spanning_trees(((1, 1), (2, 2), (2, 2))))),
                ((3, 7, 8), (0, 7, 8), (0, 1000, _spanning_trees(((1, 1),) * 2 + ((2, 2),) * 2))),
                ((3, 4, 8), (0, 1, 8), (0, 800, 0))):
            key = chart_key(p.a, p.c, x, y)
            self.assertEqual(partition(p, x, y, key), expected)
            self._pointwise(p, x, y, key)

    def test_cyclic_component_needs_a_domain_or_independent_rows(self):
        # x^3 y^3 and one isolated vertex: connectivity alone is insufficient.
        p = Profile(3, 1, 1)
        x, y = (5, 0, 1), (2, 3, 4)
        self.assertEqual(partition(p, x, y, chart_key(3, 1, x, y)), (0, 1, 0))
        # xy and x^2 y force triviality, whereas two xy rows do not.
        x = (3, 4, 1)
        for y, full in (((0, 2, 6), p.attachments), ((0, 1, 6), 0)):
            self.assertEqual(partition(p, x, y, chart_key(3, 1, x, y))[0], full)

    def test_pure_x_uses_four_by_fourteen_and_actual_parity(self):
        loops = (0, 1, 2, 3, 4)
        for c, x, blocked in (
                (3, loops, True),                 # 13 terms even without cancellations
                (5, loops, False),                # 15 terms: no blanket k=3 ban
                (5, (1, 0, 2, 3, 4), True),       # a two-cycle leaves 13
                (5, (5, 1, 2, 3, 4), True),       # even an edge outside a loop counts
                (7, (1, 0, 2, 3, 4), False),      # 17 -> 15
                (7, (1, 0, 3, 2, 4), True)):      # 17 -> 13
            with self.subTest(c=c, x=x):
                p = Profile(5, 5, c)
                y = tuple(range(p.selected - 5, p.selected))
                whole, cycles, bridges = partition(p, x, y, chart_key(5, c, x, y))
                self.assertEqual(whole, p.attachments if blocked else 0)
                self.assertEqual(bridges, 0)
                if not blocked:
                    self.assertLess(cycles, p.attachments)


if __name__ == '__main__':
    unittest.main()
