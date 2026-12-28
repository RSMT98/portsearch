"""Check skeleton coverage against named graphs and independent vertex actions."""

from itertools import permutations, product
from math import comb, perm
import unittest

from portsearch.model import Graph
from portsearch.skeleton import attachments, charts


def _completions(graph):
    """Match every remaining port of an already fully named inventory."""
    if graph.complete:
        yield tuple(sorted(graph.edges))
        return
    for choice in graph.choices():
        graph.push(choice)
        yield from _completions(graph)
        graph.pop()


class SkeletonTests(unittest.TestCase):
    def test_k1_exact_unfiltered_graphs_including_w_and_z(self):
        reference = list(_completions(Graph(1, types=range(7))))
        self.assertEqual(len(reference), 6**4)
        actual = []
        for x, y, weight in charts(1):
            self.assertEqual(weight, 1)
            for xs, ys in attachments(1, x, y):
                graph = Graph(1, types=range(7))
                graph.add_edge(0, x[0], 1)
                graph.add_edge(1, y[0], 3)
                graph.add_edge(0, xs[0], 2)
                graph.add_edge(1, ys[0], 2)
                last_x, = {1, 3, 5}.difference(x, xs)
                last_y, = {1, 3, 5}.difference(y, ys)
                graph.add_edge(0, last_x, 0)
                graph.add_edge(1, last_y, 6)
                actual.extend(_completions(graph))
        self.assertCountEqual(actual, reference)

    def test_k3_orbits_partition_all_named_internal_patterns(self):
        # Move both endpoints of physical edges forward, then read the result
        # in target order. Rank each pair to track disjointness in a bytearray.
        ones, threes, fives = (3, 4, 5), (9, 10, 11), (15, 16, 17)
        selected = ones + threes + fives
        maps = [dict(zip(selected, a + b + c)) for a, b, c in product(
            permutations(ones), permutations(threes), permutations(fives))]
        rank = {sources: i for i, sources in enumerate(permutations(selected, 3))}
        covered = bytearray(perm(9, 3)**2)
        previous = -1
        total = 0
        for x, y, weight in charts(3):
            key = rank[x] * len(rank) + rank[y]
            self.assertGreater(key, previous)
            previous = key
            edges = tuple(zip(x + y, ones + threes))
            orbit = set()
            for rename in maps:
                incoming = {rename[v]: rename[u] for u, v in edges}
                rx = tuple(incoming[v] for v in ones)
                ry = tuple(incoming[v] for v in threes)
                orbit.add(rank[rx] * len(rank) + rank[ry])
            self.assertEqual(min(orbit), key)
            self.assertEqual(weight, len(orbit))
            for image in orbit:
                if covered[image]:
                    self.fail(f"Repeated internal pattern {image} in chart {(x, y)}")
                covered[image] = 1
            total += weight
        self.assertEqual(total, 254016)
        self.assertTrue(all(covered))

    def test_k3_symmetric_chart_keeps_all_type2_pairings(self):
        # Six loops and three isolated roots have the entire group as stabilizer.
        x, y = (3, 4, 5), (9, 10, 11)
        self.assertIn((x, y, 1), charts(3))
        pairs = list(attachments(3, x, y))
        self.assertEqual(len(pairs), comb(6, 3) * perm(6, 3))
        self.assertEqual(pairs, sorted(set(pairs)))
        for xs, ys in pairs:
            self.assertEqual(xs, tuple(sorted(set(xs))))
            self.assertEqual(len(xs), 3)
            self.assertEqual(len(ys), 3)
            self.assertEqual(len(set(ys)), 3)
            self.assertTrue(set(xs) <= {9, 10, 11, 15, 16, 17})
            self.assertTrue(set(ys) <= {3, 4, 5, 15, 16, 17})

    def test_scope_and_invalid_source_ports(self):
        for k in (True, 1.0, 0, 2, 5):
            with self.assertRaises(ValueError):
                next(charts(k))
            with self.assertRaises(ValueError):
                next(attachments(k, (1,), (1,)))
        valid = (3, 4, 5)
        for bad in ((3, 4), (3, 4, 4), (3, 4, 6), (3, 4, 5.0)):
            with self.assertRaises(ValueError):
                next(attachments(3, bad, valid))
            with self.assertRaises(ValueError):
                next(attachments(3, valid, bad))


if __name__ == "__main__":
    unittest.main()
