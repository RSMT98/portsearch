"""Compare structural charts with named injections and the frozen E012 orbits."""

from itertools import islice, permutations, product
from math import perm
import unittest

from portsearch.selected import charts
from portsearch.skeleton import charts as legacy_charts


def _orbit(a, c, x, y):
    """Rename both ends of each edge; isolated roots need no explicit image."""
    sources = x + y
    used = sorted({v for v in sources if v >= 2 * a})
    images = set()
    for targets in product(permutations(range(a)), permutations(range(a, 2 * a))):
        internal = targets[0] + targets[1]
        for names in permutations(range(2 * a, 2 * a + c), len(used)):
            roots = dict(zip(used, names))
            moved = [None] * (2 * a)
            for target, source in enumerate(sources):
                moved[internal[target]] = internal[source] if source < 2 * a else roots[source]
            images.add(tuple(moved))
    return images


class SelectedTests(unittest.TestCase):
    def test_exact_named_partitions(self):
        for a, c in ((0, 3), (1, 0), (1, 2), (2, 1), (2, 2), (2, 4), (3, 0)):
            with self.subTest(a=a, c=c):
                injections = tuple(permutations(range(2 * a + c), a))
                remaining = {x + y for x, y in product(injections, repeat=2)}
                for x, y, weight in charts(a, c):
                    self.assertIn(x, injections)
                    self.assertIn(y, injections)
                    orbit = _orbit(a, c, x, y)
                    self.assertIs(type(weight), int)
                    self.assertEqual(len(orbit), weight)
                    self.assertTrue(orbit <= remaining)
                    remaining.difference_update(orbit)
                self.assertFalse(remaining)

    def test_legacy_representatives_and_weights(self):
        for k in (1, 3):
            with self.subTest(k=k):
                local = {t * k + i: group * k + i
                         for group, t in enumerate((1, 3, 5)) for i in range(k)}
                expected = {tuple(local[v] for v in x + y): weight
                            for x, y, weight in legacy_charts(k)}
                for x, y, weight in charts(k, k):
                    images = _orbit(k, k, x, y)
                    self.assertEqual(len(images), weight)
                    self.assertEqual(expected.pop(min(images)), weight)
                self.assertFalse(expected)

    def test_uniform_five_prefix(self):
        prefix = list(islice(charts(5, 5), 4))
        self.assertEqual(len(prefix), 4)
        self.assertEqual(prefix, list(islice(charts(5, 5), 4)))
        covered = set()
        for x, y, weight in prefix:
            orbit = _orbit(5, 5, x, y)
            self.assertEqual(len(orbit), weight)
            self.assertTrue(covered.isdisjoint(orbit))
            covered.update(orbit)

    def test_isolated_roots_cancel_even_for_large_inventories(self):
        c = 10**10
        self.assertEqual(sum(weight for _, _, weight in charts(1, c)), perm(c + 2, 1)**2)

    def test_invalid_profiles(self):
        for a, c in ((0, 0), (-1, 2), (1, -2), (True, 1), (1, False), (1.0, 1), (1, None)):
            with self.subTest(a=a, c=c), self.assertRaises(ValueError):
                next(charts(a, c))


if __name__ == "__main__":
    unittest.main()
