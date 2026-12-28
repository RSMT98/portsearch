"""Independent named-orbit controls for the selected chart checker."""

from itertools import permutations, product
from math import factorial
import unittest

from portsearch.selected_verify import chart_key, check


def _named_orbit(a, c, x, y):
    classes = range(a), range(a, 2 * a), range(2 * a, 2 * a + c)
    images = set()
    for one, three, five in product(*(permutations(ids) for ids in classes)):
        rename = one + three + five
        parents = [None] * (2 * a)
        for target, source in enumerate(x + y):
            parents[rename[target]] = rename[source]
        images.add((tuple(parents[:a]), tuple(parents[a:])))
    return images


class SelectedVerificationTests(unittest.TestCase):
    def test_keys_partition_all_named_injections_into_exact_orbits(self):
        for a, c in ((0, 3), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0)):
            with self.subTest(a=a, c=c):
                remaining = set(product(permutations(range(2 * a + c), a), repeat=2))
                seen = set()
                while remaining:
                    x, y = next(iter(remaining))
                    orbit = _named_orbit(a, c, x, y)
                    self.assertTrue(orbit <= remaining)
                    key = chart_key(a, c, x, y)
                    self.assertNotIn(key, seen)
                    seen.add(key)
                    for u, v in orbit:
                        self.assertEqual(check(a, c, u, v, len(orbit)), key)
                    remaining.difference_update(orbit)

    def test_source_decoration_and_child_order(self):
        # 0 --y--> 2 --x--> 0; 0 also has an x child, root 4 a y child.
        self.assertEqual(check(2, 1, (2, 0), (0, 4), 4), (
            ('(.(..))',), (((0, '.'), (1, '(..)')),),
        ))
        # A loop may itself carry a tree; its orientation is not a free choice.
        self.assertEqual(check(1, 0, (0,), (0,), 1), (
            (), (((0, '(..)'),),),
        ))

    def test_directed_cycle_does_not_identify_reflections(self):
        first = check(3, 0, (5, 0, 3), (1, 2, 4), 36)
        reverse = check(3, 0, (1, 3, 4), (2, 5, 0), 36)
        self.assertEqual(first, ((), (tuple((i, '.') for i in (0, 0, 1, 0, 1, 1)),)))
        self.assertNotEqual(first, reverse)

    def test_repeated_components_and_periods(self):
        # Two equal x two-cycles, each decorated by two y leaves, plus two
        # isolated roots. Both swaps and both independent rotations contribute.
        x = (1, 0, 3, 2)
        cycle = ((0, '(..)'),) * 2
        self.assertEqual(check(4, 2, x, (0, 1, 2, 3), 72), (('(..)',) * 2, (cycle,) * 2))
        # Moving each second leaf one level down breaks just the rotations.
        y = (0, 4, 2, 6)
        cycle = ((0, '(.(..))'), (0, '.'))
        self.assertEqual(check(4, 2, x, y, 288), (('(..)',) * 2, (cycle,) * 2))
        with self.assertRaises(ValueError):
            check(4, 2, x, y, 72)
        self.assertEqual(check(4, 0, (7, 4, 5, 6), (0, 1, 2, 3), 144), (
            (), (((0, '.'), (1, '.')) * 4,),
        ))

    def test_repeated_rooted_components_at_larger_inventories(self):
        for a in (5, 7):
            roots = tuple(range(2 * a, 3 * a))
            self.assertEqual(check(a, a, roots, roots, factorial(a) ** 2), (
                ('((..)(..))',) * a, (),
            ))

    def test_deep_tree_needs_no_recursion_or_named_expansion(self):
        a = 600
        x = (2 * a, *range(a - 1))
        y = tuple(range(a - 1, 2 * a - 1))
        code = '(' * a + '(.' * a + '(..)' + ')' * a + '.)' * a
        self.assertEqual(check(a, 1, x, y, factorial(a) ** 2), ((code,), ()))

    def test_invalid_claims(self):
        for args in ((0, 0, (), ()), (0, -1, (), ()), (-1, 4, (), ()),
                     (True, 1, (0,), (1,)), (1, False, (0,), (1,)),
                     (1.0, 0, (0,), (1,)), (0, 1.0, (), ())):
            with self.subTest(args=args), self.assertRaises(ValueError):
                chart_key(*args)
        for bad in (None, [0, 1], (0,), (0, 1, 2), (1, 1), (-1, 0), (0, 5),
                    (True, 0), (0, 1.0), (0, [])):
            for x, y in ((bad, (0, 1)), ((0, 1), bad)):
                with self.subTest(x=x, y=y), self.assertRaises(ValueError):
                    check(2, 1, x, y, 2)
        for weight in (True, 1.0, None, 0, -1, 2):
            with self.subTest(weight=weight), self.assertRaises(ValueError):
                check(1, 0, (0,), (1,), weight)


if __name__ == '__main__':
    unittest.main()
