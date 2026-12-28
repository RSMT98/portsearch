"""Adversarial checks on named skeleton coverage and physical x/y edges."""

import unittest

from portsearch.skeleton_verify import assignments, attached_edges, verify_charts


class SkeletonVerificationTests(unittest.TestCase):
    def test_exact_k_and_vertex_types(self):
        for k in (True, 1.0, 3.0, 0, 2, 5, None):
            with self.subTest(k=k):
                with self.assertRaises(ValueError):
                    verify_charts(k, ())
                with self.assertRaises(ValueError):
                    list(assignments(k, (1,), (3,)))
                with self.assertRaises(ValueError):
                    attached_edges(k, (1,), (3,), (3,), (1,))
        for args in (((True,), (3,), (3,), (1,)), ((1,), (3,), (3,), (True,)),
                     ((1,), (3.0,), (3,), (1,)), ((1,), (3,), (3.0,), (1,))):
            with self.subTest(args=args), self.assertRaises(ValueError):
                attached_edges(1, *args)

    def test_partition_requires_order_and_every_named_pair(self):
        rows = [((x,), (y,), 1) for x in (1, 3, 5) for y in (1, 3, 5)]
        self.assertEqual(verify_charts(1, iter(rows)), 9)
        for bad in (rows[:-1], [rows[1], rows[0], *rows[2:]], [rows[1], *rows[1:]],
                    [((1,), (1,), True), *rows[1:]], [((1,), (1,), 1.0), *rows[1:]],
                    [((True,), (1,), 1), *rows[1:]], [((1,), (2,), 1), *rows[1:]],
                    [((1,), (1,)), *rows[1:]]):
            with self.subTest(rows=bad), self.assertRaises(ValueError):
                verify_charts(1, bad)

    def test_k3_stabilizers_and_noncanonical_substitution(self):
        from portsearch.skeleton import charts

        rows = list(charts(3))
        self.assertEqual(verify_charts(3, rows), 504 ** 2)
        # Three x loops with the same three sources feeding type 3: arbitrary
        # type 5 permutations and simultaneous type 1/3 permutations fix it.
        first = (3, 4, 5)
        self.assertEqual(rows[0], (first, first, 6))
        last = (15, 16, 17)
        self.assertEqual(rows[-1], (last, last, 36))
        # Keep the sum exact while moving weight between two distinct orbits.
        with self.assertRaises(ValueError):
            verify_charts(3, [(first, first, 7), *rows[1:-1], (last, last, 35)])
        # A different member of the last orbit preserves order, mass and union.
        with self.assertRaises(ValueError):
            verify_charts(3, [*rows[:-1], (last, (15, 17, 16), 36)])

    def test_pairing_order_and_parallel_edges(self):
        self.assertEqual(list(assignments(1, (1,), (1,))), [
            ((3,), (3,)), ((3,), (5,)), ((5,), (3,)), ((5,), (5,)),
        ])
        self.assertEqual(attached_edges(1, (1,), (1,), (3,), (3,)), (
            (0, 1, 1), (0, 3, 2), (0, 5, 0), (1, 1, 3), (1, 3, 2), (1, 5, 6),
        ))
        pairs = list(assignments(3, (3, 4, 5), (9, 10, 11)))
        self.assertEqual(pairs, sorted(set(pairs)))
        self.assertEqual(len(pairs), 20 * 120)
        self.assertEqual(pairs[0], ((9, 10, 11), (3, 4, 5)))
        self.assertEqual(pairs[-1], ((15, 16, 17), (17, 16, 15)))

    def test_physical_edges_preserve_pairing_and_complement_order(self):
        edges = attached_edges(3, (3, 4, 5), (9, 10, 11), (9, 11, 16), (17, 4, 15))
        self.assertEqual(edges, (
            (0, 3, 3), (0, 4, 4), (0, 5, 5), (0, 9, 6), (0, 10, 0),
            (0, 11, 7), (0, 15, 1), (0, 16, 8), (0, 17, 2),
            (1, 3, 18), (1, 4, 7), (1, 5, 19), (1, 9, 9), (1, 10, 10),
            (1, 11, 11), (1, 15, 8), (1, 16, 20), (1, 17, 6),
        ))

    def test_invalid_or_reused_source_ports(self):
        valid = [(3, 4, 5), (9, 10, 11), (9, 11, 16), (17, 4, 15)]
        for index, replacement in (
            (0, (3, 4, 4)), (1, (9, 10, 12)), (0, (3, 4)), (1, None),
            (2, (9, 9, 16)), (3, (17, 4, 4)), (2, (11, 9, 16)),
            (2, (3, 11, 16)), (3, (17, 10, 15)), (2, (9, 11, 18)),
            (3, (-1, 4, 15)), (2, (9, 11)), (3, (17, 4, 15, 5)),
        ):
            args = valid.copy()
            args[index] = replacement
            with self.subTest(index=index, replacement=replacement):
                with self.assertRaises(ValueError):
                    attached_edges(3, *args)
                if index < 2:
                    with self.assertRaises(ValueError):
                        list(assignments(3, *args[:2]))


if __name__ == "__main__":
    unittest.main()
