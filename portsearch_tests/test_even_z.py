import unittest

from portsearch.constraints import check_full
from portsearch.model import Graph
from portsearch.verify import verify_rejection, verify_rule


class EvenZTests(unittest.TestCase):
    def test_signed_even_family_has_checked_odd_factor_packets(self):
        from portsearch.obstructions import even_z_rule
        for exponent in range(-30, 31, 2):
            verify_rule(even_z_rule(exponent))
        for invalid in (1, -3, True, 3000):
            with self.assertRaises(ValueError):
                even_z_rule(invalid)

    def test_chain_detector_retains_actual_physical_dependencies(self):
        from portsearch.obstructions import even_z_obstruction
        graph = Graph(3, types=[5, 0, 4, 6])
        for edge in [(0, 0, 1), (1, 0, 3), (2, 1, 2), (2, 2, 3)]:
            graph.add_edge(*edge)
        self.assertIsNone(check_full(graph))
        found, work = even_z_obstruction(graph, max_steps=1000)
        self.assertIsNotNone(found)
        rule, certificate = found
        self.assertLess(work, 1000)
        self.assertEqual(set(verify_rejection(graph.dump(), certificate, rules=[rule])), set(graph.edges))
        self.assertEqual(even_z_obstruction(graph, max_steps=0), (None, 0))


if __name__ == "__main__":
    unittest.main()
