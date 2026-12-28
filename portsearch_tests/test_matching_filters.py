"""Correctness controls for bounded fixed-path girth proposals."""

import unittest

from portsearch.matching_filters import girth_guards
from portsearch.model import Graph
from portsearch.verify import verify_rejection


class MatchingFilterTests(unittest.TestCase):
    def test_guards_use_actual_fixed_paths_and_survive_budget_truncation(self):
        graph = Graph(1, types=range(7))
        graph.add_edge(1, 1, 3)
        graph.add_edge(2, 3, 4)
        graph.add_edge(6, 0, 4)
        full, probes = girth_guards(graph, 5)
        self.assertTrue(any(len(cut["certificate"]["labels"]) > 1 for cut in full))
        self.assertGreater(probes, 0)
        for budget in (0, 1, 20, probes, probes + 1):
            cuts, charged = girth_guards(graph, 5, max_probes=budget)
            self.assertLessEqual(charged, budget)
            for cut in cuts:
                self.assertIn(cut, full)
                witness = Graph(1, types=range(7))
                for edge in graph.edges + [tuple(edge) for edge in cut["guard"]]:
                    witness.add_edge(*edge)
                verify_rejection(witness.dump(), cut["certificate"], 5)
        self.assertEqual(girth_guards(graph, 1), ([], 0))
        for budget in (-1, True):
            with self.assertRaises(ValueError):
                girth_guards(graph, 5, max_probes=budget)


if __name__ == "__main__":
    unittest.main()
