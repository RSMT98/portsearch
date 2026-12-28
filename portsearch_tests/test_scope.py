"""Inventory and connectivity are part of the checked problem, not heuristics."""

import copy
import unittest

from portsearch.model import Graph
from portsearch.repair import search_repairs
from portsearch.verify import verify_graph, verify_repair_coverage, verify_rejection


class ScopeTests(unittest.TestCase):
    def test_explicit_nonuniform_inventory(self):
        # beta(0,0,1): five vertices, selected count one, 36 raw matchings.
        inventory = (1, 0, 0, 0, 2, 1, 1)
        graph = Graph(None, types=[0, 4, 4, 5, 6], inventory=inventory)
        dump = graph.dump()
        self.assertEqual(dump["schema"], "portsearch-graph-v2")
        self.assertEqual(verify_graph(dump).inventory, inventory)
        result = search_repairs(dump, connectivity="any", max_work=100000)
        self.assertTrue(result["exhausted"])
        self.assertEqual(result["audit"]["inventory"], list(inventory))
        self.assertEqual(result["audit"]["connectivity"], "any")
        with self.assertRaises(ValueError):
            verify_repair_coverage(dump, 1, [], [[]])
        for changed in ([True, 0, 0, 0, 2, 1, 1], [1, 0, 0, 0, 1, 1, 1]):
            bad = copy.deepcopy(dump)
            bad["inventory"] = changed
            with self.assertRaises(ValueError):
                verify_graph(bad)

    def test_all_k1_named_matchings_have_checked_coverage(self):
        graph = Graph(1, types=range(7))
        result = search_repairs(graph.dump(), connectivity="any", max_work=100000)
        self.assertTrue(result["exhausted"])
        self.assertEqual(len(result["candidates"]), 360)
        self.assertEqual(result["audit"]["status"], "CHECKED_EXHAUSTED_WITH_UNRESOLVED")
        with self.assertRaises(ValueError):
            verify_repair_coverage(graph.dump(), 1, result["terminals"], [])

    def test_disconnected_complete_graph_survives_without_connectivity_filter(self):
        # Three copies of an actual four-root-surviving k=1 graph.
        small = search_repairs(Graph(1, types=range(7)).dump(), connectivity="any", max_work=100000)["candidates"][0]["graph"]
        graph = Graph(3, types=list(range(7)) * 3)
        for offset in (0, 7, 14):
            for label, source, target in small["edges"]:
                graph.add_edge(label, source + offset, target + offset)
        result = search_repairs(graph.dump(), connectivity="any", max_work=0)
        self.assertEqual(len(result["candidates"]), 1)
        self.assertEqual(result["audit"]["unresolved"], 1)
        with self.assertRaises(ValueError):
            search_repairs(graph.dump(), max_work=0)

    def test_even_inventory_does_not_inherit_odd_goal_exclusions(self):
        graph = Graph(None, types=[1], inventory=(2,) * 7)
        graph.add_edge(0, 0, 0)
        dump = graph.dump()
        verify_graph(dump)
        with self.assertRaises(ValueError):
            verify_rejection(dump, {"kind": "universal_power", "root": [2],
                                    "exponent": 1, "vertices": [0, 0]})


if __name__ == "__main__":
    unittest.main()
