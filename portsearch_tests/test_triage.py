import copy
import unittest

from portsearch.model import Graph


class TriageTests(unittest.TestCase):
    def test_free_controls_distinguish_zero_and_nonzero_D(self):
        from portsearch.triage import triage
        from portsearch.triage_verify import verify_triage
        graph = Graph(3, types=[1, 3, 6, 6, 4])
        for edge in [(0, 0, 0), (1, 1, 2), (2, 1, 2), (6, 3, 4), (2, 4, 3)]:
            graph.add_edge(*edge)
        result = triage(graph.dump(), max_images=8)
        report = verify_triage(graph.dump(), result)
        self.assertEqual((report["group_status"], report["D_status"]), ("TORSION_FREE", "ZERO"))
        graph = Graph(1, types=[1, 5, 6])
        for edge in [(0, 0, 0), (1, 1, 2), (6, 2, 1)]:
            graph.add_edge(*edge)
        result = triage(graph.dump(), max_images=8)
        report = verify_triage(graph.dump(), result)
        self.assertEqual((report["group_status"], report["D_status"]), ("TORSION_FREE", "NONZERO"))
        self.assertFalse(report["complete_odd_B_source"])
        self.assertEqual(report["transport"], "fixed_source_presentation_only")
        bad = copy.deepcopy(result)
        bad["free"]["steps"][0]["letter"] = 2
        with self.assertRaises(ValueError):
            verify_triage(graph.dump(), bad)

    def test_actual_torsion_requires_power_and_separation(self):
        from portsearch.triage import triage
        from portsearch.triage_verify import verify_triage
        graph = Graph(3, types=[1, 1, 1])
        for vertex in range(3):
            graph.add_edge(0, vertex, (vertex + 1) % 3)
        result = triage(graph.dump(), max_images=16)
        report = verify_triage(graph.dump(), result)
        self.assertEqual(report["group_status"], "HAS_TORSION")
        self.assertEqual(result["torsion"]["exponent"], 3)
        bad = copy.deepcopy(result)
        bad["images"] = []
        with self.assertRaises(ValueError):
            verify_triage(graph.dump(), bad)
        self.assertEqual(verify_triage(graph.dump(), triage(graph.dump(), max_images=0))["group_status"], "UNKNOWN")

    def test_added_relations_invalidate_an_old_separating_image(self):
        from portsearch.triage import triage
        from portsearch.triage_verify import verify_triage
        graph = Graph(5, types=[1] * 4)
        for vertex in range(3):
            graph.add_edge(0, vertex, (vertex + 1) % 3)
        result = triage(graph.dump(), max_images=16)
        graph.add_edge(0, 3, 3)  # x=1 kills the previously nontrivial torsion root.
        with self.assertRaises(ValueError):
            verify_triage(graph.dump(), result)

    def test_image_portfolio_reaches_order_eleven_without_starvation(self):
        from portsearch.triage import triage
        from portsearch.triage_verify import verify_triage
        graph = Graph(11, types=[1] * 11)
        for vertex in range(11):
            graph.add_edge(0, vertex, (vertex + 1) % 11)
        result = triage(graph.dump(), max_images=8)
        self.assertEqual(verify_triage(graph.dump(), result)["group_status"], "HAS_TORSION")


if __name__ == "__main__":
    unittest.main()
