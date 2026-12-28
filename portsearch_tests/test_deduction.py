"""Admission tests for native ordinary relator completion, including forests."""

import copy
import json
from pathlib import Path
import unittest


class CompletionTests(unittest.TestCase):
    def test_retained_calibration_and_negative_receipts(self):
        from portsearch.deduction_verify import verify
        base = Path(__file__).resolve().parent / "fixtures/E006/receipts"
        outcomes = []
        for path in sorted(base.glob("*.json")):
            data = json.loads(path.read_text())
            data["receipt"]["schema"] = "portsearch-relator-completion-v1"
            result = verify(data["transitions"], data["receipt"])
            outcomes.append(result["outcome"])
        self.assertEqual(outcomes.count("VERIFIED_ORDINARY_ROOT_POWER"), 8)
        self.assertEqual(outcomes.count("UNKNOWN"), 2)

    def test_disconnected_relators_interact_without_joining_component_roots(self):
        from portsearch.deduction import produce
        from portsearch.deduction_verify import verify
        # x=1 on one component, xy=1 on another => y=1, hence xY=1.
        table = [[-1] * 8 for _ in range(3)]
        table[0][0] = table[0][4] = 0
        table[1][0] = 2
        table[2][4] = 1
        table[2][1] = 1
        table[1][3] = 2
        receipt = produce(table, max_work=10000)
        report = verify(table, receipt)
        self.assertEqual(report["basis_rank"], 2)
        self.assertEqual(report["outcome"], "VERIFIED_ORDINARY_ROOT_POWER")
        bad = copy.deepcopy(receipt)
        bad["steps"][0]["vertex_map"][0] = 1
        with self.assertRaises(ValueError):
            verify(table, bad)
        limited = produce(table, max_work=0)
        self.assertEqual(verify(table, limited)["outcome"], "UNKNOWN")

    def test_native_packet_enters_physical_rejection_admission(self):
        from portsearch.deduction import propose_exclusion
        from portsearch.model import Graph
        from portsearch.verify import verify_rejection
        graph = Graph(1, types=[1, 3])
        graph.add_edge(0, 0, 0)
        graph.add_edge(1, 1, 1)
        certificate = propose_exclusion(graph.adj, max_work=1000)
        self.assertIsNotNone(certificate)
        self.assertEqual(verify_rejection(graph.dump(), certificate), graph.edges)
        bad = copy.deepcopy(certificate)
        bad["receipt"]["source_sha256"] = "0" * 64
        with self.assertRaises(ValueError):
            verify_rejection(graph.dump(), bad)


if __name__ == "__main__":
    unittest.main()
