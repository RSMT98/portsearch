import json
import unittest

from portsearch.benchmark import rooted_canonical_key, run_benchmarks
from portsearch.model import Graph, INV, POS, TYPES


def _complete_identity_graph():
    graph = Graph(1, types=range(7))
    for label in POS:
        sources = [vertex for vertex, ports in enumerate(TYPES) if label in ports]
        targets = [vertex for vertex, ports in enumerate(TYPES) if INV[label] in ports]
        for source, target in zip(sources, targets):
            graph.add_edge(label, source, target)
    return graph


class BenchmarkTests(unittest.TestCase):
    def test_rooted_key_preserves_signed_ports_under_vertex_relabeling(self):
        graph = _complete_identity_graph()
        renamed = (3, 0, 6, 2, 5, 1, 4)
        types = [None] * 7
        for old, new in enumerate(renamed):
            types[new] = graph.types[old]
        changed = Graph(1, types=types)
        for label, source, target in reversed(graph.edges):
            changed.add_edge(label, renamed[source], renamed[target])
        self.assertEqual(
            rooted_canonical_key(graph),
            rooted_canonical_key(changed, root=renamed[0]),
        )
        self.assertEqual(len(rooted_canonical_key(graph)[1]), 7)
        with self.assertRaises(ValueError):
            rooted_canonical_key(changed)

    def test_rooted_key_rejects_disconnected_or_invalid_roots(self):
        graph = Graph(1, types=(0, 1))
        for root in (False, -1, 2):
            with self.subTest(root=root), self.assertRaises(ValueError):
                rooted_canonical_key(graph, root=root)
        with self.assertRaises(ValueError):
            rooted_canonical_key(graph)

    def test_benchmarks_check_exact_sets_rollback_and_conjunctive_transfer(self):
        result = run_benchmarks(micro_proposals=8)
        json.dumps(result, allow_nan=False)
        exhaustive = result["fixed_filter_exhaustive"]
        self.assertFalse(exhaustive["fixed_filters"]["dynamic_oracle"])
        self.assertEqual(exhaustive["fixed_filters"]["rule_ids"], [])
        self.assertEqual([case["girth"] for case in exhaustive["cases"]], [1, 5])
        for case in exhaustive["cases"]:
            with self.subTest(girth=case["girth"]):
                self.assertTrue(case["exact_rooted_sets_equal"])
                arms = [
                    case["naive_four_permutations"],
                    case["canonical_leaf"],
                    case["canonical_incremental"],
                ]
                self.assertEqual(len({arm["rooted_set_sha256"] for arm in arms}), 1)
                self.assertEqual(len({arm["remaining_rooted_graphs"] for arm in arms}), 1)
                self.assertEqual(
                    arms[0]["algorithmic_work"]["four_permutation_assignments"], 6**4
                )
                self.assertEqual(
                    arms[0]["algorithmic_work"]["connected_graphs"],
                    arms[1]["algorithmic_work"]["complete_graphs"],
                )
                for arm in arms:
                    self.assertGreaterEqual(arm["wall_seconds"], 0)
                    self.assertEqual(arm["duplicate_rooted_keys"], 0)
        self.assertEqual(
            exhaustive["cases"][1]["naive_four_permutations"]["remaining_rooted_graphs"],
            0,
        )

        updates = result["partial_update_microbenchmarks"]["cases"]
        self.assertEqual([case["k"] for case in updates], [3, 9, 33, 101])
        for case in updates:
            with self.subTest(k=case["k"]):
                self.assertEqual(case["vertices"], 7 * case["k"])
                self.assertTrue(case["decisions_equal"])
                self.assertTrue(case["rollback_restored_graph"])
                self.assertEqual(case["rollbacks"], case["proposals"])
                self.assertGreater(case["rejected"], 0)
                self.assertLess(case["rejected"], case["proposals"])
                full = case["full_rescan"]["algorithmic_work"]
                dirty = case["dirty_start_dsu"]["algorithmic_work"]
                self.assertEqual(
                    case["word_walk_steps_saved"],
                    full["word_walk_steps"] - dirty["word_walk_steps"],
                )
                for counters in (full, dirty):
                    self.assertTrue(all(type(value) is int for value in counters.values()))
                    self.assertTrue(all(value >= 0 for value in counters.values()))
                    self.assertLessEqual(counters["word_walk_steps"], counters["steps"])
                self.assertGreater(full["full_scans"], 0)
                self.assertGreater(dirty["dirty_starts"], 0)

        transfer = result["cross_size_proof_transfer"]
        self.assertEqual(len(transfer["rule_id"]), 64)
        self.assertTrue(transfer["individual_premises_are_not_banned"])
        self.assertTrue(transfer["relators_use_disjoint_vertex_sets"])
        basepoints = []
        for case in transfer["cases"]:
            self.assertEqual(case["rule_id"], transfer["rule_id"])
            self.assertTrue(case["partial_graphs_validated"])
            self.assertEqual(
                [control["present_premises"] for control in case["controls"]],
                [[0], [1], [0, 1]],
            )
            self.assertEqual(
                [
                    control["after_rule_transfer_rejected"]
                    for control in case["controls"]
                ],
                [False, False, True],
            )
            for control in case["controls"]:
                self.assertFalse(control["before_rule_transfer_rejected"])
                self.assertTrue(control["full_rescan_agrees"])
            pair = case["controls"][-1]
            left, right = pair["planted_paths"]
            self.assertFalse(set(left[:-1]) & set(right[:-1]))
            self.assertGreater(pair["verified_dependency_edges"], 0)
            basepoints.append((left[0], right[0]))
        self.assertEqual(len(basepoints), len(set(basepoints)))

    def test_invalid_benchmark_configuration_fails_before_running(self):
        for options in (
            {"seed": True},
            {"micro_proposals": True},
            {"micro_proposals": 2},
            {"girths": ()},
            {"girths": (1, 1)},
            {"girths": (0,)},
            {"girths": (True,)},
            {"girths": None},
        ):
            with self.subTest(options=options), self.assertRaises(ValueError):
                run_benchmarks(**options)


if __name__ == "__main__":
    unittest.main()
