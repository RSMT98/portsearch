import unittest

from portsearch.engine import SearchEngine
from portsearch.model import Graph
from portsearch.verify import verify_coverage, verify_rejection


def scoped_start(k, girth, prefix, **options):
    """Keep the skipped siblings explicitly unexplored, not implicitly proved."""
    graph = Graph(k)
    outside = []
    for depth, index in enumerate(prefix):
        choices = graph.choices()
        outside.extend(prefix[:depth] + [j] for j in range(len(choices)) if j != index)
        graph.push(choices[index])
    engine = SearchEngine(k, girth=girth, **options)
    snapshot = engine.snapshot()
    snapshot["stack"] = [{"next_choice": i + 1} for i in prefix] + [{"next_choice": 0}]
    return SearchEngine(k, girth=girth, snapshot=snapshot, **options), outside


class ResearchEngineTests(unittest.TestCase):
    def test_partial_cycle_closure_rejects_before_all_vertices_exist(self):
        # This connected prefix has an x-loop. The next old-to-old edge makes
        # a y-loop elsewhere, so x=y=1 forces the universal root xY to vanish.
        prefix = [0, 1, 1, 0, 2]
        engine, outside = scoped_start(
            1, 1, prefix, oracle=True,
            oracle_strategy="closure", oracle_schedule="cycles",
        )
        events = engine.advance(1)
        self.assertEqual(events["counters"]["oracle_calls"], 1)
        self.assertEqual(events["counters"]["complete_graphs"], 0)
        self.assertEqual(len(events["terminals"]), 1)
        terminal = events["terminals"][0]
        self.assertEqual(terminal["certificate"]["kind"], "relator_clause")
        self.assertEqual(terminal["address"], prefix + [0])
        self.assertLess(len(engine.graph.types), 7)
        witness = Graph(1)
        for index in terminal["address"]:
            witness.push(witness.choices()[index])
        core = verify_rejection(witness.dump(), terminal["certificate"], rules=engine.rules)
        self.assertEqual(len(core), 2)
        inside = [a for a in engine.frontier() if a[:len(prefix)] == prefix]
        result = verify_coverage(1, 1, events["terminals"], outside + inside, rules=engine.rules)
        self.assertEqual(result["status"], "CHECKED_PARTIAL")
        self.assertEqual(result["rejections"], 1)

    def test_leaf_policy_does_not_run_on_the_same_partial_cycle(self):
        engine, _ = scoped_start(
            1, 1, [0, 1, 1, 0, 2], oracle=True,
            oracle_strategy="closure", oracle_schedule="leaf",
        )
        events = engine.advance(1)
        self.assertEqual(events["counters"]["oracle_calls"], 0)
        self.assertEqual(events["terminals"], [])
        self.assertEqual(len(engine.graph.edges), 6)

    def test_tree_extension_does_not_trigger_cycle_oracle(self):
        engine = SearchEngine(3, oracle=True, oracle_strategy="closure", oracle_schedule="cycles")
        events = engine.advance(1)
        self.assertEqual(len(engine.graph.types), 2)
        self.assertEqual(events["counters"]["oracle_calls"], 0)

    def test_experimental_options_are_snapshot_bound(self):
        options = {
            "lookahead": "hall", "lookahead_limit": 8,
            "oracle": True, "oracle_strategy": "closure", "oracle_schedule": "cycles",
        }
        engine = SearchEngine(3, girth=5, **options)
        engine.advance(32)
        snapshot = engine.snapshot()
        resumed = SearchEngine(3, girth=5, snapshot=snapshot, **options)
        self.assertEqual(engine.advance(24), resumed.advance(24))
        for change in (
            {"lookahead": "empty"}, {"lookahead_limit": 9},
            {"oracle_strategy": "pairwise"}, {"oracle_schedule": "leaf"},
        ):
            with self.assertRaises(ValueError):
                SearchEngine(3, girth=5, snapshot=snapshot, **(options | change))

    def test_invalid_options_cannot_silently_change_the_baseline(self):
        for options in (
            {"lookahead": "approximate"},
            {"lookahead_limit": 0},
            {"lookahead_limit": True},
            {"oracle_strategy": "unchecked"},
            {"oracle_schedule": "sometimes"},
            {"mode": "leaf", "lookahead": "hall"},
            {"mode": "leaf", "oracle_schedule": "cycles"},
        ):
            with self.assertRaises(ValueError):
                SearchEngine(1, **options)


if __name__ == "__main__":
    unittest.main()
