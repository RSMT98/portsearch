"""Whole-space and resumed lazy-SAT covers, checked without trusting the solver."""

import copy
import importlib.util
import shutil
import unittest

SAT = importlib.util.find_spec("pysat") is not None and shutil.which("drat-trim") is not None


@unittest.skipUnless(SAT, "Install .[sat] and drat-trim for Boolean proof integration")
class MatchingTests(unittest.TestCase):
    def test_exact_k1_set_matches_independent_existing_traversal(self):
        from portsearch.matching import MatchingProblem, run, candidate_graphs
        from portsearch.matching_verify import verify_run
        from portsearch.model import Graph
        from portsearch.repair import search_repairs
        result = run(MatchingProblem.uniform(1), max_models=2000)
        self.assertFalse(result["frontier"])
        self.assertEqual(len(result["candidates"]), 360)
        self.assertEqual(verify_run(result)["status"], "CHECKED_EXHAUSTED_WITH_UNRESOLVED")
        reference = search_repairs(Graph(1, types=range(7)).dump(), connectivity="any", max_work=100000)
        edges = lambda dumps: {tuple(sorted(map(tuple, dump["edges"]))) for dump in dumps}
        self.assertEqual(edges(candidate_graphs(result)), edges([c["graph"] for c in reference["candidates"]]))
        self.assertLess(result["stats"]["models"], 1296)
        for mutate in (
            lambda r: r["candidates"].pop(),
            lambda r: r["cuts"][0]["guard"].clear(),
            lambda r: r["problem"].__setitem__("marking", "permuted"),
        ):
            bad = copy.deepcopy(result)
            mutate(bad)
            with self.assertRaises(ValueError):
                verify_run(bad)

    def test_compact_and_legacy_candidates_audit_identically(self):
        from portsearch.matching import MatchingProblem, run, candidate_graphs
        from portsearch.matching_verify import verify_run
        result = run(MatchingProblem.uniform(1), max_models=2000)
        self.assertEqual(result["schema"], "portsearch-matching-run-v2")
        legacy = copy.deepcopy(result)
        legacy["schema"] = "portsearch-matching-run-v1"
        legacy["candidates"] = list(candidate_graphs(result))
        self.assertEqual(verify_run(legacy), verify_run(result))
        for mutate in (
            lambda r: r["candidates"][0].__setitem__(0, True),
            lambda r: r["candidates"][0].__setitem__(0, 0),
            lambda r: r["candidates"][0].__setitem__(0, 10**9),
            lambda r: r["candidates"][0].pop(),
            lambda r: r["candidates"][0].reverse(),
            lambda r: r["candidates"][0].append(r["candidates"][0][-1]),
            lambda r: r["candidates"].append(r["candidates"][0]),
        ):
            bad = copy.deepcopy(result)
            mutate(bad)
            with self.assertRaises(ValueError):
                verify_run(bad)

    def test_eager_girth_guards_preserve_the_exact_scope(self):
        from portsearch.matching import MatchingProblem, run
        from portsearch.matching_verify import verify_run
        problem = MatchingProblem.uniform(1, girth=4)
        eager = run(problem, max_models=2000, initial_girth_probes=200000)
        lazy = run(problem, max_models=2000)
        self.assertEqual(eager["candidates"], lazy["candidates"])
        self.assertEqual(eager["frontier"], lazy["frontier"])
        self.assertGreater(eager["stats"]["initial_girth_probes"], 0)
        self.assertEqual(verify_run(eager)["status"], verify_run(lazy)["status"])

    def test_partial_resume_preserves_the_complement_frontier(self):
        from portsearch.matching import MatchingProblem, run
        from portsearch.matching_verify import verify_run
        problem = MatchingProblem.uniform(1)
        partial = run(problem, max_models=5)
        self.assertTrue(partial["frontier"])
        self.assertEqual(verify_run(partial)["status"], "CHECKED_PARTIAL")
        bad = copy.deepcopy(partial)
        bad["frontier"] = False
        with self.assertRaises(ValueError):
            verify_run(bad)
        final = run(problem, max_models=2000, resume=partial)
        self.assertFalse(final["frontier"])
        self.assertEqual(len(final["candidates"]), 360)
        with self.assertRaises(ValueError):
            run(MatchingProblem.uniform(1, girth=2), resume=partial, max_models=1)

    def test_new_goals_and_completion_have_admitted_cuts(self):
        from portsearch.matching import MatchingProblem, run
        result = run(MatchingProblem.uniform(1), max_models=2000, oracle="goals", oracle_steps=4000)
        self.assertFalse(result["frontier"])
        self.assertEqual(result["candidates"], [])
        self.assertTrue(any(rule["schema"] == "portsearch-rule-v2" for rule in result["rules"]))

    def test_profile_and_fixed_disconnected_scope(self):
        from portsearch.matching import MatchingProblem, run
        from portsearch.model import Graph
        from portsearch.repair import search_repairs
        inventory = (1, 0, 0, 0, 2, 1, 1)
        result = run(MatchingProblem.from_inventory(inventory), max_models=200)
        self.assertFalse(result["frontier"])
        self.assertEqual(result["audit"]["unfiltered_matchings"], 36)
        small = search_repairs(Graph(1, types=range(7)).dump(), connectivity="any", max_work=100000)["candidates"][0]["graph"]
        graph = Graph(3, types=list(range(7)) * 3)
        for offset in (0, 7, 14):
            for label, a, b in small["edges"]:
                graph.add_edge(label, a + offset, b + offset)
        any_result = run(MatchingProblem.from_initial(graph.dump()), max_models=2)
        connected = run(MatchingProblem.from_initial(graph.dump(), connectivity="connected"), max_models=2)
        self.assertEqual(len(any_result["candidates"]), 1)
        self.assertEqual(connected["candidates"], [])
        self.assertEqual(connected["cuts"][0]["certificate"]["kind"], "outside_connectivity")


if __name__ == "__main__":
    unittest.main()
