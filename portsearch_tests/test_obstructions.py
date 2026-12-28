"""New terminal contracts, checked through the public admission boundary."""

import copy
import unittest

from portsearch.verify import verify_rule
from portsearch.words import fingerprint


def support_rule(premises, reductions, bound):
    return {
        "schema": "portsearch-rule-v2", "context": "odd-B/F2/phase41-v1",
        "premises": premises,
        "derivation": [{"op": "premise", "index": i} for i in range(len(premises))],
        "conclusion": {"kind": "d_support", "reductions": reductions,
                       "equalities": [], "bound": bound},
    }


class NewTerminalTests(unittest.TestCase):
    def test_d_zero_beyond_all_four_protected_root_powers(self):
        # <x,y,z,w | x, yZ, zw> is infinite cyclic with D=0.
        proof = support_rule([[0], [1, 5], [2, 6]], [
            {"source": 0, "letter": 0}, {"source": 1, "letter": 1},
            {"source": 2, "letter": 6},
        ], 0)
        self.assertEqual(verify_rule(proof), fingerprint(proof))
        for mutate in (
            lambda p: p["premises"].__setitem__(1, [1, 2]),
            lambda p: p["conclusion"]["reductions"].pop(),
            lambda p: p.__setitem__("context", "arbitrary-group"),
        ):
            bad = copy.deepcopy(proof)
            mutate(bad)
            with self.assertRaises(ValueError):
                verify_rule(bad)

    def test_binomial_and_general_odd_factor(self):
        proof = support_rule([[0], [1, 6]], [
            {"source": 0, "letter": 0}, {"source": 1, "letter": 6},
        ], 2)
        verify_rule(proof)
        proof["conclusion"]["bound"] = 0
        with self.assertRaises(ValueError):
            verify_rule(proof)
        factor = support_rule([[0, 3]], [], 0)
        factor["conclusion"] = {
            "kind": "odd_factor", "left": [[], [1], [6]], "factors": [[2]],
            "reductions": [{"source": 0, "letter": 0}], "equalities": [],
        }
        verify_rule(factor)
        for mutate in (
            lambda p: p["conclusion"]["left"].append([0]),
            lambda p: p["conclusion"].__setitem__("factors", [[6]]),
            lambda p: p["conclusion"].__setitem__("factors", []),
        ):
            bad = copy.deepcopy(factor)
            mutate(bad)
            with self.assertRaises(ValueError):
                verify_rule(bad)

    def test_general_tf_roots_are_not_ordinary_facts(self):
        from portsearch.algebra_verify import verify_fact
        fact = {
            "schema": "portsearch-group-fact-v1", "premises": [[0, 0]],
            "derivation": [{"op": "premise", "index": 0},
                           {"op": "tf_root", "source": 0, "root": [0], "exponent": 2}],
            "conclusion": {"word": [0], "assumptions": ["torsion_free"]},
        }
        self.assertEqual(verify_fact(fact)["assumptions"], ["torsion_free"])
        bad = copy.deepcopy(fact)
        bad["conclusion"]["assumptions"] = []
        with self.assertRaises(ValueError):
            verify_fact(bad)
        # An unrelated conditional node must not contaminate an ordinary fact.
        fact["derivation"].append({"op": "premise", "index": 0})
        fact["conclusion"] = {"word": [0, 0], "assumptions": []}
        self.assertEqual(verify_fact(fact)["assumptions"], [])
        proof = support_rule([[0, 0], [1, 6]], [
            {"source": 2, "letter": 0}, {"source": 1, "letter": 6},
        ], 2)
        proof["derivation"].append({"op": "tf_root", "source": 0, "root": [0], "exponent": 2})
        verify_rule(proof)
        proof["derivation"][-1]["root"] = [1]
        with self.assertRaises(ValueError):
            verify_rule(proof)

    def test_goal_discovery_rejects_connected_and_disconnected_controls(self):
        from portsearch.constraints import check_full
        from portsearch.model import Graph
        from portsearch.rules import discover
        from portsearch.verify import verify_rejection
        for connected in (False, True):
            graph = Graph(1, types=[1, 5, 6] + ([4, 0] if connected else []))
            for edge in [(0, 0, 0), (1, 1, 2), (6, 2, 1)] + (
                [(6, 1, 3), (2, 3, 0), (2, 4, 2)] if connected else []
            ):
                graph.add_edge(*edge)
            self.assertIsNone(check_full(graph))
            rules = discover(graph, strategy="goals", max_steps=2000)
            self.assertEqual(len(rules), 1)
            self.assertEqual(rules[0]["conclusion"]["bound"], 2)
            certificate = check_full(graph, rules=rules)
            self.assertIsNotNone(certificate)
            # Bridges and unrelated unused vertices are not proof dependencies.
            self.assertEqual(verify_rejection(graph.dump(), certificate, rules=rules),
                             [(0, 0, 0), (1, 1, 2), (6, 2, 1)])

    def test_goal_strategy_is_resumable_and_coverage_checked(self):
        from portsearch.engine import SearchEngine
        from portsearch.verify import verify_coverage
        engine = SearchEngine(1, oracle=True, oracle_strategy="goals")
        engine.advance(0)
        resumed = SearchEngine(1, oracle=True, oracle_strategy="goals", snapshot=engine.snapshot())
        events = resumed.advance(100000)
        result = verify_coverage(1, 1, events["terminals"], resumed.frontier(), resumed.rules)
        # A richer oracle spends its finite budget differently. Exhaustion
        # does not license suppressing the candidates it could not decide.
        expected = "CHECKED_EXHAUSTED_WITH_UNRESOLVED" if events["candidates"] else "CHECKED_EXCLUDED_IN_SCOPE"
        self.assertEqual(result["status"], expected)
        self.assertEqual(result["unresolved"], len(events["candidates"]))
        self.assertEqual(resumed.frontier(), [])


if __name__ == "__main__":
    unittest.main()
