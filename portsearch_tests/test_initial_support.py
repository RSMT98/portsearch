"""Initial contradictions use the full named host and only its fixed edges."""
import importlib.util
import json
import shutil
import unittest
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from io import StringIO
from math import factorial
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from portsearch.cli import main
from portsearch.matching import MatchingProblem, candidate_graphs, run
from portsearch.matching_verify import verify_run
from portsearch.model import Graph
from portsearch.support import SupportWorker
from portsearch.verify import verify_rejection


ROOT = Path(__file__).resolve().parents[1]
LAW = ROOT / "portsearch_tests/fixtures/E091-correlated"


def initial(n=15):
    fixture = json.loads((LAW / f"forced-{n}.json").read_bytes())
    counts = fixture["profile"]
    graph = Graph(None, inventory=counts, types=[t for t, number in enumerate(counts) for _ in range(number)])
    for e in fixture["guard"]:
        graph.add_edge(*e)
    return graph


@unittest.skipUnless(shutil.which("c++"), "C++17 compiler required")
class FixedSupportTest(unittest.TestCase):
    def test_partial_proof_ids_and_physical_dependencies(self):
        graph = initial()
        self.assertFalse(graph.complete)
        with SupportWorker() as worker:
            self.assertIsNone(worker.propose(graph, max_work=0))
            proof = worker.propose(graph, max_work=1000000)
            with self.assertRaises(ValueError):
                worker.propose(Graph(5))
        self.assertIsNotNone(proof)
        deps = verify_rejection(graph.dump(), proof)
        self.assertTrue(set(deps) <= set(graph.edges))
        self.assertTrue(deps)
        # A hole in the reserved original range does not name a D-tree edge.
        fake = deepcopy(proof)
        step = next(s for s in fake["steps"] if s["kind"] == "fold")
        step["edge_ids"][0] = len(graph.edges)
        with self.assertRaises(ValueError):
            verify_rejection(graph.dump(), fake)
        missing = graph.dump()
        missing["edges"].remove(list(deps[0]))
        with self.assertRaises(ValueError):
            verify_rejection(missing, proof)

    def test_shortcut_independent_of_sat_and_unit_propagation(self):
        problem = MatchingProblem.from_initial(initial().dump(), connectivity="connected")
        with patch("portsearch.matching._encode", side_effect=AssertionError), \
             patch("portsearch.matching_verify._encoding", side_effect=AssertionError):
            r = run(problem, max_models=0, initial_support_work=200000)
            a = verify_run(json.loads(json.dumps(r)))
            self.assertEqual(a["status"], "CHECKED_EXCLUDED_IN_SCOPE")
            self.assertEqual(a["residual_factorials"], [9, 10, 11, 6])
            self.assertEqual(a["unfiltered_matchings"], factorial(9)*factorial(10)*factorial(11)*factorial(6))
            self.assertEqual(list(candidate_graphs(r)), [])
            self.assertEqual(run(problem, resume=r, max_models=0), r)
        for key, value in (("schema", "no"), ("frontier", True), ("frontier", 0), ("proof", None),
                           ("proof", {"kind": "outside_connectivity"})):
            with self.subTest(key=key), self.assertRaises(ValueError):
                verify_run({**r, key: value})
        for key, value in (("field", "Q"), ("girth", 0), ("marking", "other")):
            with self.assertRaises(ValueError):
                verify_run({**r, "problem": {**r["problem"], key: value}})
        with self.assertRaises(ValueError):
            run(MatchingProblem.uniform(5), resume=r, max_models=0)

    def test_missing_proof_leaves_every_matching_open(self):
        for k in (3, 5, 7, 101):
            problem = MatchingProblem.uniform(k)
            with patch("portsearch.matching._encode", side_effect=AssertionError):
                r = run(problem, initial_support_work=10, max_models=0)
            a = verify_run(r)
            self.assertEqual(a["residual_factorials"], [3*k]*4)
            self.assertEqual(a["frontier"], "all_completions")
            if k < 100:
                self.assertEqual(a["unfiltered_matchings"], factorial(3*k)**4)
            with self.assertRaises(ValueError):
                verify_run({**r, "frontier": False})
            with self.assertRaises(ValueError):
                run(problem, initial_support_work=-4, max_models=0)
            self.assertEqual(list(candidate_graphs(r)), [])

    def test_explicit_anchor_is_a_valid_vertex_and_has_work(self):
        graph = initial()
        problem = MatchingProblem.from_initial(graph.dump())
        for invalid in (-1, len(graph.types), True, 1.0, "0"):
            with self.subTest(anchor=invalid), self.assertRaises(ValueError):
                run(problem, max_models=0, initial_support_work=200000, initial_support_anchor=invalid)
        with self.assertRaises(ValueError):
            run(problem, max_models=0, initial_support_anchor=1)
        result = run(problem, max_models=0, initial_support_work=200000, initial_support_anchor=1)
        self.assertEqual(result["policy"]["initial_support_anchor"], 1)
        self.assertEqual(result["audit"], verify_run(result))

    @unittest.skipUnless(importlib.util.find_spec("pysat"), "SAT fallback")
    def test_resume_from_prefix_and_into_regular_match(self):
        p = MatchingProblem.uniform(3)
        cap = run(p, max_models=0, initial_support_work=50)
        first = run(p, max_models=1, initial_support_work=50, resume=cap)
        self.assertTrue(first["frontier"])
        self.assertEqual(first["stats"]["models"], 1)
        self.assertEqual(first["stats"]["initial_support_calls"], 1)
        # Nothing gets discarded on a failed root probe of a regular ledger.
        last = run(p, max_models=0, initial_support_work=50, resume=first)
        self.assertEqual(last["cuts"], first["cuts"])
        self.assertEqual(last["candidates"], first["candidates"])
        verify_run(last)

    def test_cli_prefix_at_multiple_sizes(self):
        with TemporaryDirectory() as d, redirect_stderr(StringIO()), redirect_stdout(StringIO()):
            for k in (1, 3, 5, 7):
                path = Path(d)/str(k)
                args = ["solve", "--state", str(path), "--k", str(k)]
                self.assertEqual(main([*args, "--models", "0", "--initial-support-work", "1000"]), 0)
                data = json.loads((path/"matching.json").read_bytes())
                self.assertEqual(data["audit"], verify_run(data))
                self.assertEqual(data["frontier"], k != 1)
                self.assertEqual(main([*args, "--audit-only"]), 0)
            self.assertEqual(main([*args, "--initial-support-work", "-4"]), 2)
            base = Path(d)/"fixed.json"
            base.write_text(json.dumps(initial().dump()))
            state = Path(d)/"certificate.json"
            args = ["--state", str(state)]
            self.assertEqual(main(["match", *args, "--initial", str(base), "--models", "0",
                                   "--initial-support-work", "100000"]), 0)
            self.assertEqual(main(["match-audit", *args]), 0)
            self.assertEqual(main(["match-export-candidates", *args]), 0)
            self.assertEqual(main(["match", *args]), 0)


if __name__ == "__main__":
    unittest.main()
