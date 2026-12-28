import importlib.util
import json
from math import factorial
from pathlib import Path
import shutil
import tempfile
import unittest
from contextlib import redirect_stdout, redirect_stderr
from io import StringIO

from portsearch.cli import main


@unittest.skipUnless(importlib.util.find_spec("pysat") is not None and shutil.which("drat-trim"), "SAT extra and DRAT checker required")
class MatchingCLITests(unittest.TestCase):
    def test_solve_one_size_and_replay_without_trusting_saved_status(self):
        with tempfile.TemporaryDirectory() as temporary, redirect_stdout(StringIO()) as out:
            state = Path(temporary) / "one"
            args = ["solve", "--k", "1", "--state", str(state)]
            self.assertEqual(main([*args, "--models", "1"]), 0)
            self.assertEqual(json.loads(out.getvalue())["status"], "CHECKED_PARTIAL")
            out.seek(0)
            out.truncate()
            self.assertEqual(main([*args, "--models", "2000"]), 0)
            closed = json.loads(out.getvalue())
            self.assertEqual(closed["unfiltered_matchings"], 1296)
            self.assertEqual(closed["status"], "CHECKED_EXCLUDED_IN_SCOPE")
            path = state / "matching.json"
            saved = json.loads(path.read_text())
            saved["audit"]["status"] = "CHECKED_PARTIAL"
            path.write_text(json.dumps(saved))
            before = path.read_bytes()
            for mode in (["--audit-only"], []):
                out.seek(0)
                out.truncate()
                self.assertEqual(main(args + mode), 0)
                self.assertEqual(json.loads(out.getvalue()), closed)
                if mode:
                    self.assertEqual(path.read_bytes(), before)

    def test_solve_larger_inventory_stays_partial_and_rejects_mixed_state(self):
        with tempfile.TemporaryDirectory() as temporary, redirect_stdout(StringIO()), redirect_stderr(StringIO()):
            state = Path(temporary) / "five"
            output = Path(temporary) / "summary.json"
            args = ["solve", "--state", str(state), "--k"]
            for k in ("0", "-1", "2"):
                self.assertEqual(main([*args, k]), 2)
            self.assertFalse(state.exists())
            self.assertEqual(main([*args, "5", "--models", "2", "--workers", "4", "--output", str(output)]), 0)
            result = json.loads(output.read_text())
            self.assertEqual(result["backend"], "matching")
            self.assertEqual(result["workers"], 1)
            self.assertEqual(result["audit"]["unfiltered_matchings"], factorial(15)**4)
            self.assertEqual(result["audit"]["status"], "CHECKED_PARTIAL")
            checkpoint = state / "matching.json"
            saved = checkpoint.read_bytes()
            for k in ("1", "3", "7"):
                for flags in ([], ["--audit-only"]):
                    self.assertEqual(main([*args, k, *flags]), 2)
            self.assertEqual(main([*args, "5", "--output", str(checkpoint)]), 2)
            self.assertEqual(checkpoint.read_bytes(), saved)
            self.assertFalse((state / "base").exists())

    def test_create_resume_and_audit_atomic_state(self):
        with tempfile.TemporaryDirectory() as temporary:
            state = Path(temporary) / "state.json"
            with redirect_stdout(StringIO()), redirect_stderr(StringIO()):
                self.assertEqual(main(["match", "--state", str(state), "--k", "1", "--models", "3", "--oracle", "off"]), 0)
                partial = json.loads(state.read_text())
                self.assertTrue(partial["frontier"])
                self.assertEqual(main(["match", "--state", str(state), "--models", "2000"]), 0)
                final = json.loads(state.read_text())
                self.assertFalse(final["frontier"])
                self.assertEqual(main(["match-audit", "--state", str(state)]), 0)
                exported = Path(temporary) / "candidates.json"
                self.assertEqual(main(["match-export-candidates", "--state", str(state), "--output", str(exported)]), 0)
                packet = json.loads(exported.read_text())
                self.assertEqual(len(packet["candidates"]), final["audit"]["unresolved"])
                from portsearch.verify import verify_graph
                self.assertTrue(verify_graph(packet["candidates"][0], complete=True).complete)
                unchanged = state.read_bytes()
                self.assertEqual(main(["match", "--state", str(state), "--k", "3"]), 2)
                self.assertEqual(state.read_bytes(), unchanged)

    def test_k3_command_preserves_full_scope_and_atomic_resume(self):
        import copy
        from portsearch.component_verify import verify_k3_campaign
        with tempfile.TemporaryDirectory() as temporary:
            state = Path(temporary) / "k3.json"
            with redirect_stdout(StringIO()), redirect_stderr(StringIO()):
                self.assertEqual(main(["k3", "--state", str(state), "--models", "2", "--word-clauses"]), 0)
                partial = json.loads(state.read_text())
                self.assertEqual(partial["audit"]["status"], "CHECKED_PARTIAL_FULL_K3")
                self.assertEqual(partial["audit"]["disconnected"]["status"], "CHECKED_EXCLUDED_DISCONNECTED_K3")
                self.assertEqual(main(["k3", "--state", str(state), "--models", "2"]), 0)
                self.assertEqual(main(["k3-audit", "--state", str(state)]), 0)
                export = Path(temporary) / "unknown.json"
                self.assertEqual(main(["k3-export-candidates", "--state", str(state), "--output", str(export)]), 0)
                bad = copy.deepcopy(partial)
                bad["connected"]["problem"]["girth"] = 2
                with self.assertRaises(ValueError):
                    verify_k3_campaign(bad)
                bad = copy.deepcopy(partial)
                bad["disconnected"]["covers"][0]["cases"].pop()
                with self.assertRaises(ValueError):
                    verify_k3_campaign(bad)
                unchanged = state.read_bytes()
                self.assertEqual(main(["k3", "--state", str(state), "--models", "-1"]), 2)
                self.assertEqual(state.read_bytes(), unchanged)

    def test_component_bound_and_rule_library_are_checked(self):
        from portsearch.obstructions import seed_obstruction_rules
        with tempfile.TemporaryDirectory() as temporary:
            state = Path(temporary) / "small.json"
            library = Path(temporary) / "rules.json"
            library.write_text(json.dumps({"rules": seed_obstruction_rules()}))
            with redirect_stdout(StringIO()), redirect_stderr(StringIO()):
                self.assertEqual(main(["match", "--state", str(state), "--k", "1", "--models", "2000",
                                       "--component-bound", "--rule-library", str(library)]), 0)
                receipt = json.loads(state.read_text())
                self.assertEqual(receipt["audit"]["status"], "CHECKED_EXCLUDED_IN_SCOPE")
                self.assertTrue(any(c["certificate"]["kind"] == "small_odd_component" for c in receipt["cuts"]))
                library.write_text('{"rules":[{}]}')
                unchanged = state.read_bytes()
                self.assertEqual(main(["match", "--state", str(state), "--rule-library", str(library)]), 2)
                self.assertEqual(state.read_bytes(), unchanged)


class TriageCLITests(unittest.TestCase):
    def test_triage_exports_source_bound_facts_and_checks_budget(self):
        from portsearch.model import Graph
        graph = Graph(3, types=[1, 1, 1])
        for vertex in range(3):
            graph.add_edge(0, vertex, (vertex + 1) % 3)
        with tempfile.TemporaryDirectory() as temporary:
            source = Path(temporary) / "source.json"
            output = Path(temporary) / "triage.json"
            source.write_text(json.dumps(graph.dump()))
            with redirect_stdout(StringIO()), redirect_stderr(StringIO()):
                self.assertEqual(main(["triage", "--input", str(source), "--output", str(output)]), 0)
                packet = json.loads(output.read_text())
                self.assertEqual(packet["audit"]["group_status"], "HAS_TORSION")
                self.assertEqual(packet["audit"]["transport"], "fixed_source_presentation_only")
                unchanged = output.read_bytes()
                self.assertEqual(main(["triage", "--input", str(source), "--output", str(output), "--max-images", "-1"]), 2)
                self.assertEqual(output.read_bytes(), unchanged)


if __name__ == "__main__":
    unittest.main()
