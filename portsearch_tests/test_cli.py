from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import sqlite3
import tempfile
import unittest

from portsearch.cli import main
from portsearch.persistence import Store
from portsearch.words import canonical_json


class SearchPolicyCliTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.path = Path(self.temporary.name) / "search.db"

    def tearDown(self):
        self.temporary.cleanup()

    def invoke(self, *options):
        output, error = io.StringIO(), io.StringIO()
        with redirect_stdout(output), redirect_stderr(error):
            code = main(["search", "--db", str(self.path), *options])
        return code, output.getvalue(), error.getvalue()

    def test_explicit_policy_propagates_and_unspecified_resume_keeps_it(self):
        code, output, error = self.invoke(
            "--steps", "1", "--max-k", "1", "--girths", "1", "--quantum", "1",
            "--no-oracle", "--empty-library", "--oracle-strategy", "pairwise",
            "--oracle-schedule", "cycles", "--lookahead", "empty", "--lookahead-limit", "3",
            "--core-fallback", "--core-product-limit", "0",
        )
        self.assertEqual((code, error), (0, ""))
        config = json.loads(output)["config"]
        self.assertFalse(config["oracle"])
        self.assertEqual(config["oracle_strategy"], "pairwise")
        self.assertEqual(config["oracle_schedule"], "cycles")
        self.assertEqual(config["lookahead"], "empty")
        self.assertEqual(config["lookahead_limit"], 3)
        self.assertTrue(config["core_fallback"])
        self.assertEqual(config["core_product_limit"], 0)
        code, output, error = self.invoke("--steps", "1")
        self.assertEqual((code, error), (0, ""))
        self.assertEqual(json.loads(output)["config"], config)
        with Store(self.path, readonly=True) as store:
            saved = json.loads(store.db.execute("SELECT snapshot FROM dimensions").fetchone()[0])
            self.assertFalse(saved["config"]["oracle"])
            self.assertTrue(saved["config"]["core_fallback"])

    def test_new_session_uses_closure_and_leaf_without_enabling_core(self):
        code, output, error = self.invoke("--steps", "0")
        self.assertEqual((code, error), (0, ""))
        config = json.loads(output)["config"]
        self.assertEqual(config["oracle_strategy"], "closure")
        self.assertEqual(config["oracle_schedule"], "leaf")
        self.assertEqual(config["lookahead"], "off")
        self.assertFalse(config["core_fallback"])

    def test_explicit_conflicts_reject_without_rewriting_saved_options(self):
        code, output, error = self.invoke(
            "--steps", "0", "--oracle-strategy", "pairwise",
            "--lookahead", "hall", "--core-fallback",
        )
        self.assertEqual((code, error), (0, ""))
        config = json.loads(output)["config"]
        for options in (
            ("--oracle-strategy", "closure"), ("--oracle-schedule", "cycles"),
            ("--lookahead", "off"), ("--lookahead-limit", "65"),
            ("--no-core-fallback",), ("--core-product-limit", "0"), ("--no-oracle",),
        ):
            with self.subTest(options=options):
                code, output, error = self.invoke("--steps", "0", *options)
                self.assertEqual((code, output), (2, ""))
                self.assertIn("options differ", json.loads(error)["error"])
        with Store(self.path, readonly=True) as store:
            self.assertEqual(store.config, config)

    def test_legacy_resume_accepts_explicit_historical_defaults_but_not_new_defaults(self):
        self.assertEqual(self.invoke("--steps", "0")[0], 0)
        with Store(self.path, readonly=True) as store:
            legacy = {
                key: "portsearch-session-v1" if key == "schema" else store.config[key]
                for key in ("schema", "max_k", "girths", "quantum", "mode", "oracle", "seeds")
            }
        with sqlite3.connect(self.path) as database:
            database.execute(
                "UPDATE meta SET value=? WHERE key='config'", (canonical_json(legacy),),
            )
        for options in (
            (), ("--oracle-strategy", "pairwise", "--oracle-schedule", "leaf",
                 "--lookahead", "off", "--lookahead-limit", "64",
                 "--no-core-fallback", "--core-product-limit", "200000"),
        ):
            with self.subTest(options=options):
                code, output, error = self.invoke("--steps", "0", *options)
                self.assertEqual((code, error), (0, ""))
                self.assertEqual(json.loads(output)["config"], legacy)
        code, output, error = self.invoke("--steps", "0", "--oracle-strategy", "closure")
        self.assertEqual((code, output), (2, ""))
        self.assertIn("options differ", json.loads(error)["error"])
        with Store(self.path, readonly=True) as store:
            self.assertEqual(store.config, legacy)

    def test_invalid_limits_and_incompatible_options_do_not_create_database(self):
        for options in (
            ("--lookahead-limit", "0"), ("--core-product-limit", "-1"),
            ("--mode", "leaf", "--lookahead", "hall"),
            ("--mode", "leaf", "--oracle-schedule", "cycles"),
        ):
            with self.subTest(options=options):
                code, output, error = self.invoke("--steps", "0", *options)
                self.assertEqual((code, output), (2, ""))
                self.assertTrue(json.loads(error)["error"])
                self.assertFalse(self.path.exists())


class CycleReductionCliTests(unittest.TestCase):
    def test_replay_preserves_the_graph_and_binds_an_interrupted_proof(self):
        from portsearch.model import Graph
        graph = Graph(3, types=[1, 1, 1])
        graph.add_edge(0, 0, 1)
        graph.add_edge(0, 1, 2)
        with tempfile.TemporaryDirectory() as work:
            source, proof, summary = (Path(work) / f"{n}.json" for n in ("graph", "proof", "audit"))
            source.write_text(json.dumps(graph.dump()))
            produce = ["reduce-cycles", "--input", str(source), "--max-steps", "1"]
            replay = ["reduce-cycles-audit", "--input", str(source), "--proof", str(proof)]
            self.assertEqual(main([*produce, "--output", str(proof)]), 0)
            self.assertEqual(main([*replay, "--output", str(summary)]), 0)
            audit = json.loads(summary.read_bytes())
            self.assertEqual((audit["remaining_edges"], audit["group_status"]), (1, "UNKNOWN"))
            original = proof.read_bytes()
            with redirect_stderr(io.StringIO()):
                self.assertEqual(main([*produce, "--output", str(source)]), 2)
                self.assertEqual(main([*replay, "--output", str(proof)]), 2)
                self.assertEqual(proof.read_bytes(), original)
                self.assertEqual(json.loads(source.read_bytes()), graph.dump())
                graph.add_edge(0, 2, 0)
                source.write_text(json.dumps(graph.dump()))
                self.assertEqual(main(replay), 2)


if __name__ == "__main__":
    unittest.main()
