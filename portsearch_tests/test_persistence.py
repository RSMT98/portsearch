import copy
import json
from pathlib import Path
import sqlite3
import tempfile
import unittest
from unittest.mock import patch

from portsearch.bounds import excluded_range, minimum_vertices, verify_range
from portsearch.constraints import check_full
from portsearch.model import Graph, INV, TYPES
from portsearch.persistence import Store, configuration
from portsearch.rules import seed_rules
from portsearch.words import canonical_json, fingerprint


def legacy_range(girth, minimum, upper):
    return {
        "schema": "portsearch-moore-range-v1",
        "girth": girth,
        "minimum_vertices": minimum,
        "odd_k_from": 1,
        "odd_k_through": upper,
        "scope": "connected uniform B graphs with the declared minimum girth",
    }


def legacy_configuration(**options):
    config = configuration(**options)
    return {
        key: "portsearch-session-v1" if key == "schema" else config[key]
        for key in ("schema", "max_k", "girths", "quantum", "mode", "oracle", "seeds")
    }


class ModelTests(unittest.TestCase):
    def test_creation_and_undo_restore_every_port(self):
        graph = Graph(3)
        original = graph.dump()
        for _ in range(10):
            choices = graph.choices()
            graph.push(choices[-1])
        for _ in range(10):
            graph.pop()
        self.assertEqual(graph.dump(), original)
        self.assertEqual(graph.next_port(), (0, 2))
        self.assertEqual(graph.counts, [1, 0, 0, 0, 0, 0, 0])
        self.assertEqual(graph.edge_depth, {})

    def test_signed_loop_uses_two_distinct_ports(self):
        graph = Graph(1, types=[1])
        edge = graph.add_edge(4, 0, 0)
        self.assertEqual(edge, (0, 0, 0))
        self.assertEqual(graph.adj[0][0], 0)
        self.assertEqual(graph.adj[0][4], 0)
        graph.pop()
        self.assertTrue(all(v == -1 for v in graph.adj[0]))

    def test_invalid_quota_and_ports_leave_no_valid_graph(self):
        for k in (0, -1, 2, True):
            with self.assertRaises(ValueError):
                Graph(k)
        with self.assertRaises(ValueError):
            Graph(1, types=[0, 0])
        graph = Graph(1)
        with self.assertRaises(ValueError):
            graph.add_edge(0, 0, 0)
        self.assertEqual(graph.edges, [])
        self.assertEqual(INV[INV[2]], 2)
        self.assertNotEqual(set(TYPES[0]), {0, 3, 4})  # Old pilot alphabet/type.


class BoundTests(unittest.TestCase):
    def test_exact_bound_and_scope(self):
        proof = excluded_range(7)
        self.assertLess(7 * proof["odd_k_through"], proof["minimum_vertices"])
        self.assertGreaterEqual(7 * (proof["odd_k_through"] + 2), proof["minimum_vertices"])
        self.assertEqual(verify_range(proof)["status"], "CHECKED_GIRTH_RANGE_EXCLUSION")
        bad = copy.deepcopy(proof)
        bad["odd_k_through"] += 2
        with self.assertRaises(ValueError):
            verify_range(bad)
        bad = copy.deepcopy(proof)
        bad["scope"] = "all torsion-free groups"
        with self.assertRaises(ValueError):
            verify_range(bad)
        for g in (0, -1, True, 4097):
            with self.assertRaises(ValueError):
                minimum_vertices(g)


class PersistenceTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)

    def tearDown(self):
        self.temporary.cleanup()

    def test_new_session_policy_defaults_are_explicit(self):
        config = configuration()
        self.assertEqual(config["schema"], "portsearch-session-v2")
        self.assertEqual(config["oracle_strategy"], "closure")
        self.assertEqual(config["oracle_schedule"], "leaf")
        self.assertEqual(config["lookahead"], "off")
        self.assertEqual(config["lookahead_limit"], 64)
        self.assertFalse(config["core_fallback"])
        self.assertEqual(config["core_product_limit"], 200000)
        self.assertTrue(config["oracle"])

    def test_invalid_policy_values_are_rejected_without_creating_a_database(self):
        for options in (
            {"oracle": 1}, {"seeds": 0}, {"core_fallback": 1},
            {"core_fallback": "false"}, {"core_fallback": None},
            {"lookahead_limit": 0}, {"lookahead_limit": True}, {"lookahead_limit": 1.5},
            {"core_product_limit": -1}, {"core_product_limit": True},
            {"core_product_limit": 1.5}, {"core_product_limit": None},
            {"mode": "other"}, {"lookahead": "other"},
            {"oracle_strategy": "other"}, {"oracle_schedule": "other"},
            {"mode": "leaf", "lookahead": "empty"},
            {"mode": "leaf", "oracle_schedule": "cycles"},
            {"max_k": True}, {"quantum": True}, {"girths": [True]},
        ):
            with self.subTest(options=options), self.assertRaises(ValueError):
                configuration(**options)
        config = configuration(core_fallback=True, core_product_limit=0)
        path = self.root / "invalid-policy.db"
        config["core_fallback"] = 1
        with self.assertRaises(ValueError):
            Store(path, config)
        self.assertFalse(path.exists())

    def test_policy_roundtrip_reaches_new_and_restored_engines_and_binds_resume(self):
        path = self.root / "policy.db"
        config = configuration(
            max_k=1, girths=[1], quantum=4, oracle=False, seeds=False,
            lookahead="hall", lookahead_limit=5, oracle_strategy="closure",
            oracle_schedule="cycles", core_fallback=True, core_product_limit=17,
        )
        policy_fields = (
            "mode", "oracle", "lookahead", "lookahead_limit", "oracle_strategy",
            "oracle_schedule", "core_fallback", "core_product_limit",
        )
        for first_run in (True, False):
            with Store(path, config if first_run else None) as store:
                self.assertEqual(store.config, config)
                store.run(4)
                saved = json.loads(store.db.execute("SELECT snapshot FROM dimensions").fetchone()[0])
                self.assertEqual(
                    {field: saved["config"][field] for field in policy_fields},
                    {field: config[field] for field in policy_fields},
                )
                store.audit()
        for field, value in (
            ("oracle", True), ("lookahead", "off"), ("lookahead_limit", 6),
            ("oracle_strategy", "pairwise"), ("oracle_schedule", "leaf"),
            ("core_fallback", False), ("core_product_limit", 18),
        ):
            changed = {**config, field: value}
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "options differ"):
                Store(path, changed)

    def test_legacy_config_and_snapshots_keep_their_readonly_meaning(self):
        path = self.root / "legacy.db"
        legacy = legacy_configuration(max_k=1, girths=[1], quantum=4, oracle=False, seeds=False)
        with Store(path, configuration(
            max_k=1, girths=[1], quantum=4, oracle=False, seeds=False, oracle_strategy="pairwise",
        )) as store:
            store.run(4)
            snapshot = json.loads(store.db.execute("SELECT snapshot FROM dimensions").fetchone()[0])
            snapshot["schema"] = "portsearch-engine-v1"
            snapshot["config"] = {
                field: snapshot["config"][field] for field in ("k", "girth", "mode", "oracle")
            }
            snapshot["config_sha256"] = fingerprint(snapshot["config"])
            snapshot["counters"] = {
                field: snapshot["counters"][field] for field in (
                    "work", "edge_trials", "prunes", "complete_graphs",
                    "unresolved", "backtracks", "learned_rules",
                )
            }
            with store.db:
                store._set("config", legacy)
                store._set("implementation", "historical-source-fingerprint")
                store.db.execute(
                    "UPDATE dimensions SET snapshot=?,counters=?",
                    (canonical_json(snapshot), canonical_json(snapshot["counters"])),
                )
        with patch("portsearch.persistence.SearchEngine", side_effect=AssertionError("must not construct")):
            with Store(path, readonly=True) as store:
                self.assertEqual(store.config, legacy)
                self.assertEqual(store.status()["config"], legacy)
                self.assertEqual(store.audit()["status"], "CHECKED_PARTIAL")
                store.export_rules()
                store.export_candidates()
                store.validate_resume_options({
                    "oracle_strategy": "pairwise", "oracle_schedule": "leaf",
                    "lookahead": "off", "lookahead_limit": 64,
                    "core_fallback": False, "core_product_limit": 200000,
                })
                with self.assertRaisesRegex(ValueError, "options differ"):
                    store.validate_resume_options({"oracle_strategy": "closure"})
        with Store(path) as store:
            self.assertEqual(store._get("config"), legacy)
            with self.assertRaisesRegex(ValueError, "implementation changed"):
                store.run(1)
            self.assertEqual(store._get("config"), legacy)

    def test_legacy_policy_defaults_reach_a_new_engine_without_rewriting_metadata(self):
        path = self.root / "legacy-policy.db"
        legacy = legacy_configuration(max_k=1, girths=[1], quantum=1, oracle=False, seeds=False)
        with Store(path, configuration(max_k=1, girths=[1], quantum=1, oracle=False, seeds=False)) as store:
            with store.db:
                store._set("config", legacy)
        with Store(path) as store:
            store.run(1)
            saved = json.loads(store.db.execute("SELECT snapshot FROM dimensions").fetchone()[0])
            self.assertEqual(saved["config"]["oracle_strategy"], "pairwise")
            self.assertEqual(saved["config"]["oracle_schedule"], "leaf")
            self.assertEqual(saved["config"]["lookahead"], "off")
            self.assertEqual(saved["config"]["lookahead_limit"], 64)
            self.assertFalse(saved["config"]["core_fallback"])
            self.assertEqual(saved["config"]["core_product_limit"], 200000)
            self.assertEqual(store._get("config"), legacy)

    def test_unknown_schemas_extra_fields_and_missing_fields_are_rejected(self):
        valid = configuration(max_k=1, girths=[1])
        missing = dict(valid)
        del missing["core_fallback"]
        legacy = legacy_configuration(max_k=1, girths=[1])
        corruptions = [
            {**valid, "schema": "portsearch-session-v999"},
            {key: value for key, value in valid.items() if key != "schema"},
            {**valid, "schema": None}, {**valid, "schema": []},
            {**valid, "unexpected": False}, missing,
            {**legacy, "core_fallback": False},
            {**legacy, "oracle": 1},
            None, [],
        ]
        for index, corrupted in enumerate(corruptions):
            with self.subTest(index=index):
                path = self.root / f"corrupted-{index}.db"
                with Store(path, valid) as store:
                    with store.db:
                        store._set("config", corrupted)
                with self.assertRaises(ValueError):
                    Store(path, readonly=True)
                with self.assertRaises(ValueError):
                    Store(self.root / f"new-corrupted-{index}.db", corrupted if corrupted is not None else {})

    def test_zero_budget_and_exact_interval_exclusion(self):
        with Store(self.root / "empty.db", configuration(max_k=3, girths=[7], oracle=False)) as store:
            result = store.run(0)
            self.assertEqual(result["work_this_run"], 0)
            self.assertEqual(result["dimensions"], [])
            result = store.run(50)
            self.assertTrue(result["window_excluded_in_scope"])
            self.assertEqual(store.audit()["status"], "CHECKED_EXCLUDED_IN_SCOPE")
            self.assertFalse(result["torsion_free_counterexample_certified"])

    def test_all_odd_sizes_and_fair_dovetailing(self):
        config = configuration(max_k=7, girths=[1], quantum=1, oracle=False, seeds=False)
        with Store(self.root / "sizes.db", config) as store:
            result = store.run(30)
            self.assertEqual([row["k"] for row in result["dimensions"]], [1, 3, 5, 7])
            self.assertFalse(result["window_excluded_in_scope"])
            self.assertEqual(store.audit()["status"], "CHECKED_PARTIAL")
            self.assertTrue(all(row["counters"].get("work", 0) > 0 for row in result["dimensions"]))
        with Store(
            self.root / "unbounded.db",
            configuration(max_k=None, girths=[1], quantum=1, oracle=False, seeds=False),
        ) as store:
            result = store.run(15)
            self.assertGreaterEqual(result["admitted_max_k"], 5)
            self.assertFalse(result["window_complete"])
            self.assertEqual(store.audit()["status"], "CHECKED_PARTIAL")

    def test_resume_matches_uninterrupted_at_quantum_boundaries(self):
        config = configuration(max_k=5, girths=[1], quantum=8, oracle=False, seeds=False)
        with Store(self.root / "whole.db", config) as store:
            whole = store.run(80)
            whole_audit = store.audit()
            whole_rows = [
                tuple(row) for row in store.db.execute(
                    "SELECT k,girth,snapshot,frontier,counters FROM dimensions ORDER BY k,girth"
                )
            ]
        with Store(self.root / "split.db", config) as store:
            store.run(40)
        with Store(self.root / "split.db") as store:
            split = store.run(40)
            self.assertEqual(store.audit(), whole_audit)
            split_rows = [
                tuple(row) for row in store.db.execute(
                    "SELECT k,girth,snapshot,frontier,counters FROM dimensions ORDER BY k,girth"
                )
            ]
        self.assertEqual(whole_rows, split_rows)
        self.assertEqual(whole["work_total"], split["work_total"])

    def test_no_missing_dimension_can_be_claimed_exhausted(self):
        path = self.root / "gap.db"
        with Store(path, configuration(max_k=5, girths=[1], quantum=1, oracle=False)) as store:
            store.run(12)
        with sqlite3.connect(path) as database:
            database.execute("DELETE FROM dimensions WHERE k=3")
        with self.assertRaisesRegex(ValueError, "gap"):
            Store(path, readonly=True)

    def test_corrupted_frontier_is_not_accepted_on_resume(self):
        path = self.root / "frontier.db"
        with Store(path, configuration(max_k=1, girths=[1], quantum=4, oracle=False)) as store:
            store.run(4)
        with sqlite3.connect(path) as database:
            database.execute("UPDATE dimensions SET frontier='[]'")
        with Store(path) as store:
            with self.assertRaises(ValueError):
                store.run(4)

    def test_library_import_is_verified_and_deduplicated(self):
        path = self.root / "library.db"
        with Store(path, configuration(seeds=False, oracle=False)) as store:
            rules = seed_rules()
            result = store.import_rules(rules)
            self.assertEqual(result["admitted_rules"], len(rules))
            self.assertEqual(store.import_rules(rules)["admitted_rules"], 0)
            exported = store.export_rules()
            self.assertEqual(exported["schema"], "portsearch-rule-library-v1")
            bad = copy.deepcopy(rules[0])
            bad["conclusion"]["exponent"] += 1
            before = store.status()["rules_total"]
            with self.assertRaises(ValueError):
                store.import_rules([bad])
            self.assertEqual(store.status()["rules_total"], before)
            self.assertEqual(store.audit()["status"], "CHECKED_PARTIAL")

    def test_changed_options_and_source_binding_reject_resume(self):
        path = self.root / "binding.db"
        config = configuration(max_k=3)
        with Store(path, config):
            pass
        with self.assertRaises(ValueError):
            Store(path, configuration(max_k=5))
        with sqlite3.connect(path) as database:
            database.execute(
                "UPDATE meta SET value=? WHERE key='implementation'",
                (canonical_json("not-the-current-code"),),
            )
        with Store(path) as store:
            with self.assertRaisesRegex(ValueError, "implementation changed"):
                store.run(1)

    def test_status_does_not_create_database(self):
        absent = self.root / "absent.db"
        with self.assertRaises(ValueError):
            Store(absent, readonly=True)
        self.assertFalse(absent.exists())

    def test_candidate_checks_include_rules_learned_later_in_one_quantum(self):
        config = configuration(max_k=1, girths=[1], quantum=10000, oracle=True)
        with Store(self.root / "batch-learning.db", config) as store:
            result = store.run(10000)
            self.assertTrue(result["window_complete"])
            self.assertGreater(result["rules_total"], len(seed_rules()))
            rules = store.rules(active=True)
            candidates = store.export_candidates()["candidates"]
            for candidate in candidates:
                data = candidate["graph"]
                graph = Graph(data["k"], types=data["types"])
                for label, u, v in data["edges"]:
                    graph.add_edge(label, u, v)
                self.assertIsNone(check_full(graph, rules=rules))
            self.assertEqual(
                store.audit()["status"],
                "CHECKED_EXHAUSTED_WITH_UNRESOLVED" if candidates else "CHECKED_EXCLUDED_IN_SCOPE",
            )

    def test_failed_quantum_discards_advanced_cached_engine(self):
        config = configuration(max_k=1, girths=[1], quantum=8, oracle=False, seeds=False)
        with Store(self.root / "failure.db", config) as store:
            store.run(8)
            before = tuple(store.db.execute(
                "SELECT snapshot,frontier,counters,revision FROM dimensions"
            ).fetchone())
            with patch.object(store, "_events", side_effect=sqlite3.OperationalError("simulated disk full")):
                with self.assertRaises(sqlite3.OperationalError):
                    store.run(8)
            self.assertEqual(
                tuple(store.db.execute(
                    "SELECT snapshot,frontier,counters,revision FROM dimensions"
                ).fetchone()), before,
            )
            result = store.run(8)
            self.assertEqual(result["work_this_run"], 8)
            after = tuple(store.db.execute(
                "SELECT snapshot,frontier,counters,revision FROM dimensions"
            ).fetchone())
            store.audit()
        with Store(self.root / "without-failure.db", config) as reference:
            reference.run(16)
            self.assertEqual(
                tuple(reference.db.execute(
                    "SELECT snapshot,frontier,counters,revision FROM dimensions"
                ).fetchone()), after,
            )

    def test_status_cannot_claim_exclusion_after_proof_rows_are_lost(self):
        path = self.root / "missing-proof.db"
        config = configuration(max_k=1, girths=[4], quantum=128, oracle=False, seeds=False)
        with Store(path, config):
            pass
        # Preserve the old, weaker search scope. A newer size theorem must not
        # conceal a missing tree proof from this historical ledger.
        with sqlite3.connect(path) as database:
            database.execute(
                "UPDATE meta SET value=? WHERE key='ranges'",
                (canonical_json([legacy_range(4, 6, -1)]),),
            )
        with Store(path) as store:
            self.assertTrue(store.run(5000)["window_excluded_in_scope"])
            with store.db:
                store.db.execute("DELETE FROM terminals WHERE rowid=(SELECT min(rowid) FROM terminals)")
        with Store(path, readonly=True) as store:
            with self.assertRaises(ValueError):
                store.status()
            with self.assertRaises(ValueError):
                store.audit()

    def test_stored_legacy_ranges_control_admission_and_gap_detection(self):
        path = self.root / "legacy-admission.db"
        with Store(path, configuration(max_k=9, girths=[10], quantum=1, oracle=False)):
            pass
        with sqlite3.connect(path) as database:
            database.execute(
                "UPDATE meta SET value=? WHERE key='ranges'",
                (canonical_json([legacy_range(10, 62, 7)]),),
            )
        with Store(path) as store:
            result = store.run(1)
            self.assertEqual([row["k"] for row in result["dimensions"]], [9])
            self.assertEqual(store.audit()["status"], "CHECKED_PARTIAL")
        with sqlite3.connect(path) as database:
            database.execute("DELETE FROM dimensions WHERE k=9 AND girth=10")
        with self.assertRaisesRegex(ValueError, "gap"):
            Store(path, readonly=True)

    def test_shorter_checked_prefix_remains_a_valid_search_policy(self):
        path = self.root / "short-prefix.db"
        with Store(path, configuration(max_k=3, girths=[7], quantum=1, oracle=False)):
            pass
        with sqlite3.connect(path) as database:
            database.execute(
                "UPDATE meta SET value=? WHERE key='ranges'",
                (canonical_json([legacy_range(7, 22, -1)]),),
            )
        with Store(path) as store:
            result = store.run(1)
            self.assertEqual(result["admitted_max_k"], 1)
            self.assertFalse(result["window_complete"])
            store.audit()

    def test_corrupted_range_cannot_remain_a_checked_status(self):
        with Store(self.root / "bad-range.db", configuration(max_k=1, girths=[6])) as store:
            self.assertTrue(store.status()["window_excluded_in_scope"])
            bad = store._get("ranges")
            bad[0]["minimum_vertices"] += 1
            with store.db:
                store._set("ranges", bad)
            with self.assertRaises(ValueError):
                store.status()
            with self.assertRaises(ValueError):
                store.audit()


if __name__ == "__main__":
    unittest.main()
