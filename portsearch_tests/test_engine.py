import copy
import json
import unittest
from functools import lru_cache
from unittest.mock import patch

from portsearch.constraints import check_full
from portsearch.engine import SearchEngine
from portsearch.model import Graph
from portsearch.rules import seed_rules
from portsearch.verify import verify_coverage, verify_graph, verify_rejection, verify_rule
from portsearch.words import canonical_word, fingerprint


def _under(address, prefix):
    return tuple(address[: len(prefix)]) == tuple(prefix)


def _merge(terminals, candidates, events):
    for prefix in events["superseded_prefixes"]:
        for records in (terminals, candidates):
            for address in list(records):
                if _under(address, prefix):
                    del records[address]
    for terminal in events["terminals"]:
        prefix = terminal["address"]
        for records in (terminals, candidates):
            for address in list(records):
                if _under(address, prefix):
                    del records[address]
        terminals[tuple(prefix)] = terminal
    for candidate in events["candidates"]:
        candidates[tuple(candidate["address"])] = candidate


def _finish(engine, quantum=97, terminals=None, candidates=None):
    terminals = {} if terminals is None else terminals
    candidates = {} if candidates is None else candidates
    while not engine.exhausted:
        _merge(terminals, candidates, engine.advance(quantum))
    return terminals, candidates


def _direct_rule(root, exponent):
    rule = {
        "schema": "portsearch-rule-v1",
        "premises": [list(canonical_word(tuple(root) * exponent))],
        "derivation": [{"op": "premise", "index": 0}],
        "conclusion": {"root": list(root), "exponent": exponent},
    }
    verify_rule(rule)
    return rule


@lru_cache(maxsize=2)
def _fixed_run(mode):
    engine = SearchEngine(1, rules=seed_rules(), mode=mode)
    terminals, candidates = _finish(engine)
    summary = verify_coverage(
        1, 1, list(terminals.values()), engine.frontier(), rules=engine.rules
    )
    return engine.snapshot(), terminals, candidates, summary


class EngineTests(unittest.TestCase):
    def test_zero_quantum_and_initial_partition(self):
        engine = SearchEngine(3)
        initial = engine.snapshot()
        events = engine.advance(0)
        self.assertEqual(engine.snapshot(), initial)
        self.assertEqual(engine.frontier(), [[]])
        self.assertEqual(events["terminals"], [])
        self.assertEqual(events["candidates"], [])
        self.assertEqual(events["learned_rules"], [])
        self.assertEqual(events["superseded_prefixes"], [])
        self.assertFalse(events["exhausted"])
        self.assertEqual(events["counters"]["work"], 0)
        self.assertEqual(
            verify_coverage(3, 1, [], engine.frontier())["status"], "CHECKED_PARTIAL"
        )

    def test_invalid_configuration_and_work_budget(self):
        for options in (
            {"k": 0},
            {"k": 2},
            {"k": True},
            {"k": 1, "girth": 0},
            {"k": 1, "girth": True},
            {"k": 1, "mode": "other"},
            {"k": 1, "oracle": 1},
        ):
            with self.subTest(options=options), self.assertRaises(ValueError):
                SearchEngine(**options)
        engine = SearchEngine(1)
        before = engine.snapshot()
        for steps in (-1, True, 0.5, None):
            with self.subTest(steps=steps), self.assertRaises(ValueError):
                engine.advance(steps)
        self.assertEqual(engine.snapshot(), before)

    def test_snapshot_rejects_configuration_and_structural_mismatches(self):
        engine = SearchEngine(1, rules=seed_rules())
        engine.advance(8)
        snapshot = engine.snapshot()
        for options in (
            {"k": 3},
            {"k": 1, "girth": 2},
            {"k": 1, "mode": "leaf"},
            {"k": 1, "oracle": True},
        ):
            with self.subTest(options=options), self.assertRaises(ValueError):
                SearchEngine(snapshot=snapshot, **options)
        changed = []
        bad = copy.deepcopy(snapshot)
        bad["schema"] = "portsearch-engine-v0"
        changed.append(bad)
        bad = copy.deepcopy(snapshot)
        bad["config"]["k"] = True
        changed.append(bad)
        bad = copy.deepcopy(snapshot)
        bad["config_sha256"] = "0" * 64
        changed.append(bad)
        bad = copy.deepcopy(snapshot)
        bad["stack"][0]["next_choice"] = 100000
        changed.append(bad)
        bad = copy.deepcopy(snapshot)
        bad["stack"][0]["next_choice"] = True
        changed.append(bad)
        bad = copy.deepcopy(snapshot)
        bad["counters"]["work"] += 1
        changed.append(bad)
        bad = copy.deepcopy(snapshot)
        bad["counters"]["unresolved"] = True
        changed.append(bad)
        bad = copy.deepcopy(snapshot)
        bad["exhausted"] = not bad["exhausted"]
        changed.append(bad)
        for index, bad in enumerate(changed):
            with self.subTest(index=index), self.assertRaises(ValueError):
                SearchEngine(1, snapshot=bad)
        with self.assertRaises(ValueError):
            SearchEngine(1, rules=[_direct_rule((2,), 1)], snapshot=snapshot)

    def test_resume_matches_uninterrupted_coverage_candidates_and_counters(self):
        expected, expected_terminals, expected_candidates, _ = _fixed_run("incremental")
        paused = SearchEngine(1, rules=seed_rules())
        terminals, candidates = {}, {}
        _merge(terminals, candidates, paused.advance(17))
        saved = json.loads(json.dumps(paused.snapshot(), allow_nan=False))
        resumed = SearchEngine(1, snapshot=saved)
        self.assertEqual(resumed.snapshot(), saved)
        self.assertEqual(resumed.graph.dump(), paused.graph.dump())
        self.assertEqual(resumed.frontier(), paused.frontier())
        _finish(resumed, quantum=23, terminals=terminals, candidates=candidates)
        self.assertEqual(resumed.snapshot(), expected)
        self.assertEqual(terminals, expected_terminals)
        self.assertEqual(candidates, expected_candidates)
        self.assertEqual(resumed.frontier(), [])

    def test_bounded_quanta_preserve_an_independent_partition(self):
        engine = SearchEngine(3, girth=5, rules=seed_rules())
        terminals, candidates = {}, {}
        previous_work = 0
        for budget in (0, 1, 2, 7, 17, 31):
            events = engine.advance(budget)
            work = events["counters"]["work"]
            self.assertLessEqual(work - previous_work, budget)
            self.assertGreaterEqual(work, previous_work)
            previous_work = work
            _merge(terminals, candidates, events)
            summary = verify_coverage(
                3, 5, list(terminals.values()), engine.frontier(), rules=engine.rules
            )
            if engine.frontier():
                self.assertEqual(summary["status"], "CHECKED_PARTIAL")

    def test_fixed_incremental_and_leaf_modes_preserve_the_accepted_set(self):
        incremental, inc_terminals, inc_candidates, inc_summary = _fixed_run("incremental")
        leaf, leaf_terminals, leaf_candidates, leaf_summary = _fixed_run("leaf")
        inc_graphs = {fingerprint(item["graph"]) for item in inc_candidates.values()}
        leaf_graphs = {fingerprint(item["graph"]) for item in leaf_candidates.values()}
        self.assertEqual(inc_graphs, leaf_graphs)
        self.assertEqual(inc_summary["status"], leaf_summary["status"])
        self.assertEqual(inc_summary["unresolved"], len(inc_candidates))
        self.assertEqual(leaf_summary["unresolved"], len(leaf_candidates))
        self.assertGreater(leaf["counters"]["complete_graphs"], 0)
        for snapshot, terminals in ((incremental, inc_terminals), (leaf, leaf_terminals)):
            self.assertTrue(snapshot["exhausted"])
            self.assertTrue(terminals)
            self.assertEqual(
                snapshot["counters"]["work"],
                snapshot["counters"]["edge_trials"] + snapshot["counters"]["backtracks"],
            )

    def test_exhausted_resume_and_repeated_advance_do_no_work(self):
        snapshot, _, _, _ = _fixed_run("incremental")
        engine = SearchEngine(1, snapshot=snapshot)
        for steps in (0, 1, 100):
            events = engine.advance(steps)
            self.assertTrue(events["exhausted"])
            self.assertEqual(events["terminals"], [])
            self.assertEqual(events["candidates"], [])
            self.assertEqual(events["superseded_prefixes"], [])
            self.assertEqual(engine.snapshot(), snapshot)

    def test_invalid_rule_batch_is_not_partially_admitted(self):
        engine = SearchEngine(1, mode="leaf")
        engine.advance(4)
        before = engine.snapshot()
        valid = seed_rules()[0]
        invalid = copy.deepcopy(valid)
        invalid["derivation"][-1]["right"] = 9999
        with self.assertRaises(ValueError):
            engine.add_rules([valid, invalid])
        self.assertEqual(engine.snapshot(), before)
        admitted = engine.add_rules([valid, valid])
        self.assertEqual(len(admitted["learned_rules"]), 1)
        after = engine.snapshot()
        duplicate = engine.add_rules([copy.deepcopy(valid)])
        self.assertEqual(duplicate["learned_rules"], [])
        self.assertEqual(engine.snapshot(), after)

    def test_dynamic_rule_backjump_rollback_resume_and_cross_dimension_transfer(self):
        engine = SearchEngine(1, mode="leaf")
        terminals, candidates = {}, {}
        certificate = None
        for _ in range(100):
            _merge(terminals, candidates, engine.advance(1))
            certificate = check_full(engine.graph)
            if certificate is not None:
                break
        self.assertIsNotNone(certificate)
        self.assertEqual(certificate["kind"], "universal_power")
        rule = _direct_rule(certificate["root"], certificate["exponent"])
        core = verify_rejection(engine.graph.dump(), certificate)
        dependency_depth = max(engine.graph.edge_depth[tuple(edge)] for edge in core)
        old_depth = len(engine.graph.edges)
        events = engine.add_rules([rule])
        self.assertEqual(len(events["terminals"]), 1)
        replacement = events["terminals"][0]
        self.assertEqual(len(replacement["address"]), dependency_depth)
        self.assertLessEqual(dependency_depth, old_depth)
        self.assertEqual(events["superseded_prefixes"], [replacement["address"]])
        self.assertEqual(len(engine.graph.edges), dependency_depth - 1)
        self.assertEqual(replacement["certificate"]["kind"], "relator_clause")
        _merge(terminals, candidates, events)
        verify_coverage(
            1, 1, list(terminals.values()), engine.frontier(), rules=engine.rules
        )
        resumed = SearchEngine(1, mode="leaf", snapshot=engine.snapshot())
        self.assertEqual(engine.advance(37), resumed.advance(37))
        self.assertEqual(engine.snapshot(), resumed.snapshot())
        transferred = SearchEngine(3, rules=engine.rules)
        transferred_events = transferred.advance(29)
        verify_coverage(
            3,
            1,
            transferred_events["terminals"],
            transferred.frontier(),
            rules=transferred.rules,
        )
        self.assertEqual(
            {verify_rule(item) for item in transferred.rules}, {verify_rule(rule)}
        )

    def test_unknown_oracle_leaf_is_saved_and_independently_covered(self):
        engine = SearchEngine(1, mode="leaf", oracle=True)
        terminals, candidates = {}, {}
        # Isolate the oracle's UNKNOWN path from the fixed-filter producer.
        # The independent checker still validates every resulting leaf/hash.
        with patch("portsearch.engine.check_full", return_value=None), patch(
            "portsearch.engine.discover", return_value=[]
        ):
            for _ in range(100):
                events = engine.advance(1)
                _merge(terminals, candidates, events)
                if candidates:
                    break
        self.assertEqual(len(candidates), 1)
        address, candidate = next(iter(candidates.items()))
        verify_graph(candidate["graph"], complete=True)
        self.assertEqual(
            terminals[address]["certificate"],
            {"kind": "unresolved", "graph_sha256": fingerprint(candidate["graph"])},
        )
        self.assertEqual(events["learned_rules"], [])
        summary = verify_coverage(1, 1, list(terminals.values()), engine.frontier())
        self.assertEqual(summary["unresolved"], 1)
        self.assertEqual(summary["status"], "CHECKED_PARTIAL")

    def test_oracle_learns_only_verified_clauses_and_backjumps(self):
        engine = SearchEngine(1, mode="leaf", oracle=True)
        terminals, candidates = {}, {}
        invalid = _direct_rule((2,), 1)
        invalid["conclusion"]["exponent"] = 2

        def oracle(graph, **_):
            certificate = check_full(graph)
            if certificate is None:
                return [invalid]
            return [
                invalid,
                _direct_rule(certificate["root"], certificate["exponent"]),
            ]

        with patch("portsearch.engine.check_full", return_value=None), patch(
            "portsearch.engine.discover", side_effect=oracle
        ):
            for _ in range(100):
                events = engine.advance(1)
                _merge(terminals, candidates, events)
                if events["learned_rules"]:
                    break
        self.assertEqual(len(events["learned_rules"]), 1)
        self.assertEqual(len(events["terminals"]), 1)
        self.assertEqual(events["terminals"][0]["certificate"]["kind"], "relator_clause")
        self.assertTrue(events["superseded_prefixes"])
        self.assertEqual(candidates, {})
        self.assertEqual(events["counters"]["unresolved"], 0)
        verify_coverage(
            1, 1, list(terminals.values()), engine.frontier(), rules=engine.rules
        )
        resumed = SearchEngine(1, mode="leaf", oracle=True, snapshot=engine.snapshot())
        self.assertEqual(engine.advance(0), resumed.advance(0))

    def test_unverified_filter_certificate_cannot_become_a_terminal(self):
        engine = SearchEngine(1, mode="leaf")
        malformed = {"kind": "universal_power", "root": [2], "exponent": 1, "vertices": [0, 0]}
        with patch("portsearch.engine.check_full", return_value=malformed):
            with self.assertRaises(ValueError):
                engine.advance(100)

    def test_backjump_removes_superseded_candidates_from_the_current_batch(self):
        probe = SearchEngine(1, mode="leaf")
        previous = None
        rule = None
        target_calls = 0
        first_address = None
        with patch("portsearch.engine.check_full", return_value=None):
            for _ in range(10000):
                proposed = probe.advance(1)["candidates"]
                if not proposed:
                    if probe.exhausted:
                        break
                    continue
                current = proposed[0]
                target_calls += 1
                if previous is None:
                    previous = current
                    continue
                common = 0
                for left, right in zip(previous["address"], current["address"]):
                    if left != right:
                        break
                    common += 1
                shared = Graph(1, types=current["graph"]["types"])
                for edge in current["graph"]["edges"][:common]:
                    shared.add_edge(*edge)
                certificate = check_full(shared)
                if certificate is None:
                    previous = current
                    continue
                proposed_rule = _direct_rule(certificate["root"], certificate["exponent"])
                full = Graph(1, types=current["graph"]["types"])
                for edge in current["graph"]["edges"]:
                    full.add_edge(*edge)
                for start in range(len(full.types)):
                    path = full.walk(start, proposed_rule["premises"][0])
                    if path is not None and path[0] == path[-1]:
                        occurrence = {
                            "kind": "relator_clause",
                            "rule_id": verify_rule(proposed_rule),
                            "occurrences": [{"premise": 0, "vertices": path}],
                        }
                        core = verify_rejection(full.dump(), occurrence, rules=[proposed_rule])
                        depth = max(full.edge_depth[tuple(edge)] for edge in core)
                        break
                if depth <= common:
                    rule = proposed_rule
                    first_address = previous["address"]
                    break
                previous = current
        self.assertIsNotNone(rule)
        calls = 0

        def oracle(_, **__):
            nonlocal calls
            calls += 1
            return [] if calls < target_calls else [rule]

        engine = SearchEngine(1, mode="leaf", oracle=True)
        with patch("portsearch.engine.check_full", return_value=None), patch(
            "portsearch.engine.discover", side_effect=oracle
        ):
            events = engine.advance(probe.snapshot()["counters"]["work"])
        self.assertTrue(
            any(_under(first_address, prefix) for prefix in events["superseded_prefixes"])
        )
        self.assertFalse(
            any(item["address"] == first_address for item in events["candidates"])
        )
        self.assertGreaterEqual(events["counters"]["unresolved"], 1)
        verify_coverage(1, 1, events["terminals"], engine.frontier(), rules=engine.rules)


if __name__ == "__main__":
    unittest.main()
