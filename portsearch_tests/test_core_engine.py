import copy
import json
import unittest
from pathlib import Path
from unittest.mock import patch

from portsearch.engine import SearchEngine
from portsearch.model import Graph, TYPES
from portsearch.verify import verify_coverage, verify_graph, verify_rejection


def _canonical_fixture_leaf():
    path = (
        Path(__file__).resolve().parent / "fixtures/core/c11_fold77.json"
    )
    transitions = json.loads(path.read_text())["archive_item"]["graph"]["transitions"]
    types = [
        TYPES.index(tuple(label for label, target in enumerate(row) if target != -1))
        for row in transitions
    ]
    k = types.count(0)
    if [types.count(typ) for typ in range(7)] != [k] * 7:
        raise ValueError("This integration fixture must have uniform B inventory")
    old_to_new = {types.index(0): 0}
    new_to_old = [types.index(0)]
    graph = Graph(k)
    address, outside = [], []
    while not graph.complete:
        source, label = graph.next_port()
        target = transitions[new_to_old[source]][label]
        fresh = target not in old_to_new
        choice = -(types[target] + 1) if fresh else old_to_new[target]
        choices = graph.choices()
        index = choices.index(choice)
        # All siblings, including those before this path, remain unexplored.
        # The tail probe is not presented as an exhaustive k=11 search.
        outside.extend(address + [other] for other in range(len(choices)) if other != index)
        address.append(index)
        if fresh:
            old_to_new[target] = len(new_to_old)
            new_to_old.append(target)
        graph.push(choice)
    dumped = graph.dump()
    verify_graph(dumped, complete=True)
    return dumped, address, outside


class CoreEngineTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.graph_dump, cls.address, cls.outside = _canonical_fixture_leaf()

    def _tail_engine(self, **options):
        k = self.graph_dump["k"]
        engine = SearchEngine(k, **options)
        snapshot = engine.snapshot()
        prefix = self.address[:-1]
        snapshot["stack"] = [
            {"next_choice": index + 1} for index in prefix
        ] + [{"next_choice": 0}]
        snapshot["counters"]["work"] = len(prefix)
        snapshot["counters"]["edge_trials"] = len(prefix)
        return SearchEngine(k, snapshot=snapshot, **options)

    def test_core_rejects_an_actual_leaf_that_literal_filters_miss(self):
        baseline = self._tail_engine().advance(1)
        self.assertEqual(len(baseline["candidates"]), 1)
        self.assertEqual(baseline["candidates"][0]["graph"], self.graph_dump)
        self.assertEqual(baseline["terminals"][0]["certificate"]["kind"], "unresolved")
        for mode in ("incremental", "leaf"):
            with self.subTest(mode=mode):
                result = self._tail_engine(mode=mode, core_fallback=True).advance(1)
                self.assertEqual(result["candidates"], [])
                self.assertEqual(result["counters"]["core_calls"], 1)
                self.assertEqual(result["counters"]["core_cuts"], 1)
                self.assertEqual(len(result["terminals"]), 1)
                terminal = result["terminals"][0]
                self.assertEqual(terminal["address"], self.address)
                self.assertEqual(terminal["certificate"]["kind"], "core_power")
                dependencies = verify_rejection(self.graph_dump, terminal["certificate"])
                self.assertEqual(dependencies, sorted(map(tuple, self.graph_dump["edges"])))
                audit = verify_coverage(
                    self.graph_dump["k"], 1, result["terminals"], self.outside
                )
                self.assertEqual(audit["status"], "CHECKED_PARTIAL")
                self.assertEqual(audit["rejections"], 1)
                self.assertEqual(audit["unresolved"], 0)
                self.assertEqual(audit["frontier"], len(self.outside))

    def test_zero_core_budget_preserves_unknown_instead_of_excluding(self):
        result = self._tail_engine(
            core_fallback=True, core_product_limit=0
        ).advance(1)
        self.assertEqual(len(result["candidates"]), 1)
        self.assertEqual(result["candidates"][0]["graph"], self.graph_dump)
        self.assertEqual(result["counters"]["core_calls"], 1)
        self.assertEqual(result["counters"]["core_cuts"], 0)
        audit = verify_coverage(
            self.graph_dump["k"], 1, result["terminals"], self.outside
        )
        self.assertEqual(audit["unresolved"], 1)
        self.assertEqual(audit["rejections"], 0)

    def test_complete_B_certificate_cannot_cut_a_partial_source(self):
        result = self._tail_engine(core_fallback=True).advance(1)
        partial = copy.deepcopy(self.graph_dump)
        partial["edges"].pop()
        with self.assertRaises(ValueError):
            verify_rejection(partial, result["terminals"][0]["certificate"])

    def test_unverified_core_proposal_cannot_become_a_terminal(self):
        valid = self._tail_engine(core_fallback=True).advance(1)
        malformed = copy.deepcopy(valid["terminals"][0]["certificate"])
        malformed["exponent"] = 0
        engine = self._tail_engine(core_fallback=True)
        with patch("portsearch.engine.propose_exclusion", return_value=malformed):
            with self.assertRaises(ValueError):
                engine.advance(1)
        self.assertEqual(engine.snapshot()["counters"]["core_cuts"], 0)

    def test_core_policy_and_counters_are_bound_on_resume(self):
        engine = self._tail_engine(core_fallback=True)
        snapshot = engine.snapshot()
        with self.assertRaises(ValueError):
            SearchEngine(self.graph_dump["k"], snapshot=snapshot)
        with self.assertRaises(ValueError):
            SearchEngine(
                self.graph_dump["k"], snapshot=snapshot,
                core_fallback=True, core_product_limit=0,
            )
        bad = copy.deepcopy(snapshot)
        bad["counters"]["core_cuts"] = 1
        with self.assertRaises(ValueError):
            SearchEngine(self.graph_dump["k"], snapshot=bad, core_fallback=True)
        resumed = SearchEngine(
            self.graph_dump["k"], snapshot=snapshot, core_fallback=True
        )
        self.assertEqual(resumed.advance(1), engine.advance(1))


if __name__ == "__main__":
    unittest.main()
