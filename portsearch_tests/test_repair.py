import copy
import itertools
import json
import unittest

from portsearch.constraints import check_full
from portsearch.model import Graph, INV, POS, TYPES
from portsearch.repair import search_repairs
from portsearch.rules import seed_rules
from portsearch.verify import verify_repair_coverage
from portsearch.words import fingerprint
from portsearch_tests.test_hall import FROZEN_TAIL, grow


# The first archived k=1 unresolved candidate, with immutable vertex names.
TYPES_FIXTURE = (0, 1, 2, 3, 5, 6, 4)
EDGES_FIXTURE = (
    (2, 0, 1), (0, 1, 0), (6, 0, 2), (1, 1, 2),
    (0, 3, 1), (0, 4, 2), (1, 3, 5), (2, 3, 6),
    (1, 4, 3), (6, 4, 6), (6, 5, 4), (2, 6, 5),
)


def fixture(holes=()):
    graph = Graph(1, types=TYPES_FIXTURE)
    for index, edge in enumerate(EDGES_FIXTURE):
        if index not in holes:
            graph.add_edge(*edge)
    return graph.dump()


def completion_key(dump):
    return tuple(tuple(edge) for edge in sorted(dump["edges"]))


def enumerate_completions(initial, girth, rules):
    """Independent residual permutations plus the existing full-scan baseline."""
    base = Graph(initial["k"], types=initial["types"])
    for edge in initial["edges"]:
        base.add_edge(*edge)
    assignments = []
    for label in POS:
        sources = [
            vertex for vertex, typ in enumerate(base.types)
            if label in TYPES[typ] and base.adj[vertex][label] == -1
        ]
        targets = [
            vertex for vertex, typ in enumerate(base.types)
            if INV[label] in TYPES[typ] and base.adj[vertex][INV[label]] == -1
        ]
        assignments.append([
            [(label, source, target) for source, target in zip(sources, permutation)]
            for permutation in itertools.permutations(targets)
        ])
    accepted = set()
    for combination in itertools.product(*assignments):
        graph = Graph(initial["k"], types=initial["types"])
        for edge in initial["edges"]:
            graph.add_edge(*edge)
        for edges in combination:
            for edge in edges:
                graph.add_edge(*edge)
        if check_full(graph, girth=girth, rules=rules) is None:
            accepted.add(completion_key(graph.dump()))
    return accepted


class RepairTests(unittest.TestCase):
    def test_policies_match_independent_residual_permutations(self):
        rules = seed_rules()
        for holes in ((3, 6, 9, 10), (11,), (1, 4, 8)):
            initial = fixture(holes)
            before = copy.deepcopy(initial)
            for girth in (1, 2, 3):
                expected = enumerate_completions(initial, girth, rules)
                for policy in ("off", "empty", "hall"):
                    with self.subTest(holes=holes, girth=girth, policy=policy):
                        result = search_repairs(
                            initial, girth=girth, rules=rules,
                            lookahead=policy, max_work=500,
                        )
                        actual = {
                            completion_key(candidate["graph"])
                            for candidate in result["candidates"]
                        }
                        self.assertEqual(actual, expected)
                        self.assertTrue(result["exhausted"])
                        self.assertEqual(result["frontier"], [])
                        self.assertEqual(result["audit"]["unresolved"], len(expected))
                        self.assertEqual(
                            result["audit"]["status"],
                            "CHECKED_EXHAUSTED_WITH_UNRESOLVED"
                            if expected else "CHECKED_EXCLUDED_IN_SCOPE",
                        )
                        self.assertEqual(
                            result["audit"]["scope"], "fixed_partial_completions"
                        )
                        self.assertEqual(
                            result["counters"]["work"],
                            result["counters"]["edge_trials"]
                            + result["counters"]["backtracks"],
                        )
                        for candidate in result["candidates"]:
                            self.assertEqual(candidate["graph"]["types"], initial["types"])
                            self.assertEqual(
                                candidate["graph"]["edges"][:len(initial["edges"])],
                                initial["edges"],
                            )
                self.assertEqual(initial, before)

    def test_zero_and_finite_caps_keep_checked_unexplored_frontiers(self):
        initial = fixture((3, 6, 9, 10))
        for policy in ("off", "empty", "hall"):
            result = search_repairs(initial, lookahead=policy, max_work=0)
            self.assertEqual(result["frontier"], [[]])
            self.assertEqual(result["terminals"], [])
            self.assertEqual(result["counters"]["work"], 0)
            self.assertFalse(result["exhausted"])
            self.assertEqual(result["audit"]["status"], "CHECKED_PARTIAL")
            result = search_repairs(initial, lookahead=policy, max_work=1)
            self.assertEqual(result["counters"]["work"], 1)
            self.assertTrue(result["frontier"])
            self.assertFalse(result["exhausted"])
            self.assertEqual(result["audit"]["status"], "CHECKED_PARTIAL")
            durable = json.loads(json.dumps(result))
            self.assertEqual(
                verify_repair_coverage(
                    durable["initial"], durable["girth"],
                    durable["terminals"], durable["frontier"], durable["rules"],
                ),
                durable["audit"],
            )

    def test_initial_hall_proof_cuts_fixed_edges_without_a_decision(self):
        initial = grow(5, FROZEN_TAIL).dump()
        before = copy.deepcopy(initial)
        baseline = search_repairs(initial, girth=4, max_work=0)
        self.assertEqual(baseline["frontier"], [[]])
        for policy in ("empty", "hall"):
            result = search_repairs(
                initial, girth=4, lookahead=policy, max_work=0
            )
            self.assertEqual(result["terminals"], [{
                "address": [],
                "certificate": {
                    "kind": "hall", "label": 6,
                    "sources": [34], "neighbors": [],
                },
            }])
            self.assertEqual(result["counters"]["work"], 0)
            self.assertEqual(result["counters"]["prunes"], 1)
            self.assertEqual(result["candidates"], [])
            self.assertEqual(result["frontier"], [])
            self.assertEqual(result["audit"]["status"], "CHECKED_EXCLUDED_IN_SCOPE")
        self.assertEqual(initial, before)

    def test_complete_base_is_unresolved_not_a_group_witness(self):
        initial = fixture()
        result = search_repairs(
            initial, rules=(rule for rule in seed_rules()), max_work=0
        )
        self.assertEqual(result["candidates"], [{"address": [], "graph": initial}])
        self.assertEqual(result["terminals"], [{
            "address": [],
            "certificate": {
                "kind": "unresolved", "graph_sha256": fingerprint(initial)
            },
        }])
        self.assertEqual(result["audit"]["status"], "CHECKED_EXHAUSTED_WITH_UNRESOLVED")
        self.assertEqual(result["audit"]["initial_graph_sha256"], fingerprint(initial))
        self.assertEqual(result["counters"]["work"], 0)

    def test_initial_girth_violation_is_checked_even_at_zero_budget(self):
        result = search_repairs(fixture(), girth=3, max_work=0)
        self.assertEqual(result["candidates"], [])
        self.assertEqual(result["terminals"][0]["address"], [])
        self.assertEqual(result["terminals"][0]["certificate"]["kind"], "girth")
        self.assertEqual(result["audit"]["status"], "CHECKED_EXCLUDED_IN_SCOPE")

    def test_fixed_scope_preserves_noncanonical_vertex_names(self):
        original = fixture((3, 6, 9, 10))
        permutation = (3, 0, 6, 2, 5, 1, 4)
        types = [None] * 7
        for source, target in enumerate(permutation):
            types[target] = original["types"][source]
        renamed = Graph(1, types=types)
        for label, source, target in original["edges"]:
            renamed.add_edge(label, permutation[source], permutation[target])
        initial = renamed.dump()
        result = search_repairs(initial, max_work=500)
        self.assertEqual(
            {completion_key(candidate["graph"]) for candidate in result["candidates"]},
            enumerate_completions(initial, 1, ()),
        )
        self.assertEqual(result["initial"], initial)
        self.assertEqual(result["audit"]["initial_graph_sha256"], fingerprint(initial))

    def test_missing_duplicate_overlapping_and_forged_coverage_is_rejected(self):
        initial = fixture((3, 6, 9, 10))
        result = search_repairs(initial, max_work=500)
        terminals = result["terminals"]
        for changed, frontier in (
            (terminals[:-1], []),
            (terminals + [copy.deepcopy(terminals[0])], []),
            (terminals, [[]]),
            ([], []),
        ):
            with self.subTest(frontier=frontier, count=len(changed)):
                with self.assertRaises(ValueError):
                    verify_repair_coverage(initial, 1, changed, frontier)
        forged = copy.deepcopy(terminals)
        unresolved = next(
            terminal for terminal in forged
            if terminal["certificate"]["kind"] == "unresolved"
        )
        unresolved["certificate"]["graph_sha256"] = "0" * 64
        with self.assertRaises(ValueError):
            verify_repair_coverage(initial, 1, forged, [])

    def test_invalid_disconnected_and_incomplete_bases_are_rejected(self):
        duplicate = fixture()
        duplicate["edges"].append(duplicate["edges"][0])
        bases = (
            Graph(1).dump(),
            Graph(1, types=range(7)).dump(),
            {"k": 1, "types": [0] * 7, "edges": []},
            duplicate,
        )
        for initial in bases:
            with self.subTest(initial=initial):
                with self.assertRaises(ValueError):
                    search_repairs(initial, max_work=0)
                with self.assertRaises(ValueError):
                    verify_repair_coverage(initial, 1, [], [[]])

    def test_invalid_options_and_rules_are_not_silently_ignored(self):
        initial = fixture((3, 6, 9, 10))
        for options in (
            {"girth": 0},
            {"girth": True},
            {"lookahead": "unknown"},
            {"lookahead": []},
            {"max_work": -1},
            {"max_work": True},
            {"lookahead_limit": 0},
            {"lookahead_limit": True},
            {"rules": None},
            {"rules": [{"kind": "unproved"}]},
        ):
            with self.subTest(options=options), self.assertRaises(ValueError):
                search_repairs(initial, **options)


if __name__ == "__main__":
    unittest.main()
