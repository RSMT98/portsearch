import copy
import unittest
from collections import deque
from functools import lru_cache

from portsearch import rules, verify, words


INV = (4, 3, 5, 1, 0, 2, 7, 6)
POS = (0, 1, 2, 6)
TYPES = (
    (2, 4, 6), (0, 1, 4, 5), (3, 4, 7), (0, 1, 2, 3),
    (2, 5, 7), (0, 1, 6, 7), (3, 5, 6),
)


def _physical(label, source, target):
    return (label, source, target) if label in POS else (INV[label], target, source)


def _cycles(*relators):
    types, edges, paths = [], [], []
    for relator in relators:
        start = len(types)
        size = len(relator)
        for index, label in enumerate(relator):
            ports = {INV[relator[index - 1]], label}
            typ = next(typ for typ, allowed in enumerate(TYPES) if ports <= set(allowed))
            types.append(typ)
            edges.append(list(_physical(label, start + index, start + (index + 1) % size)))
        paths.append(list(range(start, start + size)) + [start])
    quota = max(types.count(typ) for typ in range(7))
    if quota % 2 == 0:
        quota += 1
    return {"k": quota, "types": types, "edges": edges}, paths


def _short_rule(node, exponent=1):
    return {
        "schema": "portsearch-rule-v1",
        "premises": [[0, 1, 2], [0, 1, 2, 2]],
        "derivation": [
            {"op": "premise", "index": 0},
            {"op": "premise", "index": 1},
            node,
        ],
        "conclusion": {"root": [2], "exponent": exponent},
    }


def _cycle_certificate(graph):
    for label, source, target in graph.edges:
        excluded = (label, source, target)
        if source == target:
            return {"kind": "girth", "labels": [label], "vertices": [source, source]}
        queue = deque([target])
        parent = {target: None}
        while queue and source not in parent:
            vertex = queue.popleft()
            for signed, neighbor in enumerate(graph.adj[vertex]):
                if neighbor < 0 or _physical(signed, vertex, neighbor) == excluded or neighbor in parent:
                    continue
                parent[neighbor] = (vertex, signed)
                queue.append(neighbor)
        if source in parent:
            labels, vertices = [], [source]
            cursor = source
            while cursor != target:
                previous, signed = parent[cursor]
                labels.append(signed)
                cursor = previous
                vertices.append(cursor)
            labels.reverse()
            vertices.reverse()
            return {
                "kind": "girth",
                "labels": [label] + labels,
                "vertices": [source] + vertices,
            }
    raise ValueError("A complete k=1 graph must have an undirected cycle")


@lru_cache(maxsize=1)
def _complete_cover():
    from portsearch.model import Graph

    graph = Graph(1)
    terminals = []
    first_complete = []

    def descend(address):
        if graph.complete:
            if not first_complete:
                first_complete.extend((len(terminals), graph.dump()))
            terminals.append({"address": address, "certificate": _cycle_certificate(graph)})
            return
        choices = graph.choices()
        if not choices:
            terminals.append({"address": address, "certificate": {"kind": "deadend"}})
            return
        for index, choice in enumerate(choices):
            graph.push(choice)
            descend(address + [index])
            graph.pop()

    descend([])
    return terminals, first_complete


class WordTests(unittest.TestCase):
    def test_inverse_reduction_and_alphabet(self):
        self.assertEqual(words.inverse((0, 1, 2, 6)), (7, 5, 3, 4))
        self.assertEqual(words.reduce_word((0, 2, 5, 4, 6)), (6,))
        self.assertEqual(words.cyclic_reduce((0, 2, 2, 4)), (2, 2))
        for bad in ([True], [-1], [8], "012"):
            with self.assertRaises(ValueError):
                words.reduce_word(bad)

    def test_cyclic_normalization_and_primitive_powers(self):
        for root in ((2,), (6,), (0, 3), (0, 5, 3)):
            for exponent in (1, 2, 5, 17):
                power = root * exponent
                conjugate = (6,) + power + (7,)
                self.assertEqual(words.primitive_power(conjugate), (root, exponent))
                for offset in range(len(power)):
                    rotated = power[offset:] + power[:offset]
                    self.assertEqual(words.canonical_word(rotated), power)
                    self.assertEqual(words.canonical_word(words.inverse(rotated)), power)
        with self.assertRaises(ValueError):
            words.primitive_power((0, 4))

    def test_canonical_json_fingerprint(self):
        self.assertEqual(words.fingerprint({"b": 2, "a": 1}), words.fingerprint({"a": 1, "b": 2}))
        with self.assertRaises(ValueError):
            words.canonical_json(float("nan"))


class RuleTests(unittest.TestCase):
    def test_four_reconstructed_seeds(self):
        seeds = rules.seed_rules()
        self.assertEqual(
            [rule["conclusion"] for rule in seeds],
            [
                {"root": [2], "exponent": 5}, {"root": [2], "exponent": 5},
                {"root": [0, 3], "exponent": 5}, {"root": [2], "exponent": 7},
            ],
        )
        for rule in seeds:
            self.assertEqual(verify.verify_rule(rule), words.fingerprint(rule))
            self.assertEqual(rule["premises"], sorted(rule["premises"]))
        seeds[0]["conclusion"]["exponent"] = 1
        self.assertEqual(rules.seed_rules()[0]["conclusion"]["exponent"], 5)

    def test_overlap_full_source_empty_suffix_and_zero_overlap(self):
        for left, right in ((0, 1), (1, 0)):
            rule = _short_rule({
                "op": "overlap", "left": left, "right": right,
                "left_rotation": 0, "right_rotation": 0, "length": 3,
            })
            verify.verify_rule(rule)
        rule["derivation"][-1]["length"] = 0
        verify.verify_rule(rule)
        for change in ({"length": 4}, {"right_rotation": 1}, {"left": 2}):
            bad = copy.deepcopy(rule)
            bad["derivation"][-1].update(change)
            if change == {"right_rotation": 1}:
                bad["derivation"][-1]["length"] = 3
            with self.assertRaises(ValueError):
                verify.verify_rule(bad)
        equal = copy.deepcopy(rule)
        equal["derivation"][-1].update(left=0, right=0, length=3)
        with self.assertRaises(ValueError):
            verify.verify_rule(equal)

    def test_one_occurrence_elimination_both_orientations(self):
        rule = _short_rule({"op": "eliminate", "relation": 0, "target": 1, "letter": 0})
        verify.verify_rule(rule)
        rule["derivation"].insert(2, {"op": "inverse", "source": 0})
        rule["derivation"][-1]["relation"] = 2
        verify.verify_rule(rule)
        for letter in (4, True, 6):
            bad = copy.deepcopy(rule)
            bad["derivation"][-1]["letter"] = letter
            with self.assertRaises(ValueError):
                verify.verify_rule(bad)
        duplicate = {
            "schema": "portsearch-rule-v1", "premises": [[0, 0, 2]],
            "derivation": [{"op": "premise", "index": 0},
                           {"op": "eliminate", "relation": 0, "target": 0, "letter": 0}],
            "conclusion": {"root": [2], "exponent": 1},
        }
        with self.assertRaises(ValueError):
            verify.verify_rule(duplicate)

    def test_conjugation_and_arbitrary_positive_exponents(self):
        for exponent in (1, 9, 23):
            rule = {
                "schema": "portsearch-rule-v1", "premises": [[2] * exponent],
                "derivation": [{"op": "premise", "index": 0},
                               {"op": "conjugate", "source": 0, "by": [0, 1]}],
                "conclusion": {"root": [5], "exponent": exponent},
            }
            verify.verify_rule(rule)

    def test_corrupt_proofs_fail_closed(self):
        seed = rules.seed_rules()[0]
        bad_rules = []
        for exponent in (0, True, 7):
            bad = copy.deepcopy(seed)
            bad["conclusion"]["exponent"] = exponent
            bad_rules.append(bad)
        for node in (
            {"op": "inverse", "source": 2},
            {"op": "inverse", "source": -1},
            {"op": "inverse", "source": True},
            {"op": "premise", "index": 2},
            {"op": "receipt", "status": "verified"},
        ):
            bad = copy.deepcopy(seed)
            bad["derivation"][2] = node
            bad_rules.append(bad)
        bad = copy.deepcopy(seed)
        bad["premises"].reverse()
        bad_rules.append(bad)
        bad = copy.deepcopy(seed)
        bad["premises"][0] = [8]
        bad_rules.append(bad)
        bad = copy.deepcopy(seed)
        bad["conclusion"]["root"] = [0]
        bad_rules.append(bad)
        bad = copy.deepcopy(seed)
        bad["verified"] = True
        bad_rules.append(bad)
        for bad in bad_rules:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                verify.verify_rule(bad)

    def test_discovery_uses_actual_fundamental_cycles(self):
        seed = rules.seed_rules()[0]
        dump, unused = _cycles(*(tuple(word) for word in seed["premises"]))
        graph = verify.verify_graph(dump)
        found = rules.discover(graph)
        self.assertIn(words.fingerprint(seed), {verify.verify_rule(rule) for rule in found})
        for rule in found:
            for premise in rule["premises"]:
                closed = False
                for start in range(len(graph.types)):
                    vertex = start
                    for label in premise:
                        vertex = graph.adj[vertex][label]
                        if vertex < 0:
                            break
                    if vertex == start:
                        closed = True
                        break
                self.assertTrue(closed)
        self.assertEqual(rules.discover(graph, max_steps=0), [])
        self.assertEqual(rules.discover(graph, max_relators=0), [])
        for kwargs in ({"max_steps": -1}, {"max_relators": True}):
            with self.assertRaises(ValueError):
                rules.discover(graph, **kwargs)

    def test_discovery_derives_new_overlap_and_elimination_rules(self):
        premises = [(0, 1, 2), (0, 1, 2, 2)]
        dump, unused = _cycles(*premises)
        found = rules.discover(verify.verify_graph(dump))
        useful = [
            rule for rule in found
            if rule["premises"] == [list(word) for word in premises]
            and rule["conclusion"] == {"root": [2], "exponent": 1}
        ]
        self.assertTrue(any(rule["derivation"][-1]["op"] == "eliminate" for rule in useful))
        self.assertTrue(any(rule["derivation"][-1]["op"] == "overlap" for rule in useful))
        for rule in useful:
            verify.verify_rule(rule)


class RejectionTests(unittest.TestCase):
    def test_power_one_and_powers_beyond_fixed_legacy_limits(self):
        graph = {"k": 1, "types": [4], "edges": [[2, 0, 0]]}
        for exponent in (1, 4, 19):
            certificate = {
                "kind": "universal_power", "root": [2], "exponent": exponent,
                "vertices": [0] * (exponent + 1),
            }
            self.assertEqual(verify.verify_rejection(graph, certificate), [(2, 0, 0)])
        certificate["vertices"][-1] = 1
        with self.assertRaises(ValueError):
            verify.verify_rejection(graph, certificate)

    def test_joint_clause_occurs_at_different_basepoints_and_sizes(self):
        rule = rules.seed_rules()[0]
        dump, paths = _cycles(*(tuple(word) for word in rule["premises"]))
        certificate = {
            "kind": "relator_clause", "rule_id": verify.verify_rule(rule),
            "occurrences": [{"premise": index, "vertices": path} for index, path in enumerate(paths)],
        }
        self.assertEqual(len(verify.verify_rejection(dump, certificate, rules=[rule])), sum(map(len, rule["premises"])))
        larger = copy.deepcopy(dump)
        larger["k"] += 2
        self.assertEqual(
            verify.verify_rejection(larger, certificate, rules=[rule]),
            verify.verify_rejection(dump, certificate, rules=[rule]),
        )
        single = copy.deepcopy(certificate)
        single["occurrences"].pop()
        with self.assertRaises(ValueError):
            verify.verify_rejection(dump, single, rules=[rule])
        swapped = copy.deepcopy(certificate)
        swapped["occurrences"].reverse()
        with self.assertRaises(ValueError):
            verify.verify_rejection(dump, swapped, rules=[rule])
        with self.assertRaises(ValueError):
            verify.verify_rejection(dump, certificate)

    def test_girth_loops_parallel_edges_and_not_backtracking(self):
        loop = {"k": 1, "types": [4], "edges": [[2, 0, 0]]}
        certificate = {"kind": "girth", "labels": [2], "vertices": [0, 0]}
        verify.verify_rejection(loop, certificate, girth=2)
        with self.assertRaises(ValueError):
            verify.verify_rejection(loop, certificate, girth=1)
        parallel = {"k": 1, "types": [1, 2], "edges": [[0, 0, 1], [1, 0, 1]]}
        verify.verify_rejection(
            parallel, {"kind": "girth", "labels": [0, 3], "vertices": [0, 1, 0]}, girth=3
        )
        with self.assertRaises(ValueError):
            verify.verify_rejection(
                parallel, {"kind": "girth", "labels": [0, 4], "vertices": [0, 1, 0]}, girth=3
            )

    def test_corrupt_graph_and_certificate_validation(self):
        graph = {"k": 1, "types": [1, 2], "edges": [[0, 0, 1]]}
        for change in (
            {"k": 0}, {"k": 2}, {"k": True}, {"types": [1, 1]},
            {"edges": [[0, 0, 1], [4, 1, 0]]},
            {"edges": [[0, 0, 1], [1, 0, 1], [1, 0, 1]]},
            {"edges": [[8, 0, 1]]}, {"edges": [[True, 0, 1]]},
            {"edges": [[0, -1, 1]]}, {"edges": [[4, 0, 1]]},
        ):
            bad = dict(graph, **change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                verify.verify_graph(bad)
        with self.assertRaises(ValueError):
            verify.verify_graph(graph, complete=True)
        for certificate in (
            {"kind": "universal_power", "root": [0], "exponent": 1, "vertices": [0, 1]},
            {"kind": "universal_power", "root": [2], "exponent": True, "vertices": [0, 0]},
            {"kind": "deadend"}, {"kind": "verified", "status": True},
        ):
            with self.assertRaises(ValueError):
                verify.verify_rejection(graph, certificate)


class CoverageTests(unittest.TestCase):
    def test_root_and_multilevel_frontiers(self):
        self.assertEqual(verify.verify_coverage(1, 1, [], [[]])["status"], "CHECKED_PARTIAL")
        frontier = [[first, second] for first in range(3) for second in range(3)]
        self.assertEqual(verify.verify_coverage(1, 1, [], frontier)["checked_nodes"], 13)

    def test_missing_duplicate_prefix_and_fabricated_terminals(self):
        for frontier in ([], [[0], [1]], [[0], [0], [1], [2]], [[], [0]], [[0], [1], [3]]):
            with self.subTest(frontier=frontier), self.assertRaises(ValueError):
                verify.verify_coverage(1, 1, [], frontier)
        for certificate in (
            {"kind": "deadend"}, {"kind": "unresolved", "graph_sha256": "0" * 64},
            {"kind": "girth", "labels": [2], "vertices": [0, 0]},
        ):
            with self.assertRaises(ValueError):
                verify.verify_coverage(1, 2, [{"address": [], "certificate": certificate}], [])

    def test_exhaustive_partition_exclusion_unknown_and_frontier(self):
        terminals, first_complete = _complete_cover()
        self.assertTrue(first_complete)
        result = verify.verify_coverage(1, 13, terminals, [])
        self.assertEqual(result["status"], "CHECKED_EXCLUDED_IN_SCOPE")
        index, dump = first_complete
        changed = copy.deepcopy(terminals)
        changed[index]["certificate"] = {
            "kind": "unresolved", "graph_sha256": words.fingerprint(dump)
        }
        result = verify.verify_coverage(1, 13, changed, [])
        self.assertEqual(result["status"], "CHECKED_EXHAUSTED_WITH_UNRESOLVED")
        self.assertEqual(result["unresolved"], 1)
        changed[index]["certificate"]["graph_sha256"] = "0" * 64
        with self.assertRaises(ValueError):
            verify.verify_coverage(1, 13, changed, [])
        frontier = [terminals[index]["address"]]
        remaining = terminals[:index] + terminals[index + 1 :]
        self.assertEqual(
            verify.verify_coverage(1, 13, remaining, frontier)["status"], "CHECKED_PARTIAL"
        )
        with self.assertRaises(ValueError):
            verify.verify_coverage(1, 13, remaining, [])


if __name__ == "__main__":
    unittest.main()
