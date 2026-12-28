import copy
import random
import unittest
from collections import Counter

from portsearch.constraints import ConstraintState, check_full
from portsearch.model import Graph, INV, ROOTS, TYPES
from portsearch.verify import verify_rejection, verify_rule
from portsearch.words import canonical_word


SHORT_RELATOR = tuple(map(int, "00124323"))


def conjunction_rule(repetitions=1):
    left = canonical_word(SHORT_RELATOR * repetitions)
    right = canonical_word(SHORT_RELATOR * repetitions + (2,) * 5)
    premises = sorted((left, right))
    rule = {
        "schema": "portsearch-rule-v1",
        "premises": [list(word) for word in premises],
        "derivation": [
            {"op": "premise", "index": premises.index(left)},
            {"op": "premise", "index": premises.index(right)},
            {"op": "inverse", "source": 0},
            {"op": "product", "left": 2, "right": 1},
        ],
        "conclusion": {"root": [2], "exponent": 5},
    }
    verify_rule(rule)
    return rule


def cycle_fixture(words, extra_k=0, permutation=None):
    types = []
    cycles = []
    for word in words:
        offset = len(types)
        for index, letter in enumerate(word):
            incoming = INV[word[index - 1]]
            vertex_type = next(
                kind
                for kind, ports in enumerate(TYPES)
                if incoming != letter and incoming in ports and letter in ports
            )
            types.append(vertex_type)
        cycles.append(
            [
                (letter, offset + index, offset + (index + 1) % len(word))
                for index, letter in enumerate(word)
            ]
        )
    minimum = max(Counter(types).values(), default=1) + extra_k
    k = minimum if minimum % 2 else minimum + 1
    if permutation is not None:
        permuted = [None] * len(types)
        for source, target in enumerate(permutation):
            permuted[target] = types[source]
        types = permuted
        cycles = [
            [(label, permutation[source], permutation[target]) for label, source, target in cycle]
            for cycle in cycles
        ]
    return Graph(k, types=types), cycles


def root_fixture(root, exponent):
    type_pattern = {
        (2,): (4,),
        (6,): (5,),
        (0, 3): (3, 2),
        (0, 5, 3): (5, 1, 3),
    }[tuple(root)]
    types = list(type_pattern) * exponent
    k = exponent if exponent % 2 else exponent + 1
    word = tuple(root) * exponent
    edges = [
        (letter, index, (index + 1) % len(word))
        for index, letter in enumerate(word)
    ]
    return Graph(k, types=types), edges


class ConstraintTests(unittest.TestCase):
    def add(self, graph, state, edge):
        graph.add_edge(*edge)
        return state.push(graph.edges[-1])

    def remove(self, graph, state):
        state.pop()
        graph.pop()

    def agree(self, graph, state, certificate, girth=1, rules=()):
        baseline = check_full(graph, girth=girth, rules=rules)
        self.assertEqual(certificate is None, baseline is None)
        for result in (certificate, baseline):
            if result is not None:
                verify_rejection(graph.dump(), result, girth=girth, rules=rules)

    def test_all_universal_roots_include_identity_and_large_powers(self):
        for root in ROOTS:
            for exponent in (1, 5, 7):
                with self.subTest(root=root, exponent=exponent):
                    graph, edges = root_fixture(root, exponent)
                    state = ConstraintState(graph)
                    for edge in edges[:-1]:
                        self.assertIsNone(self.add(graph, state, edge))
                    certificate = self.add(graph, state, edges[-1])
                    self.assertEqual(certificate["kind"], "universal_power")
                    self.assertEqual(certificate["exponent"], exponent)
                    self.agree(graph, state, certificate)
                    self.remove(graph, state)
                    self.assertIsNone(check_full(graph))
                    certificate = self.add(graph, state, edges[-1])
                    self.agree(graph, state, certificate)
                    while graph.edges:
                        self.remove(graph, state)
                    for edge in reversed(edges[:-1]):
                        self.assertIsNone(self.add(graph, state, edge))
                    self.agree(
                        graph, state, self.add(graph, state, edges[-1])
                    )

    def test_constructor_replays_existing_history_and_reports_violation(self):
        graph, edges = root_fixture((0, 5, 3), 5)
        for edge in edges:
            graph.add_edge(*edge)
        state = ConstraintState(graph)
        self.agree(graph, state, state.initial_violation)
        self.remove(graph, state)
        self.assertIsNone(check_full(graph))
        while graph.edges:
            self.remove(graph, state)
        self.assertIsNone(state.refresh_rules(()))
        for edge in edges:
            certificate = self.add(graph, state, edge)
        self.agree(graph, state, certificate)

    def test_pushes_after_violation_and_exact_rollback(self):
        graph = Graph(3, types=[4] * 3)
        state = ConstraintState(graph)
        first = self.add(graph, state, (2, 0, 0))
        self.agree(graph, state, first)
        second = self.add(graph, state, (2, 1, 2))
        self.agree(graph, state, second)
        self.remove(graph, state)
        self.agree(graph, state, first)
        self.remove(graph, state)
        self.assertIsNone(self.add(graph, state, (2, 0, 1)))
        self.assertIsNone(self.add(graph, state, (2, 1, 2)))
        self.agree(graph, state, self.add(graph, state, (2, 2, 0)))

    def test_conjunction_not_individual_and_distinct_basepoints(self):
        rule = conjunction_rule()
        words = [tuple(word) for word in rule["premises"]]
        graph, cycles = cycle_fixture(words)
        state = ConstraintState(graph, rules=[rule, rule])
        for edge in cycles[0]:
            self.assertIsNone(self.add(graph, state, edge))
        self.assertIsNone(check_full(graph, rules=[rule]))
        for edge in cycles[1][:-1]:
            self.assertIsNone(self.add(graph, state, edge))
        certificate = self.add(graph, state, cycles[1][-1])
        self.assertEqual(certificate["kind"], "relator_clause")
        self.assertEqual(state.counters["clause_hits"], 1)
        occurrences = certificate["occurrences"]
        self.assertNotEqual(
            occurrences[0]["vertices"][0], occurrences[1]["vertices"][0]
        )
        self.agree(graph, state, certificate, rules=[rule])
        self.remove(graph, state)
        self.assertIsNone(check_full(graph, rules=[rule]))
        self.agree(
            graph, state, self.add(graph, state, cycles[1][-1]), rules=[rule]
        )

    def test_dirty_matching_internal_inverse_and_repeated_physical_edge(self):
        for repetitions in (1, 2):
            rule = conjunction_rule(repetitions)
            left = canonical_word(SHORT_RELATOR * repetitions)
            right = canonical_word(SHORT_RELATOR * repetitions + (2,) * 5)
            graph, cycles = cycle_fixture([SHORT_RELATOR, right])
            state = ConstraintState(graph, rules=[rule])
            for edge in cycles[1]:
                self.assertIsNone(self.add(graph, state, edge))
            missing = 4
            self.assertEqual(cycles[0][missing][0], 4)
            for index, edge in enumerate(cycles[0]):
                if index != missing:
                    self.assertIsNone(self.add(graph, state, edge))
            certificate = self.add(graph, state, cycles[0][missing])
            self.assertEqual(certificate["kind"], "relator_clause")
            premise_index = rule["premises"].index(list(left))
            occurrence = certificate["occurrences"][premise_index]["vertices"]
            self.assertEqual(len(occurrence), len(left) + 1)
            if repetitions == 2:
                self.assertLess(len(set(occurrence)), len(left))
            self.agree(graph, state, certificate, rules=[rule])
            self.remove(graph, state)
            self.assertIsNone(check_full(graph, rules=[rule]))

    def test_first_witness_survives_rollback_of_later_occurrences(self):
        rule = conjunction_rule()
        left, right = (tuple(word) for word in rule["premises"])
        graph, cycles = cycle_fixture([left, left, right])
        state = ConstraintState(graph, rules=[rule])
        for cycle in cycles[:2]:
            for edge in cycle:
                self.assertIsNone(self.add(graph, state, edge))
        for edge in reversed(cycles[1]):
            self.remove(graph, state)
        for edge in cycles[2]:
            certificate = self.add(graph, state, edge)
        self.agree(graph, state, certificate, rules=[rule])
        witness = certificate["occurrences"][0]["vertices"]
        self.assertTrue(set(witness).issubset(set(range(len(left)))))

    def test_refresh_rebuilds_rollback_history_and_removes_old_rules(self):
        rule = conjunction_rule()
        graph, cycles = cycle_fixture([tuple(word) for word in rule["premises"]])
        state = ConstraintState(graph)
        for cycle in cycles:
            for edge in cycle:
                self.assertIsNone(self.add(graph, state, edge))
        certificate = state.refresh_rules([rule])
        self.agree(graph, state, certificate, rules=[rule])
        self.remove(graph, state)
        self.assertIsNone(check_full(graph, rules=[rule]))
        self.assertIsNone(state.refresh_rules([rule]))
        self.agree(
            graph, state, self.add(graph, state, cycles[1][-1]), rules=[rule]
        )
        self.assertIsNone(state.refresh_rules(()))
        self.remove(graph, state)
        self.assertIsNone(self.add(graph, state, cycles[1][-1]))
        while graph.edges:
            self.remove(graph, state)
        self.assertIsNone(state.refresh_rules([rule]))
        for edge in cycles[1] + cycles[0]:
            certificate = self.add(graph, state, edge)
        self.agree(graph, state, certificate, rules=[rule])

    def test_admitted_facts_survive_proof_mutation_and_failed_refresh(self):
        for incremental in (True, False):
            with self.subTest(incremental=incremental):
                rule = conjunction_rule()
                checked = copy.deepcopy(rule)
                graph, cycles = cycle_fixture(
                    [tuple(word) for word in checked["premises"]]
                )
                state = ConstraintState(graph, rules=[rule], incremental=incremental)
                rule["premises"][0][0] = True
                for cycle in cycles:
                    for edge in cycle:
                        certificate = self.add(graph, state, edge)
                self.agree(graph, state, certificate, rules=[checked])
                with self.assertRaises(ValueError):
                    state.refresh_rules([checked, rule])
                self.remove(graph, state)
                self.agree(graph, state, None, rules=[checked])
                certificate = self.add(graph, state, cycles[1][-1])
                self.agree(graph, state, certificate, rules=[checked])
                certificate = state.refresh_rules([checked])
                self.agree(graph, state, certificate, rules=[checked])

    def test_equivalent_refreshes_preserve_rollback_removal_and_replacement(self):
        for incremental in (True, False):
            with self.subTest(incremental=incremental):
                rule = conjunction_rule()
                equivalent = {
                    key: copy.deepcopy(rule[key]) for key in reversed(rule)
                }
                equivalent["premises"] = tuple(
                    tuple(word) for word in rule["premises"]
                )
                equivalent["derivation"] = tuple(
                    {key: node[key] for key in reversed(node)}
                    for node in rule["derivation"]
                )
                graph, cycles = cycle_fixture(
                    [tuple(word) for word in rule["premises"]]
                )
                state = ConstraintState(graph, rules=[rule], incremental=incremental)
                for edge in cycles[0] + cycles[1][:-1]:
                    self.assertIsNone(self.add(graph, state, edge))
                for version in (equivalent, rule, equivalent):
                    self.assertIsNone(state.refresh_rules([version]))
                    certificate = self.add(graph, state, cycles[1][-1])
                    self.agree(graph, state, certificate, rules=[version])
                    certificate = state.refresh_rules([version])
                    self.agree(graph, state, certificate, rules=[version])
                    self.remove(graph, state)
                    self.agree(graph, state, None, rules=[version])

                replacement = copy.deepcopy(rule)
                replacement["derivation"].extend((
                    {"op": "inverse", "source": len(rule["derivation"]) - 1},
                    {"op": "inverse", "source": len(rule["derivation"])},
                ))
                self.assertIsNone(state.refresh_rules([replacement]))
                certificate = self.add(graph, state, cycles[1][-1])
                self.agree(graph, state, certificate, rules=[replacement])
                self.assertIsNone(state.refresh_rules(()))
                self.remove(graph, state)
                self.assertIsNone(self.add(graph, state, cycles[1][-1]))
                certificate = state.refresh_rules([equivalent])
                self.agree(graph, state, certificate, rules=[equivalent])

    def test_cached_json_fingerprint_does_not_admit_invalid_python_aliases(self):
        class Integer(int):
            pass

        class Dictionary(dict):
            pass

        rule = conjunction_rule()
        graph, cycles = cycle_fixture([tuple(word) for word in rule["premises"]])
        state = ConstraintState(graph, rules=[rule])
        for cycle in cycles:
            for edge in cycle:
                self.add(graph, state, edge)
        invalid_node = copy.deepcopy(rule)
        invalid_node["derivation"][0] = Dictionary(invalid_node["derivation"][0])
        invalid_integer = copy.deepcopy(rule)
        invalid_integer["conclusion"]["exponent"] = Integer(
            invalid_integer["conclusion"]["exponent"]
        )
        for invalid in (Dictionary(rule), invalid_node, invalid_integer):
            with self.subTest(invalid=invalid):
                with self.assertRaises(ValueError):
                    state.refresh_rules([rule, invalid])
                with self.assertRaises(ValueError):
                    ConstraintState(graph, rules=[invalid])
                with self.assertRaises(ValueError):
                    check_full(graph, rules=[invalid])
                self.remove(graph, state)
                self.agree(graph, state, None, rules=[rule])
                certificate = self.add(graph, state, cycles[1][-1])
                self.agree(graph, state, certificate, rules=[rule])

    def test_rules_transfer_across_sizes_and_vertex_relabeling(self):
        rule = conjunction_rule()
        words = [tuple(word) for word in rule["premises"]]
        vertices = sum(map(len, words))
        for extra_k in (0, 4):
            permutation = list(reversed(range(vertices)))
            graph, cycles = cycle_fixture(
                words, extra_k=extra_k, permutation=permutation
            )
            state = ConstraintState(graph, rules=[rule])
            for edge in cycles[1] + cycles[0]:
                certificate = self.add(graph, state, edge)
            self.agree(graph, state, certificate, rules=[rule])

    def test_baseline_mode_refresh_and_existing_history(self):
        rule = conjunction_rule()
        graph, cycles = cycle_fixture([tuple(word) for word in rule["premises"]])
        for cycle in cycles:
            for edge in cycle:
                graph.add_edge(*edge)
        state = ConstraintState(graph, incremental=False)
        self.assertIsNone(state.initial_violation)
        certificate = state.refresh_rules([rule])
        self.agree(graph, state, certificate, rules=[rule])
        self.remove(graph, state)
        self.assertIsNone(state.refresh_rules([rule]))
        self.agree(
            graph, state, self.add(graph, state, cycles[1][-1]), rules=[rule]
        )
        self.assertGreater(state.counters["word_walk_steps"], 0)
        self.assertGreaterEqual(
            state.counters["steps"], state.counters["word_walk_steps"]
        )
        self.assertIsNone(state.refresh_rules(()))
        while graph.edges:
            self.remove(graph, state)

    def test_girth_loops_parallel_and_no_single_edge_backtracking(self):
        graph = Graph(1, types=[3])
        state = ConstraintState(graph, girth=2)
        certificate = self.add(graph, state, (1, 0, 0))
        self.assertEqual(certificate["kind"], "girth")
        self.assertEqual(len(certificate["labels"]), 1)
        self.agree(graph, state, certificate, girth=2)
        self.remove(graph, state)
        self.assertIsNone(check_full(graph, girth=2))

        graph = Graph(1, types=[3, 6])
        state = ConstraintState(graph, girth=3)
        self.assertIsNone(self.add(graph, state, (2, 0, 1)))
        certificate = self.add(graph, state, (1, 0, 1))
        self.assertEqual(certificate["kind"], "girth")
        self.assertEqual(len(certificate["labels"]), 2)
        self.agree(graph, state, certificate, girth=3)

        graph = Graph(1, types=[0, 4])
        state = ConstraintState(graph, girth=10)
        self.assertIsNone(self.add(graph, state, (2, 0, 1)))
        self.assertIsNone(check_full(graph, girth=10))

    def test_girth_strict_inequality_and_constructor(self):
        graph = Graph(3, types=[3] * 3)
        for source in range(3):
            graph.add_edge(1, source, (source + 1) % 3)
        self.assertIsNone(ConstraintState(graph, girth=3).initial_violation)
        state = ConstraintState(graph, girth=4)
        certificate = state.initial_violation
        self.assertEqual(certificate["kind"], "girth")
        self.assertEqual(len(certificate["labels"]), 3)
        self.agree(graph, state, certificate, girth=4)
        self.remove(graph, state)
        self.assertIsNone(check_full(graph, girth=4))

    def test_indexed_updates_do_not_scan_isolated_vertices(self):
        deltas = []
        for vertices in (11, 101):
            graph = Graph(vertices, types=[4] * vertices)
            state = ConstraintState(graph)
            before = dict(state.counters)
            for source in range(8):
                self.assertIsNone(self.add(graph, state, (2, source, source + 1)))
            delta = {
                key: value - before[key] for key, value in state.counters.items()
            }
            self.assertEqual(delta["full_scans"], 0)
            self.assertLessEqual(delta["dirty_starts"], 16)
            deltas.append(delta)
        self.assertEqual(deltas[0], deltas[1])

    def test_deterministic_addition_rollback_matches_full_baseline(self):
        for girth in (1, 3, 5):
            graph = Graph(3)
            state = ConstraintState(graph, girth=girth)
            baseline_state = ConstraintState(graph, girth=girth, incremental=False)
            rng = random.Random(1903 + girth)
            for _ in range(150):
                choices = graph.choices()
                if graph.edges and (not choices or rng.random() < 0.35):
                    state.pop()
                    baseline_state.pop()
                    graph.pop()
                elif choices:
                    edge = graph.push(rng.choice(choices))
                    certificate = state.push(edge)
                    baseline = baseline_state.push(edge)
                    self.assertEqual(certificate is None, baseline is None)
                    self.agree(graph, state, certificate, girth=girth)
            while graph.edges:
                state.pop()
                baseline_state.pop()
                graph.pop()
            self.assertIsNone(state.refresh_rules(()))

    def test_validation_and_failed_refresh_leave_history_usable(self):
        graph = Graph(1, types=[4])
        for invalid in (0, -1, False, 1.5):
            with self.assertRaises(ValueError):
                ConstraintState(graph, girth=invalid)
            with self.assertRaises(ValueError):
                check_full(graph, girth=invalid)
        with self.assertRaises(ValueError):
            ConstraintState(graph, incremental="yes")
        state = ConstraintState(graph)
        with self.assertRaises(ValueError):
            state.pop()
        with self.assertRaises(ValueError):
            state.push((2, 0, 0))
        invalid_rule = conjunction_rule()
        invalid_rule["conclusion"]["exponent"] = 4
        with self.assertRaises(ValueError):
            state.refresh_rules([invalid_rule])
        certificate = self.add(graph, state, (2, 0, 0))
        self.agree(graph, state, certificate)
        self.remove(graph, state)


if __name__ == "__main__":
    unittest.main()
