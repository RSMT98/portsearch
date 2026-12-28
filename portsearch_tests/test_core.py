import copy
from dataclasses import FrozenInstanceError, replace
import heapq
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest
from unittest.mock import patch

from portsearch import core, core_verify


INV = (4, 3, 5, 1, 0, 2, 7, 6)
FIXTURES = (
    Path(__file__).resolve().parent / "fixtures" / "core"
)


def _graph(size, edges):
    table = [[-1] * 8 for _ in range(size)]
    for source, label, target in edges:
        if table[source][label] != -1 or table[target][INV[label]] != -1:
            raise ValueError("The test graph uses an occupied port")
        table[source][label] = target
        table[target][INV[label]] = source
    return table


def _cascade():
    return _graph(5, ((0, 0, 0), (0, 6, 1), (1, 0, 2), (1, 1, 3), (2, 1, 4)))


def _permuted(table, permutation):
    result = [[-1] * 8 for _ in table]
    for source, row in enumerate(table):
        for label, target in enumerate(row):
            if target != -1:
                result[permutation[source]][label] = permutation[target]
    return result


def _partitions(size):
    image = [0] * size

    def extend(vertex, largest):
        if vertex == size:
            yield tuple(image)
            return
        for block in range(largest + 2):
            image[vertex] = block
            yield from extend(vertex + 1, max(largest, block))

    yield from extend(1, 0)


def _exhaustive_quotient(table, first, second):
    """Intersect all deterministic congruences, rather than close seed unions."""
    valid = []
    for partition in _partitions(len(table)):
        if partition[first] != partition[second]:
            continue
        outgoing = {}
        for source, row in enumerate(table):
            for label, target in enumerate(row):
                if target < 0:
                    continue
                signature = (partition[source], label)
                previous = outgoing.setdefault(signature, partition[target])
                if previous != partition[target]:
                    break
            else:
                continue
            break
        else:
            valid.append(partition)
    representatives = []
    for vertex in range(len(table)):
        representatives.append(next(
            earlier for earlier in range(vertex + 1)
            if all(partition[earlier] == partition[vertex] for partition in valid)
        ))
    names = {representative: index for index, representative in enumerate(
        sorted(set(representatives))
    )}
    image = [names[representative] for representative in representatives]
    quotient = [[-1] * 8 for _ in names]
    for source, row in enumerate(table):
        for label, target in enumerate(row):
            if target >= 0:
                quotient[image[source]][label] = image[target]
    return quotient, image


def _shortlex_canonical(table):
    """Name vertices by least shortlex root-to-vertex word, for every root."""
    best, best_image = None, None
    for root in range(len(table)):
        frontier = [(0, (), root)]
        order, names = [], {}
        while frontier:
            depth, word, vertex = heapq.heappop(frontier)
            if vertex in names:
                continue
            names[vertex] = len(order)
            order.append(vertex)
            for label, target in enumerate(table[vertex]):
                if target >= 0 and target not in names:
                    heapq.heappush(frontier, (depth + 1, word + (label,), target))
        candidate = tuple(
            tuple(-1 if target < 0 else names[target] for target in table[vertex])
            for vertex in order
        )
        if best is None or candidate < best:
            best, best_image = candidate, tuple(names[vertex] for vertex in range(len(table)))
    return best, best_image


class CoreInputTests(unittest.TestCase):
    def test_graph_incidence_obligations_are_admitted_independently(self):
        receipt = core.fold_core([[-1] * 8])
        bad_inputs = (
            [], None, {}, "01234567", [None], [[-1] * 7], [[-1] * 9],
            [[-1] * 7 + [False]], [[-1] * 7 + [0.0]], [[-1] * 7 + ["0"]],
            [[-2] + [-1] * 7], [[1] + [-1] * 7],
            [[0] + [-1] * 7], [[-1] * 8, [-1] * 8],
            [[1] + [-1] * 7, [-1] * 8],
        )
        for graph in bad_inputs:
            with self.subTest(graph=graph):
                with self.assertRaises(ValueError):
                    core.fold_core(graph)
                with self.assertRaises(ValueError):
                    core_verify.verify_fold(graph, receipt)

    def test_exact_budget_types_and_nonnegative_bounds(self):
        table = [[-1] * 8]
        for value in (True, -1, 1.0, "1", None):
            with self.subTest(product_budget=value):
                with self.assertRaises(ValueError):
                    core.fold_core(table, max_product_states=value)
        for value in (True, -1, 1.0, "1"):
            with self.subTest(merge_budget=value):
                with self.assertRaises(ValueError):
                    core.fold_core(table, max_merges=value)

    def test_complete_cayley_graph_needs_no_original_b_type(self):
        translations = (1, 1, 2, -1, -1, -2, 1, -1)
        table = [[(vertex + shift) % 3 for shift in translations] for vertex in range(3)]
        checked = core_verify.verify_fold(table, core.fold_core(table))
        self.assertEqual(len(checked.transitions), 3)
        self.assertTrue(all(target >= 0 for row in checked.transitions for target in row))
        self.assertTrue(checked.normal_closure_preserved)
        self.assertFalse(checked.saturation_verified)

    def test_source_and_receipt_are_not_mutated_or_retained_mutably(self):
        table = _cascade()
        original = copy.deepcopy(table)
        receipt = core.fold_core(table)
        saved_receipt = copy.deepcopy(receipt)
        checked = core_verify.verify_fold(table, receipt)
        self.assertEqual(table, original)
        self.assertEqual(receipt, saved_receipt)
        receipt["original_vertex_map"][0] = -1
        table[0][0] = -1
        self.assertGreaterEqual(checked.original_vertex_map[0], 0)
        with self.assertRaises(FrozenInstanceError):
            checked.source_root_image = 999
        with self.assertRaises(TypeError):
            checked.transitions[0][0] = -1

    def test_checked_artifacts_cannot_be_constructed_from_claimed_facts(self):
        checked = core_verify.verify_fold(_cascade(), core.fold_core(_cascade()))
        with self.assertRaises(TypeError):
            core_verify.CheckedCore()
        with self.assertRaises(TypeError):
            core_verify.CheckedCore(
                transitions=checked.transitions,
                original_vertex_map=checked.original_vertex_map,
                source_root_image=checked.source_root_image,
                source_sha256=checked.source_sha256,
                canonical_key=checked.canonical_key,
                canonical_sha256=checked.canonical_sha256,
                verified_steps=checked.verified_steps,
                verified_witness_letters=checked.verified_witness_letters,
                producer_status="stable",
                producer_completed_claim=True,
            )
        with self.assertRaises(TypeError):
            replace(checked, canonical_sha256="0" * 64)
        with self.assertRaises(ValueError):
            core_verify.compare_checked_cores(True, checked)


class CoreReplayTests(unittest.TestCase):
    def setUp(self):
        self.table = _cascade()
        self.receipt = core.fold_core(self.table)

    def test_ordinary_seed_closure_forces_exactly_the_port_congruence(self):
        partial = core.fold_core(self.table, max_merges=1)
        checked = core_verify.verify_fold(self.table, partial)
        self.assertEqual(partial["steps"], [
            {"word": [0], "closed_start": 0, "open_start": 1, "open_end": 2}
        ])
        self.assertEqual(len(checked.transitions), 3)
        image = checked.original_vertex_map
        self.assertEqual(image[1], image[2])
        self.assertEqual(image[3], image[4])
        self.assertNotEqual(image[0], image[1])
        self.assertNotEqual(image[1], image[3])
        for source, row in enumerate(self.table):
            for label, target in enumerate(row):
                if target >= 0:
                    self.assertEqual(checked.transitions[image[source]][label], image[target])

    def test_repeated_second_projection_swaps_the_closed_factor(self):
        table = _graph(3, ((0, 0, 2), (0, 1, 1), (1, 0, 1)))
        receipt = core.fold_core(table, max_merges=1)
        self.assertEqual(receipt["steps"], [
            {"word": [0], "closed_start": 1, "open_start": 0, "open_end": 2}
        ])
        self.assertEqual(core_verify.verify_fold(table, receipt).verified_steps, 1)

    def test_common_word_search_has_no_short_word_radius_cutoff(self):
        edges = [(vertex, 0, (vertex + 1) % 7) for vertex in range(7)]
        edges.extend((vertex, 0, vertex + 1) for vertex in range(7, 14))
        edges.append((0, 1, 7))
        table = _graph(15, edges)
        receipt = core.fold_core(table, max_product_states=2000)
        checked = core_verify.verify_fold(table, receipt)
        self.assertGreaterEqual(max(len(step["word"]) for step in receipt["steps"]), 7)
        self.assertLess(len(checked.transitions), 15)

    def test_replayer_does_not_call_the_producer(self):
        with patch.object(core, "fold_core", side_effect=RuntimeError("producer is unavailable")):
            checked = core_verify.verify_fold(self.table, self.receipt)
        self.assertTrue(checked.normal_closure_preserved)

    def test_step_mutations_are_rejected(self):
        changes = (
            ("word", []), ("word", [True]), ("word", [-1]), ("word", [8]),
            ("word", [6]), ("word", [1]), ("word", (0,)),
            ("closed_start", 1), ("closed_start", True), ("closed_start", 5),
            ("open_start", 2), ("open_end", 1), ("open_end", 3),
        )
        for field, value in changes:
            bad = copy.deepcopy(self.receipt)
            bad["steps"][0][field] = value
            with self.subTest(field=field, value=value):
                with self.assertRaises(ValueError):
                    core_verify.verify_fold(self.table, bad)

    def test_corrupt_partition_core_maps_keys_and_hashes_are_rejected(self):
        mutations = []
        bad = copy.deepcopy(self.receipt)
        bad["original_vertex_map"] = [0] * 5
        mutations.append(bad)
        bad = copy.deepcopy(self.receipt)
        bad["original_vertex_map"][0] = True
        mutations.append(bad)
        bad = copy.deepcopy(self.receipt)
        bad["original_vertex_map"].pop()
        mutations.append(bad)
        bad = copy.deepcopy(self.receipt)
        bad["source_root_image"] = (bad["source_root_image"] + 1) % len(bad["core"]["transitions"])
        mutations.append(bad)
        bad = copy.deepcopy(self.receipt)
        bad["canonical_sha256"] = "0" * 64
        mutations.append(bad)
        bad = copy.deepcopy(self.receipt)
        bad["canonical_key"] = "[]"
        mutations.append(bad)
        bad = copy.deepcopy(self.receipt)
        bad["source_sha256"] = "0" * 64
        mutations.append(bad)
        bad = copy.deepcopy(self.receipt)
        bad["steps"][0]["vertex_map"] = [0] * 5
        mutations.append(bad)
        bad = copy.deepcopy(self.receipt)
        bad["core"]["transitions"] = [[0] * 8]
        bad["original_vertex_map"] = [0] * 5
        bad["source_root_image"] = 0
        bad["canonical_key"] = json.dumps([[0] * 8], separators=(",", ":"))
        bad["canonical_sha256"] = core._sha256(bad["canonical_key"])
        mutations.append(bad)
        for index, bad in enumerate(mutations):
            with self.subTest(mutation=index):
                with self.assertRaises(ValueError):
                    core_verify.verify_fold(self.table, bad)

    def test_altered_generator_labels_cannot_reuse_a_source_receipt(self):
        table = _graph(1, ((0, 0, 0),))
        other = _graph(1, ((0, 1, 0),))
        with self.assertRaises(ValueError):
            core_verify.verify_fold(other, core.fold_core(table))
        self.assertEqual(
            core_verify.same_marked_core(table, core.fold_core(table), other, core.fold_core(other))["result"],
            "NOT_IDENTIFIED",
        )

    def test_strict_nested_fields_and_counter_types(self):
        for container in ((), ("core",), ("producer",), ("steps", 0)):
            bad = copy.deepcopy(self.receipt)
            target = bad
            for key in container:
                target = target[key]
            target["trusted_archive_flag"] = True
            with self.subTest(container=container):
                with self.assertRaises(ValueError):
                    core_verify.verify_fold(self.table, bad)
        for field in ("merges", "witness_letters", "vertices_removed", "product_states", "searches"):
            bad = copy.deepcopy(self.receipt)
            bad["producer"][field] = True
            with self.subTest(counter=field):
                with self.assertRaises(ValueError):
                    core_verify.verify_fold(self.table, bad)
        for field, value in (("completed", 1), ("max_merges", True), ("max_product_states", -1)):
            bad = copy.deepcopy(self.receipt)
            bad["producer"][field] = value
            with self.subTest(counter=field, value=value):
                with self.assertRaises(ValueError):
                    core_verify.verify_fold(self.table, bad)

    def test_json_roundtrip_replays_but_a_checked_report_is_not_admission(self):
        restored = json.loads(json.dumps(self.receipt))
        checked = core_verify.verify_fold(self.table, restored)
        with self.assertRaises(ValueError):
            core_verify.verify_fold(self.table, checked.to_dict())
        with self.assertRaises(ValueError):
            core_verify.compare_checked_cores(checked.to_dict(), checked)

    def test_checks_survive_optimization_mode(self):
        code = """
import json, sys
from portsearch.core_verify import verify_fold
source, proof = json.loads(sys.stdin.read())
try:
    verify_fold(source, proof)
except ValueError:
    sys.exit(0)
sys.exit(9)
"""
        bad = copy.deepcopy(self.receipt)
        bad["steps"][0]["open_end"] = bad["steps"][0]["open_start"]
        result = subprocess.run(
            [sys.executable, "-O", "-c", code],
            input=json.dumps([self.table, bad]), text=True, capture_output=True,
            cwd=Path(__file__).resolve().parents[1], timeout=3,
        )
        self.assertEqual(result.returncode, 0, result.stderr)


class CoreBudgetAndIdentityTests(unittest.TestCase):
    def test_zero_and_partial_product_budgets_remain_valid_inconclusive_receipts(self):
        table = _cascade()
        for budget, expected_steps in ((0, 0), (2, 1)):
            with self.subTest(budget=budget):
                receipt = core.fold_core(table, max_product_states=budget)
                checked = core_verify.verify_fold(table, receipt)
                self.assertEqual(receipt["producer"]["status"], "product_state_budget")
                self.assertEqual(receipt["producer"]["product_states"], budget)
                self.assertEqual(checked.verified_steps, expected_steps)
                self.assertTrue(checked.normal_closure_preserved)
                self.assertFalse(checked.saturation_verified)

    def test_zero_and_partial_merge_budgets_bound_witness_steps(self):
        for limit in (0, 1):
            receipt = core.fold_core(_cascade(), max_merges=limit)
            checked = core_verify.verify_fold(_cascade(), receipt)
            self.assertEqual(receipt["producer"]["status"], "merge_budget")
            self.assertEqual(checked.verified_steps, limit)
            self.assertFalse(checked.saturation_verified)

    def test_completed_producer_claim_is_not_checked_saturation(self):
        table = _graph(2, ((0, 0, 1),))
        receipt = core.fold_core(table)
        checked = core_verify.verify_fold(table, receipt)
        self.assertEqual(checked.producer_status, "stable")
        self.assertTrue(checked.producer_completed_claim)
        self.assertFalse(checked.saturation_verified)
        partial = core.fold_core(_cascade(), max_product_states=0)
        partial["producer"]["status"] = "stable"
        partial["producer"]["completed"] = True
        self.assertFalse(core_verify.verify_fold(_cascade(), partial).saturation_verified)

    def test_partial_identity_is_sufficient_without_saturation(self):
        table = _cascade()
        permutation = [3, 0, 4, 2, 1]
        renamed = _permuted(table, permutation)
        left = core.fold_core(table, max_product_states=0)
        right = core.fold_core(renamed, max_product_states=0)
        result = core_verify.same_marked_core(table, left, renamed, right)
        self.assertEqual(result["result"], "SAME_MARKED_NORMAL_CLOSURE")

    def test_canonicalization_is_unrooted_and_retains_the_original_root_image(self):
        table = _graph(3, ((0, 0, 1), (1, 6, 2)))
        checked = core_verify.verify_fold(table, core.fold_core(table))
        self.assertNotEqual(checked.source_root_image, 0)
        self.assertEqual(checked.source_root_image, checked.original_vertex_map[0])
        for permutation in ([1, 2, 0], [2, 0, 1], [2, 1, 0]):
            renamed = _permuted(table, permutation)
            other = core_verify.verify_fold(renamed, core.fold_core(renamed))
            self.assertEqual(
                core_verify.compare_checked_cores(checked, other)["result"],
                "SAME_MARKED_NORMAL_CLOSURE",
            )
            for source, row in enumerate(renamed):
                for label, target in enumerate(row):
                    if target >= 0:
                        self.assertEqual(
                            other.transitions[other.original_vertex_map[source]][label],
                            other.original_vertex_map[target],
                        )

    def test_equal_hashes_of_different_exact_forms_are_not_identity_proofs(self):
        left = _graph(1, ((0, 0, 0),))
        right = _graph(1, ((0, 1, 0),))
        with patch.object(core, "_sha256", return_value="0" * 64):
            proof_left, proof_right = core.fold_core(left), core.fold_core(right)
        with patch.object(core_verify, "_digest", return_value="0" * 64):
            checked_left = core_verify.verify_fold(left, proof_left)
            checked_right = core_verify.verify_fold(right, proof_right)
        result = core_verify.compare_checked_cores(checked_left, checked_right)
        self.assertEqual(result["left_canonical_sha256"], result["right_canonical_sha256"])
        self.assertEqual(result["result"], "NOT_IDENTIFIED")

    def test_unequal_stable_trees_do_not_decide_group_inequality(self):
        # Both trees have trivial loop normal closure in the same ambient F4.
        left, right = [[-1] * 8], _graph(2, ((0, 0, 1),))
        result = core_verify.same_marked_core(
            left, core.fold_core(left), right, core.fold_core(right)
        )
        self.assertEqual(result["result"], "NOT_IDENTIFIED")


class CoreDifferentialAndArchiveTests(unittest.TestCase):
    def test_random_small_receipts_match_exhaustive_least_congruences(self):
        rng = random.Random(45045)
        graphs = [_cascade()]
        for _ in range(24):
            size = rng.randrange(2, 6)
            table = [[-1] * 8 for _ in range(size)]
            for vertex in range(1, size):
                candidates = [
                    (source, label) for source in range(vertex) for label in range(8)
                    if table[source][label] < 0
                ]
                source, label = rng.choice(candidates)
                table[source][label] = vertex
                table[vertex][INV[label]] = source
            for _ in range(20):
                source, target, label = rng.randrange(size), rng.randrange(size), rng.randrange(8)
                if table[source][label] < 0 and table[target][INV[label]] < 0:
                    table[source][label] = target
                    table[target][INV[label]] = source
            graphs.append(table)
        witnessed = 0
        for index, table in enumerate(graphs):
            with self.subTest(graph=index):
                receipt = core.fold_core(table, max_product_states=300)
                checked = core_verify.verify_fold(table, receipt)
                current = table
                original_map = list(range(len(table)))
                for step in receipt["steps"]:
                    current, image = _exhaustive_quotient(current, step["open_start"], step["open_end"])
                    original_map = [image[vertex] for vertex in original_map]
                    witnessed += 1
                expected, names = _shortlex_canonical(current)
                self.assertEqual(checked.transitions, expected)
                self.assertEqual(
                    checked.original_vertex_map, tuple(names[vertex] for vertex in original_map)
                )
                self.assertLessEqual(receipt["producer"]["product_states"], 300)
        self.assertGreater(witnessed, 5)

    def test_actual_c11_pair_has_different_verified_cores_not_different_groups(self):
        cases = []
        for name, expected in (("c11_stable35", 35), ("c11_fold77", 11)):
            fixture = json.loads((FIXTURES / f"{name}.json").read_text(encoding="ascii"))
            item = fixture["archive_item"]
            table = item["graph"]["transitions"]
            with self.assertRaises(ValueError):
                core_verify.verify_fold(table, item["folding"])
            checked = core_verify.verify_fold(table, core.fold_core(table))
            self.assertEqual(len(checked.transitions), expected)
            self.assertFalse(checked.saturation_verified)
            cases.append(checked)
        self.assertEqual(
            core_verify.compare_checked_cores(*cases)["result"], "NOT_IDENTIFIED"
        )


if __name__ == "__main__":
    unittest.main()
