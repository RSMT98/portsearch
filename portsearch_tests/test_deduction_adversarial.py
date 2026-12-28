"""Native replay of E006 mutation controls; forests are now valid inputs."""

import copy
import hashlib
import json
import unittest
from unittest.mock import patch

from portsearch import deduction_verify as checker
from portsearch import deduction as producer


INV = (4, 3, 5, 1, 0, 2, 7, 6)


def graph(size, edges):
    table = [[-1] * 8 for _ in range(size)]
    for source, label, target in edges:
        if table[source][label] != -1 or table[target][INV[label]] != -1:
            raise ValueError("An occupied test port was reused")
        table[source][label] = target
        table[target][INV[label]] = source
    return table


def square():
    return graph(4, ((0, 0, 1), (1, 1, 2), (3, 0, 2), (0, 1, 3)))


def gap_source():
    # yx closes at 1; at 2, y is known and the final x is one missing edge.
    return graph(4, ((0, 0, 1), (1, 1, 0), (0, 2, 2), (2, 1, 3)))


def inverse_collision_source():
    # Required x:2->3 collides with existing x:4->3, forcing 2=4.
    return graph(5, ((0, 0, 1), (1, 1, 0), (0, 2, 2), (3, 1, 2), (4, 0, 3)))


def join_source():
    # The source relator yx travels from 2 to 4, so their equality is forced.
    return graph(5, ((0, 0, 1), (1, 1, 0), (0, 2, 2), (2, 1, 3), (3, 0, 4)))


def tree():
    return graph(3, ((0, 0, 1), (1, 1, 2)))


class DeductionTests(unittest.TestCase):
    def checked(self, source, **kwargs):
        receipt = producer.produce(source, **kwargs)
        report = checker.verify(source, receipt)
        self.assertTrue(report["normal_closure_preserved"])
        self.assertFalse(report["saturation_verified"])
        return receipt, report

    def test_one_gap_adds_only_the_forced_edge_without_fresh_vertices(self):
        source = gap_source()
        receipt, _ = self.checked(source)
        self.assertTrue(receipt["steps"])
        first = receipt["steps"][0]
        self.assertEqual(first["kind"], "edge")
        self.assertEqual(first["edge"], [3, 0, 2])
        self.assertEqual(first["vertex_map"], list(range(4)))
        self.assertLessEqual(len(receipt["final"]["transitions"]), len(source))
        self.assertEqual(receipt["final"]["transitions"][3][0], 2)

    def test_occupied_inverse_port_forces_the_least_endpoint_equality(self):
        source = inverse_collision_source()
        receipt, _ = self.checked(source)
        first = receipt["steps"][0]
        self.assertEqual(first["kind"], "edge")
        self.assertEqual(first["edge"], [2, 0, 3])
        self.assertEqual(first["vertex_map"], [0, 1, 2, 3, 2])
        self.assertEqual(receipt["final"]["original_vertex_map"][2],
                         receipt["final"]["original_vertex_map"][4])

    def test_fully_defined_open_relator_forces_a_join(self):
        source = join_source()
        receipt, _ = self.checked(source)
        first = receipt["steps"][0]
        self.assertEqual((first["kind"], first["start"], first["end"]), ("join", 2, 4))
        self.assertEqual(first["vertex_map"], [0, 1, 2, 3, 2])
        bad = copy.deepcopy(receipt)
        bad["steps"][0]["end"] = 3
        with self.assertRaises(ValueError):
            checker.verify(source, bad)

    def test_tree_has_complete_empty_basis_and_no_protected_power(self):
        source = tree()
        receipt, report = self.checked(source)
        self.assertEqual(receipt["basis"], [])
        self.assertEqual(receipt["steps"], [])
        self.assertIsNone(receipt["power"])
        self.assertEqual(report["outcome"], "UNKNOWN")
        self.assertEqual(receipt["final"]["transitions"], source)

    def test_commutator_square_stays_unknown_with_nonzero_integer_root_images(self):
        source = square()
        receipt, report = self.checked(source)
        self.assertEqual(len(receipt["basis"]), 1)
        self.assertIsNone(receipt["power"])
        self.assertEqual(report["outcome"], "UNKNOWN")
        marks, potentials = (1, 3, 9, -3, -1, -9, 27, -27), (0, 1, 4, 3)
        for vertex, row in enumerate(source):
            for label, target in enumerate(row):
                if target >= 0:
                    self.assertEqual(potentials[target] - potentials[vertex], marks[label])
        roots = ((2,), (6,), (0, 3), (0, 5, 3))
        self.assertEqual([sum(marks[a] for a in word) for word in roots], [9, 27, -2, -11])

    def test_zero_and_partial_budgets_keep_replayable_partial_proofs(self):
        source = gap_source()
        for limit in (0, 1, 8, 24):
            with self.subTest(limit=limit):
                receipt, _ = self.checked(source, max_work=limit)
                self.assertLessEqual(receipt["producer"]["work"], limit)
                self.assertEqual(len(receipt["basis"]), 1)
                if limit == 0:
                    self.assertEqual(receipt["steps"], [])
                    self.assertEqual(receipt["final"]["transitions"], source)
                    self.assertIsNone(receipt["power"])

    def test_source_and_proof_are_not_mutated(self):
        source = gap_source()
        original = copy.deepcopy(source)
        receipt = producer.produce(source)
        retained = copy.deepcopy(receipt)
        checker.verify(source, receipt)
        self.assertEqual(source, original)
        self.assertEqual(receipt, retained)

    def test_checker_does_not_depend_on_the_producer(self):
        source = gap_source()
        receipt = producer.produce(source)
        with patch.object(producer, "produce", side_effect=RuntimeError("producer unavailable")):
            self.assertTrue(checker.verify(source, receipt)["normal_closure_preserved"])

    def test_invalid_source_incidence_is_rejected_by_both_sides(self):
        invalid_inverse = tree()
        invalid_inverse[0][0] = 2
        bool_target = tree()
        bool_target[0][0] = True
        bad_sources = (
            [], [[-1] * 7], [[-1] * 9], [[-2] + [-1] * 7],
            invalid_inverse, bool_target,
        )
        valid = producer.produce(tree())
        for source in bad_sources:
            with self.subTest(source=source):
                with self.assertRaises(ValueError):
                    producer.produce(source)
                with self.assertRaises(ValueError):
                    checker.verify(source, valid)

    def test_complete_source_basis_cannot_omit_a_true_relator(self):
        source = gap_source()
        receipt = producer.produce(source)
        receipt["basis"].clear()
        with self.assertRaises(ValueError):
            checker.verify(source, receipt)

    def test_false_source_premises_and_source_binding_are_rejected(self):
        source = gap_source()
        original = producer.produce(source)
        mutations = []
        bad = copy.deepcopy(original)
        bad["basis"][0]["word"][0] = 6
        mutations.append(bad)
        bad = copy.deepcopy(original)
        bad["basis"][0]["vertices"][-1] = 0
        mutations.append(bad)
        bad = copy.deepcopy(original)
        bad["source_sha256"] = "0" * 64
        mutations.append(bad)
        bad = copy.deepcopy(original)
        bad["basis"].append(copy.deepcopy(bad["basis"][0]))
        mutations.append(bad)
        for index, bad in enumerate(mutations):
            with self.subTest(mutation=index):
                with self.assertRaises(ValueError):
                    checker.verify(source, bad)

    def test_two_gap_invented_edge_is_rejected(self):
        source = gap_source()
        receipt = producer.produce(source)
        # Source word yx at 0 has neither the y prefix nor the reverse x suffix.
        receipt["steps"][0].update(start=0, gap=0, edge=[0, 1, 1])
        with self.assertRaises(ValueError):
            checker.verify(source, receipt)

    def test_wrong_forced_endpoint_and_extra_quotient_merges_are_rejected(self):
        source = gap_source()
        original = producer.produce(source)
        for field, value in (("edge", [3, 0, 0]), ("vertex_map", [0, 0, 0, 0]),
                             ("vertex_map", [0, 1, 2, True]), ("gap", True)):
            bad = copy.deepcopy(original)
            bad["steps"][0][field] = value
            with self.subTest(field=field, value=value):
                with self.assertRaises(ValueError):
                    checker.verify(source, bad)

    def test_corrupt_final_map_table_hash_and_extra_fields_are_rejected(self):
        source = gap_source()
        original = producer.produce(source)
        mutations = []
        bad = copy.deepcopy(original)
        bad["final"]["original_vertex_map"] = [0] * len(source)
        mutations.append(bad)
        bad = copy.deepcopy(original)
        bad["final"]["source_root_image"] = 1
        mutations.append(bad)
        bad = copy.deepcopy(original)
        bad["final"]["sha256"] = "0" * 64
        mutations.append(bad)
        bad = copy.deepcopy(original)
        bad["final"]["transitions"] = [[0] * 8]
        bad["final"]["original_vertex_map"] = [0] * len(source)
        bad["final"]["sha256"] = hashlib.sha256(
            json.dumps([[0] * 8], separators=(",", ":")).encode("ascii")
        ).hexdigest()
        mutations.append(bad)
        bad = copy.deepcopy(original)
        bad["normal_closure_preserved"] = True
        mutations.append(bad)
        for index, bad in enumerate(mutations):
            with self.subTest(mutation=index):
                with self.assertRaises(ValueError):
                    checker.verify(source, bad)

    def test_arbitrary_x_power_and_fake_protected_power_are_rejected(self):
        source = graph(2, ((0, 0, 0), (0, 1, 1)))
        original = producer.produce(source)
        for root, exponent, vertices in (
            ([0], 1, [0, 0]), ([2], 1, [0, 0]),
            ([2], True, [0, 0]), ([], 1, [0]), ([8], 1, [0, 0]),
        ):
            receipt = copy.deepcopy(original)
            receipt["power"] = {"root": root, "exponent": exponent, "vertices": vertices}
            receipt["producer"]["status"] = "power_found"
            with self.subTest(root=root, exponent=exponent):
                with self.assertRaises(ValueError):
                    checker.verify(source, receipt)


if __name__ == "__main__":
    unittest.main()
