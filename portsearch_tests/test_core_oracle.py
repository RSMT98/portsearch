import copy
import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

from portsearch import core, core_oracle, core_verify


INV = (4, 3, 5, 1, 0, 2, 7, 6)
FIXTURES = (
    Path(__file__).resolve().parent / "fixtures" / "core"
)


def _complete_B():
    # Exactly one vertex of each type, with literal x and z loops for controls.
    edges = (
        (1, 0, 1), (3, 0, 0), (5, 0, 2),
        (1, 1, 2), (3, 1, 3), (5, 1, 6),
        (0, 2, 1), (3, 2, 6), (4, 2, 4),
        (0, 6, 2), (5, 6, 4), (6, 6, 5),
    )
    table = [[-1] * 8 for _ in range(7)]
    for source, label, target in edges:
        table[source][label] = target
        table[target][INV[label]] = source
    return table


def _copies(table, number):
    size = len(table)
    return [
        [-1 if target == -1 else target + offset * size for target in row]
        for offset in range(number) for row in table
    ]


def _even_connected_B():
    table = _copies(_complete_B(), 2)
    # Exchange two y-edge targets between the two connected copies.
    table[1][1], table[8][1] = 9, 2
    table[9][3], table[2][3] = 1, 8
    return table


def _trace(table, root, exponent, start=0):
    vertices = [start]
    for _ in range(exponent):
        for label in root:
            start = table[start][label]
            if start == -1:
                raise ValueError("The test power is not a defined walk")
            vertices.append(start)
    return vertices


def _z_certificate(table):
    fold = core.fold_core(table, max_merges=0)
    start = fold["original_vertex_map"][4]
    return {
        "kind": "core_power", "fold": fold, "root": [2], "exponent": 1,
        "vertices": [start, start],
    }


def _fixture(name):
    retained = json.loads((FIXTURES / f"{name}.json").read_text(encoding="ascii"))
    return retained["archive_item"]["graph"]["transitions"]


class CoreOracleScopeTests(unittest.TestCase):
    def test_partial_budget_fold_can_certify_an_existing_ordinary_power(self):
        source = _complete_B()
        original = copy.deepcopy(source)
        for budget in ({"max_product_states": 0}, {"max_merges": 0}):
            with self.subTest(budget=budget):
                certificate = core_oracle.propose_exclusion(source, **budget)
                self.assertIsNotNone(certificate)
                report = core_verify.verify_B_exclusion(source, certificate)
                self.assertEqual(report["protected_root_class"], [2])
                self.assertEqual(report["exponent"], 1)
                self.assertEqual(report["formal_U_support_upper_bound"], 3)
                self.assertEqual(report["source_type_counts"], [1] * 7)
                self.assertTrue(report["excludes_torsion_free_and_nonzero_D"])
                self.assertFalse(report["saturation_verified"])
        self.assertEqual(source, original)

    def test_even_complete_connected_B_graph_is_explicitly_unsupported(self):
        source = _even_connected_B()
        certificate = _z_certificate(source)
        # The generic ordinary fold is valid, but the odd-B exclusion scope is not.
        self.assertTrue(core_verify.verify_fold(source, certificate["fold"]).normal_closure_preserved)
        with self.assertRaises(ValueError):
            core_oracle.propose_exclusion(source)
        with self.assertRaises(ValueError):
            core_verify.verify_B_exclusion(source, certificate)

    def test_incomplete_non_B_disconnected_and_invalid_inverse_inputs_are_rejected(self):
        incomplete = _complete_B()
        incomplete[4][2] = incomplete[4][5] = -1
        non_B = [[0] * 8]
        disconnected = _copies(_complete_B(), 3)
        inverse = _complete_B()
        inverse[0][2] = 2
        boolean = _complete_B()
        boolean[0][2] = True
        out_of_range = _complete_B()
        out_of_range[0][2] = 7
        wrong_width = _complete_B()
        wrong_width[0].pop()
        proof = _z_certificate(_complete_B())
        for source in ([], incomplete, non_B, disconnected, inverse, boolean, out_of_range, wrong_width):
            with self.subTest(source=source):
                with self.assertRaises(ValueError):
                    core_oracle.propose_exclusion(source)
                with self.assertRaises(ValueError):
                    core_verify.verify_B_exclusion(source, proof)

    def test_geometric_core_cuts_are_not_algebraic_exclusions(self):
        for kind in ("girth", "hall", "universal_power"):
            certificate = _z_certificate(_complete_B())
            certificate["kind"] = kind
            with self.subTest(kind=kind):
                with self.assertRaises(ValueError):
                    core_verify.verify_B_exclusion(_complete_B(), certificate)

    def test_replayer_never_calls_the_core_cycle_finder_or_fold_producer(self):
        source = _complete_B()
        certificate = _z_certificate(source)
        with patch.object(core_oracle, "_root_cycle", side_effect=RuntimeError("producer")):
            with patch.object(core, "fold_core", side_effect=RuntimeError("producer")):
                report = core_verify.verify_B_exclusion(source, certificate)
        self.assertTrue(report["ordinary_power_relation_verified"])


class CoreOracleMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = _fixture("c11_fold77")
        cls.certificate = core_oracle.propose_exclusion(cls.source)
        if cls.certificate is None:
            raise AssertionError("The retained 11-vertex complete core must contain z^11")

    def test_cyclic_inverse_and_conjugate_protected_root_spellings_are_checked(self):
        variants = (
            (2,), (5,), (6,), (7,), (0, 3), (3, 0), (1, 4), (4, 1),
            (0, 5, 3), (5, 3, 0), (3, 0, 5), (1, 2, 4),
            (0, 2, 4), (0, 4, 2),
        )
        table = self.certificate["fold"]["core"]["transitions"]
        for root in variants:
            certificate = copy.deepcopy(self.certificate)
            certificate["root"] = list(root)
            certificate["exponent"] = 11
            certificate["vertices"] = _trace(table, root, 11)
            with self.subTest(root=root):
                report = core_verify.verify_B_exclusion(self.source, certificate)
                self.assertTrue(report["ordinary_power_relation_verified"])

    def test_x_power_is_not_a_protected_B_exclusion_even_with_a_valid_core_trace(self):
        certificate = copy.deepcopy(self.certificate)
        table = certificate["fold"]["core"]["transitions"]
        certificate["root"] = [0]
        certificate["exponent"] = 11
        certificate["vertices"] = _trace(table, (0,), 11)
        self.assertEqual(certificate["vertices"][0], certificate["vertices"][-1])
        with self.assertRaises(ValueError):
            core_verify.verify_B_exclusion(self.source, certificate)

    def test_wrong_root_exponent_and_core_trace_are_rejected(self):
        changes = (
            ("root", []), ("root", [True]), ("root", [8]), ("root", [2, 2]),
            ("root", (2,)), ("exponent", 0), ("exponent", -1),
            ("exponent", True), ("exponent", "11"),
            ("exponent", self.certificate["exponent"] + 1),
            ("vertices", []), ("vertices", tuple(self.certificate["vertices"])),
        )
        for field, value in changes:
            certificate = copy.deepcopy(self.certificate)
            certificate[field] = value
            with self.subTest(field=field, value=value):
                with self.assertRaises(ValueError):
                    core_verify.verify_B_exclusion(self.source, certificate)
        for index, value in ((0, True), (1, -1), (1, 11), (1, 0), (-1, 1)):
            certificate = copy.deepcopy(self.certificate)
            certificate["vertices"][index] = value
            with self.subTest(vertex_index=index, value=value):
                with self.assertRaises(ValueError):
                    core_verify.verify_B_exclusion(self.source, certificate)

    def test_wrong_source_and_forged_fold_are_rejected(self):
        with self.assertRaises(ValueError):
            core_verify.verify_B_exclusion(_complete_B(), self.certificate)
        mutations = []
        bad = copy.deepcopy(self.certificate)
        bad["fold"]["canonical_sha256"] = "0" * 64
        mutations.append(bad)
        bad = copy.deepcopy(self.certificate)
        bad["fold"]["source_sha256"] = "0" * 64
        mutations.append(bad)
        bad = copy.deepcopy(self.certificate)
        bad["fold"]["steps"].pop(0)
        mutations.append(bad)
        bad = copy.deepcopy(self.certificate)
        bad["fold"]["original_vertex_map"] = [0] * len(self.source)
        mutations.append(bad)
        bad = copy.deepcopy(self.certificate)
        bad["trusted_archive_torsion"] = True
        mutations.append(bad)
        bad = copy.deepcopy(self.certificate)
        bad["fold"] = core_verify.verify_fold(self.source, bad["fold"]).to_dict()
        mutations.append(bad)
        for index, certificate in enumerate(mutations):
            with self.subTest(mutation=index):
                with self.assertRaises(ValueError):
                    core_verify.verify_B_exclusion(self.source, certificate)

    def test_core_power_replay_remains_active_under_optimization(self):
        code = """
import json, sys
from portsearch.core_verify import verify_B_exclusion
source, certificate = json.loads(sys.stdin.read())
try:
    verify_B_exclusion(source, certificate)
except ValueError:
    sys.exit(0)
sys.exit(9)
"""
        certificate = copy.deepcopy(self.certificate)
        certificate["root"] = [0]
        certificate["vertices"] = _trace(
            certificate["fold"]["core"]["transitions"], (0,), certificate["exponent"]
        )
        result = subprocess.run(
            [sys.executable, "-O", "-c", code],
            input=json.dumps([self.source, certificate]), text=True, capture_output=True,
            cwd=Path(__file__).resolve().parents[1], timeout=3,
        )
        self.assertEqual(result.returncode, 0, result.stderr)


class CoreOracleActualFixtureTests(unittest.TestCase):
    def test_stable35_is_unknown_not_a_torsion_free_claim(self):
        self.assertIsNone(core_oracle.propose_exclusion(_fixture("c11_stable35")))

    def test_fold77_checks_an_ordinary_power_and_original_formal_support_bound(self):
        source = _fixture("c11_fold77")
        certificate = core_oracle.propose_exclusion(source)
        self.assertIsNotNone(certificate)
        report = core_verify.verify_B_exclusion(source, certificate)
        self.assertEqual(report["core_vertices"], 11)
        self.assertEqual(report["selected_vertex_count"], 33)
        self.assertEqual(report["formal_U_support_upper_bound"], 33)

    def test_two_nonuniform455_graphs_reuse_a_core_trace_but_not_a_fold_receipt(self):
        left, right = _fixture("heis455_baseline"), _fixture("heis455_round005")
        left_proof = core_oracle.propose_exclusion(left)
        right_proof = core_oracle.propose_exclusion(right)
        self.assertIsNotNone(left_proof)
        self.assertIsNotNone(right_proof)
        same = core_verify.same_marked_core(left, left_proof["fold"], right, right_proof["fold"])
        self.assertEqual(same["result"], "SAME_MARKED_NORMAL_CLOSURE")
        self.assertNotEqual(left_proof["fold"]["source_sha256"], right_proof["fold"]["source_sha256"])
        transferred = {
            "kind": "core_power", "fold": right_proof["fold"],
            "root": left_proof["root"], "exponent": left_proof["exponent"],
            "vertices": left_proof["vertices"],
        }
        for source, proof in ((left, left_proof), (right, right_proof), (right, transferred)):
            report = core_verify.verify_B_exclusion(source, proof)
            self.assertEqual(report["core_vertices"], 115)
            self.assertEqual(report["source_type_counts"], [75, 35, 45, 35, 105, 85, 75])
            self.assertEqual(report["formal_U_support_upper_bound"], 155)
            self.assertEqual(report["selected_augmentation_mod2"], 1)
        with self.assertRaises(ValueError):
            core_verify.verify_B_exclusion(right, left_proof)


if __name__ == "__main__":
    unittest.main()
