import unittest
from math import isqrt
from unittest.mock import patch

from portsearch import bounds


PROFILE_SCHEMA = "portsearch-degree-profile-range-v2"
LEGACY_SCHEMA = "portsearch-moore-range-v1"
ODD_SCHEMA = "portsearch-odd-profile-range-v3"
SCOPE = "connected uniform B graphs with the declared minimum girth"
ODD_SCOPE = "connected uniform odd B(k) graphs with the declared minimum girth"

# Frozen certificate-method facts, not a promise that future default bounds cannot improve.
PROFILE_FACTS = (
    # girth, typed tree, AHL Note-3 ceiling, combined count, last excluded odd k
    (3, 5, 5, 5, -1),
    (4, 8, 7, 8, 1),
    (5, 14, 13, 14, 1),
    (6, 20, 19, 20, 1),
    (7, 32, 34, 34, 3),
    (8, 45, 49, 49, 5),
    (9, 70, 85, 85, 11),
    (10, 96, 121, 121, 17),
    (11, 149, 209, 209, 29),
    (12, 206, 297, 297, 41),
    (13, 321, 513, 513, 73),
    (14, 441, 729, 729, 103),
    (15, 685, 1258, 1258, 179),
    (16, 944, 1787, 1787, 255),
)

ODD_FACTS = (
    # girth, forced degree-4 path ball (even g>=4 only), combined count, last odd k
    (1, None, 1, -1),
    (2, None, 3, -1),
    (3, None, 5, -1),
    (4, 8, 9, 1),
    (5, None, 14, 1),
    (6, 21, 22, 3),
    (7, None, 34, 3),
    (8, 47, 50, 7),
    (9, None, 85, 11),
    (10, 99, 122, 17),
    (11, None, 209, 29),
    (12, 203, 298, 41),
    (13, None, 513, 73),
    (14, 411, 730, 103),
    (15, None, 1258, 179),
    (16, 827, 1788, 255),
)


def certificate(girth, count, through=-1, schema=PROFILE_SCHEMA):
    return {
        "schema": schema,
        "girth": girth,
        "minimum_vertices": count,
        "odd_k_from": 1,
        "odd_k_through": through,
        "scope": ODD_SCOPE if schema == ODD_SCHEMA else SCOPE,
    }


class BoundTests(unittest.TestCase):
    def test_profile_schema_replays_the_audited_table(self):
        for girth, typed, profile, combined, through in PROFILE_FACTS:
            with self.subTest(girth=girth):
                proof = certificate(girth, combined, through)
                self.assertEqual(
                    bounds.verify_range(proof),
                    {"status": "CHECKED_GIRTH_RANGE_EXCLUSION", **proof},
                )
                self.assertEqual(bounds._typed_minimum_vertices(girth), typed)
                self.assertEqual(bounds._profile_minimum_vertices(girth), profile)
                self.assertEqual(bounds._checked_typed_minimum_vertices(girth), typed)
                self.assertEqual(bounds._checked_profile_minimum_vertices(girth), profile)
                self.assertGreaterEqual(bounds.minimum_vertices(girth), combined)

    def test_odd_schema_replays_the_nonbipartite_excess_table(self):
        for girth, path, combined, through in ODD_FACTS:
            with self.subTest(girth=girth):
                proof = certificate(girth, combined, through, ODD_SCHEMA)
                self.assertEqual(
                    bounds.verify_range(proof),
                    {"status": "CHECKED_GIRTH_RANGE_EXCLUSION", **proof},
                )
                if path is not None:
                    self.assertEqual(bounds._degree4_path_minimum_vertices(girth), path)
                    self.assertEqual(bounds._checked_degree4_path_minimum_vertices(girth), path)
                self.assertGreaterEqual(bounds.minimum_vertices(girth), combined)

    def test_small_girths_keep_the_loop_and_parallel_edge_conventions(self):
        for girth, odd_count in ((1, 1), (2, 3)):
            with self.subTest(girth=girth):
                self.assertEqual(bounds.minimum_vertices(girth), odd_count)
                self.assertEqual(bounds.excluded_range(girth)["odd_k_through"], -1)
                for schema in (PROFILE_SCHEMA, LEGACY_SCHEMA):
                    proof = certificate(girth, girth, schema=schema)
                    self.assertEqual(bounds.verify_range(proof)["minimum_vertices"], girth)
                proof = certificate(girth, odd_count, schema=ODD_SCHEMA)
                self.assertEqual(bounds.verify_range(proof)["minimum_vertices"], odd_count)

    def test_produced_ranges_are_scoped_checked_exclusions(self):
        for girth, _, _, necessary, _ in PROFILE_FACTS:
            with self.subTest(girth=girth):
                proof = bounds.excluded_range(girth)
                self.assertEqual(proof["schema"], ODD_SCHEMA)
                checked = bounds.verify_range(proof)
                self.assertEqual(checked["scope"], ODD_SCOPE)
                self.assertGreaterEqual(checked["minimum_vertices"], necessary)
                upper = checked["odd_k_through"]
                if upper >= 1:
                    self.assertLess(7 * upper, checked["minimum_vertices"])
                self.assertGreaterEqual(7 * (upper + 2), checked["minimum_vertices"])

    def test_nonbipartite_bound_excludes_the_two_new_finite_sizes(self):
        for girth, k in ((6, 3), (8, 7)):
            with self.subTest(girth=girth, k=k):
                proof = bounds.excluded_range(girth, k)
                checked = bounds.verify_range(proof)
                self.assertEqual(checked["schema"], ODD_SCHEMA)
                self.assertEqual(checked["scope"], ODD_SCOPE)
                self.assertEqual(checked["odd_k_through"], k)
                self.assertLess(7 * k, checked["minimum_vertices"])

    def test_finite_caps_include_even_upper_limits(self):
        for cap, through in ((1, 1), (2, 1), (9, 9), (10, 9), (16, 15)):
            with self.subTest(cap=cap):
                proof = bounds.excluded_range(10, cap)
                self.assertEqual(proof["odd_k_through"], through)
                self.assertEqual(bounds.verify_range(proof)["odd_k_through"], through)

    def test_historical_ceil_boundary_does_not_exclude_equality(self):
        # Note 3 gives 14+14*sqrt(6), whose ceiling is exactly 49.
        proof = certificate(8, 49, 5)
        self.assertEqual(bounds.verify_range(proof)["odd_k_through"], 5)
        with self.assertRaises(ValueError):
            bounds.verify_range({**proof, "odd_k_through": 7})
        # The next girth's order bound is not a license to extend this interval.
        with self.assertRaises(ValueError):
            bounds.verify_range({**proof, "minimum_vertices": 50, "odd_k_through": 7})

    def test_old_profile_ranges_do_not_inherit_the_new_excess(self):
        for girth, count, through in ((2, 2, -1), (4, 8, 1), (6, 20, 1), (8, 49, 5), (10, 121, 17)):
            proof = certificate(girth, count, through, PROFILE_SCHEMA)
            with self.subTest(girth=girth):
                self.assertEqual(bounds.verify_range(proof)["minimum_vertices"], count)
                with self.assertRaises(ValueError):
                    bounds.verify_range({**proof, "minimum_vertices": count + 1})
        for forged in (certificate(6, 20, 1, ODD_SCHEMA), certificate(8, 49, 5, ODD_SCHEMA)):
            with self.subTest(forged=forged), self.assertRaises(ValueError):
                bounds.verify_range(forged)

    def test_certificate_scopes_are_bound_to_their_frozen_schemas(self):
        proofs = (
            certificate(6, 14, 1, LEGACY_SCHEMA),
            certificate(6, 20, 1, PROFILE_SCHEMA),
            certificate(6, 22, 3, ODD_SCHEMA),
        )
        for proof in proofs:
            wrong_scope = SCOPE if proof["schema"] == ODD_SCHEMA else ODD_SCOPE
            with self.subTest(schema=proof["schema"]), self.assertRaises(ValueError):
                bounds.verify_range({**proof, "scope": wrong_scope})

    def test_sound_shorter_or_empty_intervals_remain_valid(self):
        for through in (-1, 1, 9, 15, 17):
            for schema, count in ((PROFILE_SCHEMA, 121), (ODD_SCHEMA, 122)):
                with self.subTest(through=through, schema=schema):
                    self.assertEqual(
                        bounds.verify_range(certificate(10, count, through, schema))["odd_k_through"],
                        through,
                    )

    def test_legacy_replay_preserves_degree_three_counts(self):
        old_counts = (1, 2, 4, 6, 10, 14, 22, 30, 46, 62, 94, 126, 190, 254, 382, 510)
        for girth, count in enumerate(old_counts, 1):
            upper = (count - 1) // 7
            if upper % 2 == 0:
                upper -= 1
            proof = certificate(girth, count, upper, LEGACY_SCHEMA)
            with self.subTest(girth=girth):
                self.assertEqual(bounds.verify_range(proof)["minimum_vertices"], count)
        self.assertEqual(
            bounds.verify_range(certificate(4, 6, schema=LEGACY_SCHEMA))["odd_k_through"],
            -1,
        )
        self.assertEqual(
            bounds.verify_range(certificate(10, 62, 7, LEGACY_SCHEMA))["odd_k_through"],
            7,
        )
        for forged in (
            certificate(4, 7, schema=LEGACY_SCHEMA),
            certificate(4, 8, 1, LEGACY_SCHEMA),
            certificate(10, 63, 7, LEGACY_SCHEMA),
            certificate(10, 121, 17, LEGACY_SCHEMA),
            certificate(4, 6),
            certificate(10, 62, 7),
            certificate(10, 62, 9, LEGACY_SCHEMA),
        ):
            with self.subTest(forged=forged), self.assertRaises(ValueError):
                bounds.verify_range(forged)

    def test_checker_rejects_corrupted_producer_arithmetic_independently(self):
        # A saved proof cannot become valid or invalid with a producer/model mutation.
        with (
            patch.object(bounds, "minimum_vertices", return_value=122),
            patch.object(bounds, "_minimum_vertices", return_value=122),
            patch.object(bounds, "_typed_minimum_vertices", return_value=122),
            patch.object(bounds, "_profile_minimum_vertices", return_value=122),
            patch.object(bounds, "_degree4_path_minimum_vertices", return_value=122),
            patch("portsearch.model.TYPES", ()),
            patch("portsearch.model.INV", ()),
        ):
            for proof in (
                certificate(4, 8, 1),
                certificate(9, 85, 11),
                certificate(10, 121, 17),
                certificate(10, 62, 7, LEGACY_SCHEMA),
                certificate(6, 22, 3, ODD_SCHEMA),
                certificate(8, 50, 7, ODD_SCHEMA),
                certificate(10, 122, 17, ODD_SCHEMA),
            ):
                with self.subTest(proof=proof):
                    self.assertEqual(
                        bounds.verify_range(proof)["minimum_vertices"],
                        proof["minimum_vertices"],
                    )
            with self.assertRaises(ValueError):
                bounds.verify_range(certificate(10, 122, 17))
            with self.assertRaises(ValueError):
                bounds.verify_range(certificate(6, 23, 3, ODD_SCHEMA))

    def test_forged_counts_scopes_and_intervals_are_rejected(self):
        replacements = {
            "schema": (None, False, "portsearch-odd-profile-range-v4"),
            "girth": (None, True, 0, -1, 4097, 10.0, "10"),
            "odd_k_from": (None, True, 0, 3, 1.0, "1"),
            "odd_k_through": (None, True, -3, 0, 2, 19, 17.0, "17"),
            "scope": (None, "all torsion-free groups", SCOPE + " without a girth limit"),
        }
        for schema, count, upper in ((LEGACY_SCHEMA, 62, 7), (PROFILE_SCHEMA, 121, 17), (ODD_SCHEMA, 122, 17)):
            proof = certificate(10, count, upper, schema)
            for field, values in replacements.items():
                for value in values:
                    with self.subTest(schema=schema, field=field, value=value), self.assertRaises(ValueError):
                        bounds.verify_range({**proof, field: value})
            for count_value in (None, True, 0, count - 1, count + 1, float(count), str(count)):
                with self.subTest(schema=schema, count=count_value), self.assertRaises(ValueError):
                    bounds.verify_range({**proof, "minimum_vertices": count_value})
        for field in proof:
            missing = dict(proof)
            del missing[field]
            with self.subTest(missing=field), self.assertRaises(ValueError):
                bounds.verify_range(missing)
        with self.assertRaises(ValueError):
            bounds.verify_range({**proof, "unrestricted": True})
        for invalid in (None, [], (), 1):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                bounds.verify_range(invalid)

    def test_girth_validation_precedes_the_internal_cache(self):
        bounds.minimum_vertices(1)
        for invalid in (True, False, None, 0, -1, 4097, 1.0, "1", [], {}):
            with self.subTest(invalid=invalid):
                with self.assertRaises(ValueError):
                    bounds.minimum_vertices(invalid)
                with self.assertRaises(ValueError):
                    bounds.excluded_range(invalid)

    def test_maximum_size_must_be_a_positive_integer_or_none(self):
        for invalid in (True, False, 0, -1, 1.0, "1", [], {}):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                bounds.excluded_range(10, invalid)
        proof = bounds.excluded_range(10, None)
        self.assertGreaterEqual(proof["odd_k_through"], 17)
        self.assertEqual(bounds.verify_range(proof)["scope"], ODD_SCOPE)

    def test_high_girth_radical_ceiling_uses_exact_arithmetic(self):
        for girth in (256, 4096):
            # g=4m: n_0(1+sqrt(6),g) = c+c*sqrt(6), c=2*(6**m-1)/5.
            coefficient = 2 * (6 ** (girth // 4) - 1) // 5
            radicand = 6 * coefficient * coefficient
            expected = coefficient + isqrt(radicand) + 1
            with self.subTest(girth=girth):
                self.assertLess((expected - coefficient - 1) ** 2, radicand)
                self.assertGreater((expected - coefficient) ** 2, radicand)
                self.assertEqual(bounds._profile_minimum_vertices(girth), expected)
                self.assertEqual(bounds._checked_profile_minimum_vertices(girth), expected)
                self.assertGreaterEqual(bounds.minimum_vertices(girth), expected + 1)
                proof = certificate(girth, expected)
                self.assertEqual(bounds.verify_range(proof)["minimum_vertices"], expected)
                proof = certificate(girth, expected + 1, schema=ODD_SCHEMA)
                self.assertEqual(bounds.verify_range(proof)["minimum_vertices"], expected + 1)


if __name__ == "__main__":
    unittest.main()
