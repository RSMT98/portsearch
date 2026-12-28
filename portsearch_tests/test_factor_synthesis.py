import copy
import unittest

from portsearch.verify import verify_rule
from portsearch.words import canonical_word


class FactorSynthesisTests(unittest.TestCase):
    def test_discovers_phase46_even_z_factors_without_hardcoded_identities(self):
        from portsearch.factor_synthesis import propose
        for exponent in (2, 4, 8, 16):
            premise = canonical_word((0,) + (2,) * exponent + (3,))
            proofs = propose([premise], max_steps=100000, span=16)
            self.assertEqual(len(proofs), 1)
            self.assertEqual(proofs[0]["conclusion"]["kind"], "odd_factor")
            verify_rule(proofs[0])
            bad = copy.deepcopy(proofs[0])
            bad["conclusion"]["left"].append([])
            with self.assertRaises(ValueError):
                verify_rule(bad)

    def test_zero_budget_proposes_nothing(self):
        from portsearch.factor_synthesis import propose
        self.assertEqual(propose([(0, 2, 2, 3)], max_steps=0), [])


if __name__ == "__main__":
    unittest.main()
