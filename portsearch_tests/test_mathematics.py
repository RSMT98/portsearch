"""Finite algebra checks for the exact lemmas admitted by the proof kernel."""

import unittest

from portsearch.model import INV, ROOTS, TYPES
from portsearch.words import canonical_word, reduce_word


def add(*polynomials):
    result = set()
    for polynomial in polynomials:
        result.symmetric_difference_update(polynomial)
    return result


def mul(left, right):
    result = set()
    for a in left:
        for b in right:
            word = reduce_word(a + b)
            if word in result:
                result.remove(word)
            else:
                result.add(word)
    return result


def substitute(polynomial, mapping):
    result = set()
    for word in polynomial:
        expanded = []
        for letter in word:
            if letter in mapping:
                expanded.extend(mapping[letter])
            elif INV[letter] in mapping:
                expanded.extend(INV[x] for x in reversed(mapping[INV[letter]]))
            else:
                expanded.append(letter)
        reduced = reduce_word(expanded)
        result.symmetric_difference_update({reduced})
    return result


class MathematicalContractTests(unittest.TestCase):
    def test_port_balances_supply_the_four_current_equations(self):
        # A set represents coefficients in F2 on the seven type currents.
        u = {1, 3, 5}
        p, q = {3, 4, 5, 6}, {1, 4, 6}
        v, s = {0, 5, 6}, {2, 4, 5}
        self.assertEqual(p ^ q, u)
        expected = {
            0: (u, q ^ v ^ s),
            1: (u, p ^ s),
            2: (p ^ v, q),
            6: (v, s),
        }
        for label, (sources, targets) in expected.items():
            self.assertEqual({i for i, t in enumerate(TYPES) if label in t}, sources)
            self.assertEqual({i for i, t in enumerate(TYPES) if INV[label] in t}, targets)
        for odd_k in (1, 3, 5, 7, 33):
            self.assertEqual((len(u) * odd_k) % 2, 1)

    def test_each_universal_root_has_the_required_regular_factorization(self):
        one = {()}
        x, y, z, w = ({(letter,)} for letter in (0, 1, 2, 6))
        d = {
            (), (1,), (2,), (6,), (0, 6), (1, 6), (0, 2),
            (6, 2), (0, 6, 2), (1, 6, 2),
        }
        self.assertEqual(substitute(d, {2: ()}), add(x, y))
        self.assertEqual(substitute(d, {6: ()}), add(x, mul(y, z)))
        self.assertEqual(
            substitute(d, {0: (1,)}),
            mul(add(one, y, w), add(one, z)),
        )
        b = add(one, x, y)
        self.assertEqual(
            d, add(mul(mul(b, add(one, w)), add(one, z)), x, mul(y, z)),
        )
        self.assertEqual(
            substitute(d, {0: (1, 2)}),
            substitute(mul(mul(b, add(one, w)), add(one, z)), {0: (1, 2)}),
        )
        self.assertEqual(len(b) % 2, 1)
        self.assertEqual(len(add(one, y, w)) % 2, 1)
        self.assertEqual(
            {canonical_word(root) for root in ROOTS},
            {(2,), (6,), (0, 3), (0, 5, 3)},
        )


if __name__ == "__main__":
    unittest.main()
