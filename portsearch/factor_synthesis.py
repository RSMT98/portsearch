"""Bounded F2 coefficient search for replayable odd/binomial factorizations.

This is an opt-in producer. It uses finite word pools and can miss identities;
only a factor identity accepted by the independent kernel is an exclusion.
"""

from .model import INV, POS
from .obstructions import D_TERMS, _slice
from .rules import _eliminate
from .words import canonical_word, inverse, reduce_word


class _Limit(Exception):
    pass


class _Budget:
    def __init__(self, steps):
        self.remaining = steps

    def spend(self):
        if self.remaining == 0:
            raise _Limit
        self.remaining -= 1


def _divide(terms, h, span, budget):
    # Finite candidates along right-h orbits. This is a linear equation for A,
    # not an assumption that all group elements commute or have unique roots.
    pool = set(terms)
    for term in sorted(terms):
        left = right = term
        for _ in range(span):
            budget.spend()
            left = reduce_word(left + inverse(h))
            right = reduce_word(right + h)
            if max(len(left), len(right)) > 256:
                raise _Limit
            pool.update((left, right))
    pool = sorted(pool)
    rows = sorted(set(terms) | set(pool) | {reduce_word(word + h) for word in pool})
    row_ids = {word: i for i, word in enumerate(rows)}
    basis = {}
    for column, word in enumerate(pool):
        budget.spend()
        vector = (1 << row_ids[word]) ^ (1 << row_ids[reduce_word(word + h)])
        combination = 1 << column
        while vector:
            budget.spend()
            pivot = vector.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = vector, combination
                break
            row, witness = basis[pivot]
            vector ^= row
            combination ^= witness
    target = sum(1 << row_ids[word] for word in terms)
    solution = 0
    while target:
        budget.spend()
        pivot = target.bit_length() - 1
        if pivot not in basis:
            return None
        row, witness = basis[pivot]
        target ^= row
        solution ^= witness
    return {word for i, word in enumerate(pool) if solution & (1 << i)}


def _search(terms, span, depth, budget):
    candidates = [(letter,) for letter in POS]
    for first in sorted(terms):
        for second in sorted(terms):
            if first != second:
                budget.spend()
                h = reduce_word(inverse(first) + second)
                if 0 < len(h) <= 8:
                    candidates.append(h)
    seen = set()
    for h in candidates:
        key = min(h, inverse(h))
        if key in seen:
            continue
        seen.add(key)
        left = _divide(terms, h, span, budget)
        if left is None:
            continue
        if len(left) % 2:
            return left, [h]
        if depth > 1 and left:
            inner = _search(left, span, depth - 1, budget)
            if inner is not None:
                a, factors = inner
                return a, factors + [h]
    return None


def propose(relators, *, max_steps=20000, span=8, max_factors=2):
    """Propose a checked rule from canonical relators; budget failure is []."""
    for name, value, minimum in (("max_steps", max_steps, 0), ("span", span, 0),
                                 ("max_factors", max_factors, 1)):
        if type(value) is not int or value < minimum:
            raise ValueError(f"Invalid {name} budget")
    if max_factors > 4:
        raise ValueError("Factor synthesis supports at most four factors")
    premises = sorted({canonical_word(word) for word in relators} - {()})
    if not premises or not max_steps:
        return []
    budget = _Budget(max_steps)
    nodes = [{"op": "premise", "index": i} for i in range(len(premises))]
    active = [(word, i) for i, word in enumerate(premises)]
    reductions, terms, generators = [], list(D_TERMS), set(POS)
    try:
        while active:
            choices = []
            for i, (word, source) in enumerate(active):
                for letter in sorted(generators):
                    budget.spend()
                    if sum(a in (letter, INV[letter]) for a in word) == 1:
                        choices.append((len(word), letter, i))
            if not choices:
                break
            _, letter, index = min(choices)
            relation, source = active[index]
            reductions.append({"source": source, "letter": letter})
            terms = [_eliminate(relation, term, letter) for term in terms]
            if any(len(term) > 256 for term in terms):
                raise _Limit
            following = []
            for i, (word, target) in enumerate(active):
                if i == index:
                    continue
                budget.spend()
                result = _eliminate(relation, word, letter)
                if len(result) > 256:
                    raise _Limit
                if result:
                    following.append((result, len(nodes)))
                    nodes.append({"op": "eliminate", "relation": source,
                                  "target": target, "letter": letter})
            active = following
            generators.remove(letter)
        polynomial = set()
        for term in terms:
            polynomial.symmetric_difference_update((term,))
        if not polynomial:
            return _slice(premises, nodes, {"kind": "d_support", "reductions": reductions,
                                            "equalities": [], "bound": 0})
        found = _search(polynomial, span, max_factors, budget)
        if found is None:
            return []
        left, factors = found
        if len(left) * (1 << len(factors)) > 4096:
            return []
        return _slice(premises, nodes, {
            "kind": "odd_factor", "left": [list(word) for word in sorted(left)],
            "factors": [list(word) for word in factors],
            "reductions": reductions, "equalities": [],
        })
    except _Limit:
        return []
