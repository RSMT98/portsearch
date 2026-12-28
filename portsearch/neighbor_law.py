"""Exact squared-path certificates for the trivalent Phase41 expansion.

A cell fixes a base vertex and the *base types* at its three neighbors.
A transfer fixes a pair of cells and one matching label. E091 draws the
three opposite cells independently given the cell. E097 certifies a full
joint table instead and remembers the entering edge on fresh walks.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from .model import Graph, TYPES
from .verify import verify_graph
from .words import fingerprint

# File order of the three slots is significant. a,b,c point from a new
# center to the selected vertex, its x target and its y target respectively.
STARS = ("Bzw", "ABZ", "BCW", "ACz", "zZW", "AwW", "CZw", "abc")


def _need(ok, message):
    if not ok:
        raise ValueError(message)


def _records(doc, name, size, integer_columns):
    rows = doc[name]
    _need(isinstance(rows, list), f"Invalid {name} list")
    for row in rows:
        _need(isinstance(row, list) and len(row) == size and
              all(type(row[i]) is int for i in integer_columns), f"Invalid {name} row")
        _need(row[-1] > 0, f"Nonpositive {name} entry")
        yield row


def _inventory(n, a, e):
    b = n - a - e
    result = (e, a, b, a, 2*e-b, n-2*a, e)
    _need(min(result) >= 0 and n > 0, "Infeasible Phase41 profile")
    return result


def _pools():
    # Bind the split model to the solver's actual signed alphabet.
    for i, ports in enumerate(TYPES):
        _need((0 in ports) == (1 in ports), "Inconsistent selected pair")
        row = set()
        for letter, port in zip("ABCzZwW", (0, 4, 3, 2, 5, 6, 7), strict=True):
            if port in ports:
                row.add(letter)
        _need(row == set(STARS[i]), "Split star does not match Phase41")
    turns = [(x, y) for mask in STARS for x, y in product(mask, repeat=2) if x != y]
    _need(len(set(turns)) == len(turns), "Turn does not determine the base type")
    return {c: tuple(i for i, row in enumerate(STARS) if c.swapcase() in row)
            for c in "abcwzABCWZ"}


class NeighborLaw:
    """Parse and verify a strictly positive rational law, without an eigensolver."""

    def __init__(self, doc):
        _need(isinstance(doc, dict), "Invalid neighbor law schema")
        joint = doc.get("schema") == "e097-joint-v1"
        keys = {"schema", "n", "a", "e"}
        keys.update(("vertices", "price") if joint else ("cells", "transfers", "weight"))
        _need(doc.keys() == keys and (joint or doc["schema"] == "e091-fano-v1"),
              "Invalid neighbor law schema")
        _need(all(type(doc[k]) is int for k in ("n", "a", "e")), "Invalid inventory counts")
        self.n, self.a, self.e = doc["n"], doc["a"], doc["e"]
        self.inventory = _inventory(self.n, self.a, self.e)
        self.pools = _pools()
        domain = {(i, *q) for i, row in enumerate(STARS)
                  for q in product(*(self.pools[c] for c in row))}
        if joint:
            # E097 assigns IDs by base, then the three opposite bases in port order.
            self.cells = sorted(domain)
            self.mass = [0] * len(self.cells)
            self._joint = [{} for _ in self.cells]
        else:
            # E091 uses the supplied cell order and gives the one-port totals.
            self.cells = []
            self.mass = []
            self._joint = None
            for t, j, h, k, v in _records(doc, "cells", 5, range(5)):
                entry = (t, j, h, k)
                _need(entry in domain, "Duplicate or impossible cell")
                domain.remove(entry)
                self.cells.append(entry)
                self.mass.append(v)
            _need(not domain, "Incomplete cells")
        self.neighbors = [dict(zip(STARS[t], adj, strict=True)) for t, *adj in self.cells]
        self.mates = {}
        # Require the full Cartesian support. This permits bounded-error
        # transport rounding for every sufficiently large selected size.
        for i, (t, *_) in enumerate(self.cells):
            for c, u in self.neighbors[i].items():
                self.mates[i, c] = {j: 0 for j, entry in enumerate(self.cells)
                                    if entry[0] == u and self.neighbors[j][c.swapcase()] == t}
        if joint:
            self._read_joint(doc)
        else:
            for c, i, j, amount in _records(doc, "transfers", 4, (1, 2, 3)):
                _need(isinstance(c, str) and c in ("a", "b", "c", "w", "z") and
                      self.mates.get((i, c), {}).get(j) == 0, "Duplicate or incompatible transfer")
                self.mates[i, c][j] = amount
                self.mates[j, c.upper()][i] = amount
        count = Counter()
        for (t, *_), v in zip(self.cells, self.mass, strict=True):
            count[t] += v
        _need(tuple(count[i] for i in range(8)) == (*self.inventory, self.n), "Incorrect total by type")
        for (i, _), row in self.mates.items():
            _need(row and min(row.values()) > 0 and sum(row.values()) == self.mass[i],
                  "Missing edge pool or inconsistent cell marginal")
        if joint:
            self.summary = self._verify_joint(doc["price"])
        else:
            weights = {}
            for back, i, j, v in _records(doc, "weight", 4, (1, 2, 3)):
                _need(isinstance(back, str) and (back, i, j) not in weights,
                      "Duplicate or invalid price")
                weights[back, i, j] = v
            self.summary = self._verify(weights)
        self.summary["input_fingerprint"] = fingerprint(doc)

    def _read_joint(self, doc):
        for s, x, y, z, amount in _records(doc, "vertices", 5, range(5)):
            adj = (x, y, z)
            _need(0 <= s < len(self.cells) and adj not in self._joint[s],
                  "Invalid cell or repeated joint entry")
            for c, t in zip(self.neighbors[s], adj, strict=True):
                _need(t in self.mates[s, c], "Incompatible opposite cell")
                self.mates[s, c][t] += amount
            self.mass[s] += amount
            self._joint[s][adj] = amount
        for s, table in enumerate(self._joint):
            _need(len(table) == prod(len(self.mates[s, c]) for c in self.neighbors[s]),
                  "Missing joint entry")
        for (s, c), side in self.mates.items():
            if c.islower():
                _need(all(self.mates[t, c.upper()][s] == v for t, v in side.items()),
                      "Unbalanced joint pool")

    def _agreements(self):
        states = {}
        for i, left in enumerate(self.neighbors):
            for j, right in enumerate(self.neighbors):
                if self.cells[i][0] != self.cells[j][0]:
                    continue
                common = [c for c in left if left[c] == right[c]]
                for back, step in product(common, repeat=2):
                    if step != back:
                        states.setdefault((back, i, j), []).append(step)
        return states

    def _verify(self, weights):
        states = self._agreements()
        _need(weights.keys() == states.keys(), "Incorrect domain of transfer prices")
        arcs = 0
        ratio = Fraction(0)
        for (back, i, j), choices in states.items():
            left = 0
            for c in choices:
                for u, f in self.mates[i, c].items():
                    for v, g in self.mates[j, c].items():
                        key = (c.swapcase(), u, v)
                        if key in weights:
                            left += weights[key] * f * g
                            arcs += 1
            right = weights[back, i, j] * self.mass[i] * self.mass[j]
            _need(left < right, "Squared-path certificate fails a strict inequality")
            ratio = max(ratio, Fraction(left, right))
        return self._audit("portsearch-neighbor-law-audit-v1", len(states), arcs, ratio)

    def _verify_joint(self, prices):
        # Pair two oriented sides (back, current, previous). At each end of
        # the edge there must be a common turn. Store only the lexicographically
        # smaller order of the walks: interchanging them preserves every row sum.
        common = self._agreements()
        rows = sorted((d, s, u, t, v) for d, s, t in common if s <= t
                      for u in self.mates[s, d] for v in self.mates[t, d]
                      if (s < t or u <= v) and (d.swapcase(), u, v) in common)
        _need(isinstance(prices, list) and len(prices) == len(rows) and
              all(type(p) is int and p > 0 for p in prices), "Invalid joint price column")

        # Index destinations by the departing cells and letter. A diagonal
        # target occurs only once, a nondiagonal target in both orders.
        exits = defaultdict(list)
        for (d, s, u, t, v), p in zip(rows, prices, strict=True):
            exits[d.swapcase(), u, v].append((s, t, p))
            if s != t or u != v:
                exits[d.swapcase(), v, u].append((t, s, p))

        turns = defaultdict(Counter)
        for s, table in enumerate(self._joint):
            for adj, amount in table.items():
                slots = zip(self.neighbors[s], adj, strict=True)
                for (d, u), (f, w) in product(slots, repeat=2):
                    if d != f:
                        turns[s, d, u, f][w] += amount
        states = arcs = 0
        ratio = Fraction(0)
        for (d, s, u, t, v), p in zip(rows, prices, strict=True):
            multiplicity = 2 if s != t or u != v else 1
            states += multiplicity
            lhs = 0
            for f in common[d, s, t]:
                left, right = turns[s, d, u, f], turns[t, d, v, f]
                targets = exits[f, s, t]
                arcs += multiplicity * len(targets)
                lhs += sum(left[w] * right[z] * price for w, z, price in targets)
            rhs = p * self.mates[s, d][u] * self.mates[t, d][v]
            _need(lhs < rhs, "Joint squared-path certificate fails a strict inequality")
            if lhs * ratio.denominator > rhs * ratio.numerator:
                ratio = Fraction(lhs, rhs)
        return self._audit("portsearch-joint-law-audit-v1", states, arcs, ratio,
                           prices=len(rows), refined_types=sum(map(len, self._joint)))

    def _audit(self, schema, states, arcs, ratio, **extra):
        return {"schema": schema, "field": "F2",
                "inventory": list(self.inventory), "formal_selected": self.n,
                "vertices_per_selected": str(Fraction(sum(self.inventory), self.n)),
                "cells": len(self.cells), "edge_pools": sum(map(len, self.mates.values())) // 2,
                "states": states, "transitions": arcs, "maximum_ratio": str(ratio),
                "subcritical": True, "finite_matching_status": "UNKNOWN", **extra}

    def layout(self, selected):
        """Round into an actual finite product of matching pools, with O(1) errors."""
        _need(type(selected) is int and selected > 0 and selected % 2, "Expected positive odd selected count")
        a, e = ((2*selected*u+self.n)//(2*self.n) for u in (self.a, self.e))
        a = min(a, selected//2)
        e = max((selected-a+2)//3, min(e, selected-a))
        inventory = _inventory(selected, a, e)
        sizes = (*inventory, selected)
        simple = defaultdict(Counter)
        for (i, c), other in self.mates.items():
            if c.islower():
                t = self.cells[i][0]
                simple[c][t, self.neighbors[i][c]] += self.mass[i]
        margins = {}
        for c, table in simple.items():
            for (u, v), amount in _round(table, selected, self.n,
                                         [{key[z]: sizes[key[z]] for key in table} for z in range(2)]).items():
                margins[u, c, v] = margins[v, c.upper(), u] = amount

        rounded = {}
        for t, stars in enumerate(STARS):
            table = {cell[1:]: self.mass[i] for i, cell in enumerate(self.cells) if cell[0] == t}
            quotas = [{j: margins[t, c, j] for j in self.pools[c]} for c in stars]
            for adj, f in _round(table, selected, self.n, quotas).items():
                rounded[t, *adj] = f
        volume = [rounded[row] for row in self.cells]
        pairs = defaultdict(dict)
        for (i, c), other in self.mates.items():
            if c.islower():
                table = pairs[c, self.cells[i][0], self.neighbors[i][c]]
                for j, f in other.items():
                    table[i, j] = f
        incidence = defaultdict(dict)
        for (c, _, _), table in pairs.items():
            quotas = [{key[z]: volume[key[z]] for key in table} for z in range(2)]
            for (i, j), f in _round(table, selected, self.n, quotas).items():
                incidence[i, c][j] = incidence[j, c.upper()][i] = f
        refined = []
        for i, amount in enumerate(volume):
            if not amount:
                continue
            quotas = [incidence[i, c] for c in self.neighbors[i]]
            if self._joint is None:
                table = {triple: prod(d[t] for d, t in zip(quotas, triple, strict=True))
                         for triple in product(*quotas)}
                rounded = _round(table, 1, amount**2, quotas)
            else:
                rounded = _round(self._joint[i], selected, self.n, quotas)
            for triple, f in rounded.items():
                if f:
                    refined.append([i, *triple, f])
        schema = "portsearch-neighbor-layout-v1" if self._joint is None else "portsearch-joint-layout-v1"
        return {"schema": schema,
                "law": self.summary["input_fingerprint"], "inventory": list(inventory),
                "formal_selected": selected, "refined": refined,
                "finite_matching_status": "UNKNOWN"}

    def sample(self, selected, seed):
        """Draw once before girth conditioning and contract the a matching."""
        _need(type(seed) is int, "Expected integer seed")
        layout = self.layout(selected)
        inventory = layout["inventory"]
        groups = defaultdict(list)
        counts = defaultdict(list)
        for i, x, y, z, number in layout["refined"]:
            groups[self.cells[i][0]].append((i, (x, y, z), number))
        offset = 0
        for t, row in enumerate(STARS):
            for i, adj, number in groups[t]:
                for c, j in zip(row, adj, strict=True):
                    counts[i, c, j].extend(range(offset, offset+number))
                offset += number
        points = sum(inventory)
        _need(offset == points+selected, "Wrong split inventory")
        rng = Random(seed)
        graph = Graph(None, inventory=inventory, types=[t for t, n in enumerate(inventory) for _ in range(n)])
        origins = {}
        for (i, c, j), sources in sorted(counts.items(), key=lambda entry: (entry[0][1], entry[0])):
            if not c.islower():
                continue
            targets = counts[j, c.upper(), i]
            rng.shuffle(targets)
            _need(len(sources) == len(targets), "Unbalanced rounded pool")
            for u, v in zip(sources, targets, strict=True):
                if c == "a":
                    origins[u] = v
                else:
                    graph.add_edge({"b": 0, "c": 1, "z": 2, "w": 6}[c], origins[u] if u >= points else u, v)
        result = graph.dump()
        verify_graph(result, complete=True)
        return result


def _round(weights, numerator, denominator, margins):
    """Round a complete Cartesian array, preserving every one-way marginal."""
    rest = [dict(d) for d in margins]
    result = {}
    for key, raw in sorted(weights.items()):
        f = min(raw*numerator//denominator, *(d[i] for d, i in zip(rest, key, strict=True)))
        for d, i in zip(rest, key, strict=True):
            d[i] -= f
        result[key] = f
    while all(d for d in rest):
        key = tuple(next((i for i in d if d[i]), None) for d in rest)
        if None in key:
            break
        f = min(d[i] for d, i in zip(rest, key, strict=True))
        result[key] += f
        for d, i in zip(rest, key, strict=True):
            d[i] -= f
    _need(not any(any(d.values()) for d in rest), "Incompatible rounded margins")
    return result
