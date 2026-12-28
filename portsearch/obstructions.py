"""Bounded goal-directed proof discovery; every output is independently replayed.

Reuse ordinary elimination/overlap search, but target the ten D terms as well
as protected powers. General root extraction is explicitly TF-conditional.
"""

from .rules import _Closure, _ClosureLimit, _eliminate
from .verify import verify_rule
from .words import canonical_word, inverse, primitive_power

D_TERMS = ((), (1,), (2,), (6,), (0, 6), (1, 6), (0, 2),
           (6, 2), (0, 6, 2), (1, 6, 2))
_REFERENCES = dict(_Closure._REFERENCES, tf_root=("source",))


class _TerminalFound(Exception):
    def __init__(self, terminal):
        self.terminal = terminal


def _slice(premises, nodes, terminal):
    references = [step["source"] for step in terminal.get("reductions", ())]
    references += [step["source"] for step in terminal.get("equalities", ())]
    if "source" in terminal:
        references.append(terminal["source"])
    used = set()
    while references:
        index = references.pop()
        if index in used:
            continue
        used.add(index)
        references.extend(nodes[index][key] for key in _REFERENCES[nodes[index]["op"]])
    ordered = sorted(used)
    remap = {old: new for new, old in enumerate(ordered)}
    selected = sorted({nodes[index]["index"] for index in ordered
                       if nodes[index]["op"] == "premise"})
    premise_ids = {old: new for new, old in enumerate(selected)}
    derivation = []
    for index in ordered:
        node = dict(nodes[index])
        for field in _REFERENCES[node["op"]]:
            node[field] = remap[node[field]]
        if node["op"] == "premise":
            node["index"] = premise_ids[node["index"]]
        derivation.append(node)
    terminal = dict(terminal)
    for field in ("reductions", "equalities"):
        if field in terminal:
            terminal[field] = [dict(step, source=remap[step["source"]]) for step in terminal[field]]
    if "source" in terminal:
        terminal["source"] = remap[terminal["source"]]
    proof = {
        "schema": "portsearch-rule-v2", "context": "odd-B/F2/phase41-v1",
        "premises": [list(premises[index]) for index in selected],
        "derivation": derivation, "conclusion": terminal,
    }
    verify_rule(proof)
    return [proof]


class GoalClosure(_Closure):
    """The bounded closure control, with additional independently checked goals."""

    def _d_goal(self):
        terms = list(D_TERMS)
        reductions = []
        for letter, relation in sorted(self.definitions.items()):
            self._spend()
            terms = [_eliminate(relation, term, letter) for term in terms]
            if any(len(term) > self._WORD_LIMIT for term in terms):
                raise _ClosureLimit
            reductions.append({"source": self.known[relation], "letter": letter})
        parents = list(range(10))

        def find(index):
            while parents[index] != index:
                index = parents[index]
            return index

        equalities = []
        representatives = {}
        for index, term in enumerate(terms):
            previous = representatives.setdefault(term, index)
            parents[index] = previous
        unique = list(representatives.values())
        for position, second in enumerate(unique):
            for first in unique[:position]:
                if find(first) == find(second):
                    continue
                self._spend()
                target = canonical_word(terms[first] + inverse(terms[second]))
                source = self.known.get(target)
                if source is None:
                    continue
                equalities.append({"first": first, "second": second, "source": source})
                parents[find(second)] = find(first)
        odd = set()
        for index in range(10):
            odd.symmetric_difference_update((find(index),))
        if len(odd) <= 2:
            raise _TerminalFound({"kind": "d_support", "reductions": reductions,
                                  "equalities": equalities, "bound": len(odd)})

    def _transport_roots(self):
        super()._transport_roots()
        self._d_goal()
        # Ordinary powers are retained as premises; the extracted roots are
        # tagged instructions, never silently inserted as ordinary relations.
        for relation in sorted(self.active):
            self._spend()
            root, exponent = primitive_power(relation)
            if exponent > 1:
                result = self._derive(
                    {"op": "tf_root", "source": self.known[relation],
                     "root": list(root), "exponent": exponent}, root,
                )
                self.active.remove(relation)
                self.active.add(result)

    def _finish(self, found):
        return _slice(self.premises, self.nodes, {
            "kind": "protected_power", "source": found.source,
            "root": list(found.root), "exponent": found.exponent,
        })

    def run(self):
        try:
            return super().run()
        except _TerminalFound as found:
            return _slice(self.premises, self.nodes, found.terminal)


def seed_obstruction_rules():
    """Small checked guards, independent of graph size and connectivity."""
    recipes = (
        ([[0], [1, 6]], [(0, 0), (1, 6)], 2),
        ([[0], [1, 5], [2, 6]], [(0, 0), (1, 1), (2, 6)], 0),
    )
    rules = []
    for premises, reductions, bound in recipes:
        proof = {
            "schema": "portsearch-rule-v2", "context": "odd-B/F2/phase41-v1",
            "premises": premises,
            "derivation": [{"op": "premise", "index": i} for i in range(len(premises))],
            "conclusion": {
                "kind": "d_support", "bound": bound, "equalities": [],
                "reductions": [{"source": source, "letter": letter} for source, letter in reductions],
            },
        }
        verify_rule(proof)
        rules.append(proof)
    return rules


def even_z_rule(exponent):
    """Compile y=x*z^(even exponent) into the checked odd-factor schema."""
    if type(exponent) is not int or exponent % 2 or abs(exponent) > 2000:
        raise ValueError("An even-z packet requires an even exponent of magnitude at most 2000")

    def power(n):
        return [2] * n if n >= 0 else [5] * -n

    n = exponent + 1
    quotient = range(n) if n > 0 else range(n, 0)
    left = [[], [0], [1], [6], [0, 6], [1, 6]]
    left += [[0] + power(i) for i in quotient]
    rule = {
        "schema": "portsearch-rule-v2", "context": "odd-B/F2/phase41-v1",
        "premises": [[0] + power(exponent) + [3]],
        "derivation": [{"op": "premise", "index": 0}],
        "conclusion": {"kind": "odd_factor", "left": left, "factors": [[2]],
                       "reductions": [{"source": 0, "letter": 1}], "equalities": []},
    }
    verify_rule(rule)
    return rule


def even_z_obstruction(graph, *, max_steps=1000):
    """Recognize the entire signed even-z family by chain coordinates.

    The budget counts adjacency probes. Cyclic z-components are skipped here;
    their simpler protected-power exclusion belongs to the existing filter.
    """
    if type(max_steps) is not int or max_steps < 0:
        raise ValueError("max_steps must be a nonnegative integer")
    components, coordinates = {}, {}
    cyclic = set()
    spent = 0

    def edge(vertex, label):
        nonlocal spent
        if spent == max_steps:
            raise _ClosureLimit
        spent += 1
        return graph.adj[vertex][label]

    try:
        for root in range(len(graph.types)):
            if root in components:
                continue
            components[root], coordinates[root] = root, 0
            pending = [root]
            for source in pending:
                for label, delta in ((2, 1), (5, -1)):
                    target = edge(source, label)
                    if target < 0:
                        continue
                    expected = coordinates[source] + delta
                    if target not in components:
                        components[target], coordinates[target] = root, expected
                        pending.append(target)
                    elif coordinates[target] != expected:
                        cyclic.add(root)
        for source in range(len(graph.types)):
            a, b = edge(source, 0), edge(source, 1)
            if a < 0 or b < 0 or components[a] != components[b] or components[a] in cyclic:
                continue
            exponent = coordinates[b] - coordinates[a]
            if exponent % 2 or abs(exponent) > 2000:
                continue
            word = (0,) + ((2,) * exponent if exponent >= 0 else (5,) * -exponent) + (3,)
            trace = [source]
            for letter in word:
                target = edge(trace[-1], letter)
                if target < 0:
                    break
                trace.append(target)
            if len(trace) != len(word) + 1 or trace[-1] != source:
                continue
            rule = even_z_rule(exponent)
            certificate = {"kind": "relator_clause", "rule_id": verify_rule(rule),
                           "occurrences": [{"premise": 0, "vertices": trace}]}
            return (rule, certificate), spent
    except _ClosureLimit:
        pass
    return None, spent
