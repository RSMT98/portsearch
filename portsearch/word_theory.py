"""Incremental closed-walk implication circuits for admitted exclusion rules.

Auxiliary atoms may over-approximate paths. Forward implications force every
actual path; choosing exactly the actual paths extends every permitted graph.
This preserves graph projection without reverse/Tseitin equivalences.
"""

from .model import INV, POS, ROOTS, TYPES
from .verify import verify_rule
from .words import canonical_word


def protected_rules(periods=3):
    """Finite useful instances, not a claim that longer cycles are impossible."""
    if type(periods) is not int or periods < 0:
        raise ValueError('Periods must be a nonnegative integer')
    result = []
    for root in ROOTS:
        for exponent in range(1, periods + 1):
            rule = {'schema': 'portsearch-rule-v1',
                    'premises': [list(canonical_word(root * exponent))],
                    'derivation': [{'op': 'premise', 'index': 0}],
                    'conclusion': {'root': list(root), 'exponent': exponent}}
            verify_rule(rule)
            result.append(rule)
    return result


class WordTheory:
    """Append checked global word constraints to a fixed matching encoding."""

    def __init__(self, graph, variables):
        self.graph = graph
        self.variables = variables
        self.top = len(variables)
        self.clauses = []
        self.paths = {}
        self.closed = {}
        self.rules = set()

    def _join(self, terms):
        normalized = set()
        for term in terms:
            if any(atom is False for atom in term):
                continue
            normalized.add(tuple(sorted({atom for atom in term if atom is not True})))
        if () in normalized:
            return True
        if not normalized:
            return False
        ordered = sorted(normalized)
        if len(ordered) == 1 and len(ordered[0]) == 1:
            return ordered[0][0]
        self.top += 1
        for term in ordered:
            self.clauses.append([-atom for atom in term] + [self.top])
        return self.top

    def _edge(self, label, source, target):
        if label not in TYPES[self.graph.types[source]] or INV[label] not in TYPES[self.graph.types[target]]:
            return False
        fixed = self.graph.adj[source][label]
        if fixed >= 0:
            return fixed == target
        if self.graph.adj[target][INV[label]] >= 0:
            return False
        edge = (label, source, target) if label in POS else (INV[label], target, source)
        return self.variables[edge]

    def _paths(self, word):
        if word in self.paths:
            return self.paths[word]
        n = len(self.graph.types)
        if len(word) == 1:
            label = word[0]
            sources = [v for v in range(n) if label in TYPES[self.graph.types[v]]]
            targets = [v for v in range(n) if INV[label] in TYPES[self.graph.types[v]]]
            paths = {}
            for source in sources:
                fixed = self.graph.adj[source][label]
                if fixed >= 0:
                    paths[source, fixed] = True
                else:
                    for target in targets:
                        atom = self._edge(label, source, target)
                        if atom is not False:
                            paths[source, target] = atom
        else:
            previous = self._paths(word[:-1])
            edges = self._paths(word[-1:])
            outgoing = {}
            for (source, target), atom in edges.items():
                outgoing.setdefault(source, []).append((target, atom))
            products = {}
            for (source, via), first in previous.items():
                for target, second in outgoing.get(via, ()):
                    products.setdefault((source, target), []).append((first, second))
            paths = {pair: self._join(products[pair]) for pair in sorted(products)}
        self.paths[word] = paths
        return paths

    def _closed(self, word):
        if word not in self.closed:
            paths = self._paths(word)
            self.closed[word] = self._join((paths.get((v, v), False),) for v in range(len(self.graph.types)))
        return self.closed[word]

    def add_rule(self, rule):
        """Return newly appended clauses; each rule is checked before use."""
        identifier = verify_rule(rule)
        if identifier in self.rules:
            return []
        first = len(self.clauses)
        atoms = [self._closed(tuple(word)) for word in rule['premises']]
        if not any(atom is False for atom in atoms):
            self.clauses.append(sorted({-atom for atom in atoms if atom is not True}))
        self.rules.add(identifier)
        return self.clauses[first:]
