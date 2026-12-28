"""Independent reconstruction of the closed-walk-implications-v1 CNF.

Imports no producer, matching generator or SAT solver. Atom allocation follows
the documented prefix/source/target order. Minimal path valuations witness
extension of every graph not excluded by the admitted word rules.
"""

from .verify import _INV, _POS, _TYPES, verify_rule


def word_encoding(graph, edge_ids, rules):
    """Return total variable count and independently reconstructed clauses."""
    count = len(edge_ids)
    clauses, matrices, closures, admitted = [], {}, {}, set()
    size = len(graph.types)

    def disjunction(alternatives):
        nonlocal count
        terms = set()
        for alternative in alternatives:
            if False in [x for x in alternative if type(x) is bool]:
                continue
            values = tuple(sorted(set(x for x in alternative if type(x) is int)))
            if not values:
                return True
            terms.add(values)
        terms = sorted(terms)
        if not terms:
            return False
        if len(terms) == len(terms[0]) == 1:
            return terms[0][0]
        count += 1
        clauses.extend([*[-v for v in term], count] for term in terms)
        return count

    def matrix(word):
        if word in matrices:
            return matrices[word]
        if len(word) == 1:
            letter = word[0]
            table = [{} for _ in range(size)]
            for u, typ in enumerate(graph.types):
                if letter not in _TYPES[typ]:
                    continue
                if graph.adj[u][letter] >= 0:
                    table[u][graph.adj[u][letter]] = True
                    continue
                for v, target_type in enumerate(graph.types):
                    if _INV[letter] not in _TYPES[target_type] or graph.adj[v][_INV[letter]] >= 0:
                        continue
                    physical = (letter, u, v) if letter in _POS else (_INV[letter], v, u)
                    table[u][v] = edge_ids[physical]
        else:
            left, right = matrix(word[:-1]), matrix(word[-1:])
            table = []
            for row in left:
                alternatives = {}
                for middle, first in row.items():
                    for target, second in right[middle].items():
                        alternatives.setdefault(target, []).append((first, second))
                table.append({target: disjunction(alternatives[target]) for target in sorted(alternatives)})
        matrices[word] = table
        return table

    for rule in rules:
        identifier = verify_rule(rule)
        if identifier in admitted:
            continue
        atoms = []
        for premise in rule['premises']:
            word = tuple(premise)
            if word not in closures:
                table = matrix(word)
                closures[word] = disjunction((table[v].get(v, False),) for v in range(size))
            atoms.append(closures[word])
        if not any(atom is False for atom in atoms):
            clauses.append(sorted(set(-atom for atom in atoms if type(atom) is int)))
        admitted.add(identifier)
    return count, clauses
