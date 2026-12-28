"""Phase41 horizontal forests: finite excursion certificates, not graph TF proofs."""

from collections import Counter
from math import gcd

from .model import INV, TYPES
from .verify import verify_graph
from .words import fingerprint

# The expanded graph has a trivalent centre for each selected occurrence.
# Contract its first spoke to recover that vertex in the original B graph.
_SPOKES = tuple(tuple(i for i, port in enumerate((0, 4, 3)) if port in ports)
                for ports in TYPES)
_HORIZONTAL = (2, 5, 6, 7)


def _components(graph):
    if len(graph.types) != sum(graph.inventory):
        raise ValueError('The template must include all vertices')
    if any(label not in (2, 6) for label, _, _ in graph.edges):
        raise ValueError('Only z and w may be fixed in a horizontal forest')
    seen = set()
    for root in range(len(graph.types)):
        if root in seen:
            continue
        seen.add(root)
        tree = [(root, -1)]
        for v, previous in tree:
            for label in TYPES[graph.types[v]]:
                if label == previous or label not in _HORIZONTAL:
                    continue
                dest = graph.adj[v][label]
                if dest < 0:
                    raise ValueError('Every z and w port must be matched')
                if dest in seen:
                    raise ValueError('The z/w template contains a cycle')
                seen.add(dest)
                tree.append((dest, INV[label]))
        yield tree


def _positive_vector(matrix, scale):
    # Cramer's rule on (scale I - matrix) v = 1. If rho < scale, the
    # inverse is a convergent nonnegative geometric series. Check the
    # integer inequality directly: a determinant sign alone is not enough.
    def determinant(rows):
        (a, b, c), (d, e, f), (g, h, i) = rows
        return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

    rows = [[scale*(i == j)-x for j, x in enumerate(row)] for i, row in enumerate(matrix)]
    if determinant(rows) <= 0:
        return None
    vector = []
    for j in range(3):
        vector.append(determinant([row[:j] + [1] + row[j+1:] for row in rows]))
    if min(vector) <= 0:
        return None
    divisor = gcd(*vector)
    vector = [v//divisor for v in vector]
    slack = [scale*v-sum(x*y for x, y in zip(row, vector, strict=True))
             for row, v in zip(matrix, vector, strict=True)]
    if min(slack) <= 0:
        raise ValueError('Inconsistent excursion inequality')
    return {'vector': vector, 'slack': slack}


def check_forest(initial):
    """Compute the exact squared return matrix from the literal z/w trees.

    The numerator at i,j sums squared multiplicities of each *word*,
    not of each abstract tree or of each pair of endpoint types.
    """
    graph = verify_graph(initial)
    sizes = Counter(len(tree) for tree in _components(graph))
    mu = sum(graph.inventory[t] for t in (1, 3, 5))
    # Intern paths by (previous ID, signed last letter). Different physical
    # excursions with the same spelling must use the same ID across trees.
    words = {}
    counts = Counter()
    squares = [[0]*3 for _ in range(3)]
    for start, typ in enumerate(graph.types):
        incoming = _SPOKES[typ]
        if not incoming:
            continue
        pending = [(start, -1, 0)]
        while pending:
            v, previous, word = pending.pop()
            for i in incoming:
                for j in _SPOKES[graph.types[v]]:
                    if not word and i == j:
                        continue  # immediate reversal of a spoke
                    key = i, word, j
                    squares[i][j] += 2*counts[key]+1
                    counts[key] += 1
            for label in _HORIZONTAL:
                dest = graph.adj[v][label]
                if label != previous and dest >= 0:
                    child = words.setdefault((word, label), len(words)+1)
                    pending.append((dest, INV[label], child))
    transfer = [[sum(row)-v for v in row] for row in squares]
    witness = _positive_vector(transfer, mu*mu)
    return {'schema': 'portsearch-excursion-v1', 'marking': 'phase41', 'field': 'F2',
            'template_sha256': fingerprint(graph.dump()), 'inventory': list(graph.inventory),
            'vertices': len(graph.types), 'selected': mu, 'tree_sizes': sorted(sizes.items()),
            'squares': squares, 'transfer': transfer, 'denominator': mu*mu, 'witness': witness,
            'subcritical': witness is not None, 'odd_augmentation': bool(mu % 2),
            'finite_matching_status': 'UNKNOWN'}


def repeat_forest(initial, copies):
    """Fix disjoint copies of a forest, leaving both x and y pools global."""
    if type(copies) is not int or copies < 1:
        raise ValueError('Use a positive number of template copies')
    graph = verify_graph(initial)
    for _ in _components(graph):
        pass
    if copies * sum(graph.inventory[t] for t in (1, 3, 5)) % 2 != 1:
        raise ValueError('The matching search needs odd total selected count')
    n = len(graph.types)
    return {'schema': 'portsearch-graph-v2', 'inventory': [copies*x for x in graph.inventory],
            'types': graph.types*copies,
            'edges': [[label, u+offset, v+offset] for offset in range(0, n*copies, n)
                      for label, u, v in graph.edges]}
