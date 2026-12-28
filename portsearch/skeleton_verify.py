"""Independent coverage checker for uniform B(1) and B(3) selected skeletons.

Vertex IDs are in type order. An internal pattern gives the incoming x sources
of type 1, then the incoming y sources of type 3, both in target order. Orbit
weights count named internal patterns, not isomorphism classes of completions.
"""

from itertools import combinations, permutations, product


_SELECTED = {k: tuple(t * k + i for t in (1, 3, 5) for i in range(k)) for k in (1, 3)}


def _selected(k):
    if type(k) is not int or k not in _SELECTED:
        raise ValueError("Skeleton coverage requires uniform k=1 or k=3")
    return _SELECTED[k]


def _sources(k, values, domain):
    if (type(values) not in (tuple, list) or len(values) != k
            or any(type(v) is not int or v not in domain for v in values)
            or len(set(values)) != k):
        raise ValueError("Expected distinct available selected sources")
    return tuple(values)


def _renamings(k, selected):
    # Each permutation lists the OLD positions in NEW target order. Its
    # inverse renames the corresponding source IDs, including type 5 roots.
    for one, three, five in product(permutations(range(k)), repeat=3):
        old = (t * k + i for t, order in ((1, one), (3, three), (5, five)) for i in order)
        yield dict(zip(old, selected)), one, three


def verify_charts(k, rows):
    """Expand every claimed orbit and check the full named pattern partition."""
    selected = _selected(k)
    # Lexicographic injection ranks give each named pair one byte of coverage.
    rank = {p: i for i, p in enumerate(permutations(selected, k))}
    width = len(rank)
    covered = bytearray(width * width)
    group = tuple(_renamings(k, selected))
    previous, total = -1, 0
    for row in rows:
        if type(row) not in (list, tuple) or len(row) != 3:
            raise ValueError("Malformed skeleton chart")
        x = _sources(k, row[0], selected)
        y = _sources(k, row[1], selected)
        weight = row[2]
        representative = rank[x] * width + rank[y]
        if representative <= previous:
            raise ValueError("Skeleton charts must be in strict lexicographic order")
        previous = representative
        orbit = {
            rank[tuple(rename[x[i]] for i in one)] * width
            + rank[tuple(rename[y[i]] for i in three)]
            for rename, one, three in group
        }
        if representative != min(orbit):
            raise ValueError("Noncanonical skeleton chart")
        # Distinct images, not group elements: stabilizers can be nontrivial.
        if type(weight) is not int or weight != len(orbit):
            raise ValueError("Incorrect skeleton orbit weight")
        for index in orbit:
            if covered[index]:
                raise ValueError("Overlapping skeleton orbits")
            covered[index] = 1
        total += weight
    if 0 in covered:
        raise ValueError("Incomplete skeleton partition")
    return total


def _unused(k, x_sources, y_sources):
    selected = _selected(k)
    x = _sources(k, x_sources, selected)
    y = _sources(k, y_sources, selected)
    return (x, y, tuple(v for v in selected if v not in x), tuple(v for v in selected if v not in y))


def assignments(k, x_sources, y_sources):
    """Enumerate all type 2 pairings, naming the targets by increasing x source."""
    _, _, free_x, free_y = _unused(k, x_sources, y_sources)
    for xs in combinations(free_x, k):
        for ys in permutations(free_y, k):
            yield xs, ys


def attached_edges(k, x_sources, y_sources, xs, ys):
    """Rebuild the original x/y matchings; leave all w/z ports unrestricted."""
    x, y, free_x, free_y = _unused(k, x_sources, y_sources)
    xs = _sources(k, xs, free_x)
    ys = _sources(k, ys, free_y)
    if any(a >= b for a, b in zip(xs, xs[1:])):
        raise ValueError("Type 2 x sources must be increasing")
    zero = tuple(v for v in free_x if v not in xs)
    six = (v for v in free_y if v not in ys)
    # Positive x=0 targets types 0,1,2; positive y=1 targets types 2,3,6.
    edges = [(0, u, v) for v, u in enumerate(zero + x + xs)]
    edges.extend((1, u, v) for v, u in enumerate(ys + y, 2 * k))
    edges.extend((1, u, v) for v, u in enumerate(six, 6 * k))
    edges.sort()
    return tuple(edges)
