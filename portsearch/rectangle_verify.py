"""Independent TF-conditional rectangle proof interpreter for named matching scopes.

The only non-elementary terminal is the same Nielsen--Soelberg Theorem 1.4
support bound as in support_verify. No native worker or SAT solver is imported.
"""
from .support_verify import _D
from .verify import _POS, _fields, _integer, _sequence


class _Differences:
    """Sparse, explicit classes of ordered pairs. None denotes the identity."""

    def __init__(self):
        self.members = {}

    def equal(self, x, y):
        return x == y or (x in self.members and self.members[x] is self.members.get(y))

    def unite(self, x, y):
        if x == y:
            return
        a, b = self.members.get(x), self.members.get(y)
        if a is None:
            if b is None:
                self.members[x] = self.members[y] = [x, y]
            else:
                b.append(x)
                self.members[x] = b
        elif b is None:
            a.append(y)
            self.members[y] = a
        elif a is not b:
            if len(a) < len(b):
                a, b = b, a
            for z in b:
                self.members[z] = a
            a.extend(b)

    def identify(self, a, b, c, d):
        self.unite(_key(a, b), _key(c, d))
        self.unite(_key(b, a), _key(d, c))


def _key(a, b):
    return None if a == b else (a, b)


def _instruction(value, length):
    if len(_sequence(value, 'Rectangle instruction')) != length:
        raise ValueError('Wrong rectangle instruction length')
    return value


def verify_rectangle(graph, certificate):
    """Check against a verifier-owned host and return the exact physical guard."""
    _fields(certificate, ('kind', 'anchor', 'edges', 'epochs'), 'Rectangle support proof')
    if certificate['kind'] != 'rectangle_support_v1':
        raise ValueError('Unknown rectangle proof')
    size = len(graph.types)
    selected = [v for v, t in enumerate(graph.types) if t in (1, 3, 5)]
    if size != sum(graph.inventory) or len(selected) % 2 != 1:
        raise ValueError('A rectangle proof requires the full odd named inventory')
    names = {(): _integer(certificate['anchor'], 'D anchor', maximum=size-1)}
    auxiliary = []
    for word in _D:
        for length in range(1, len(word)+1):
            prefix = word[:length]
            if prefix not in names:
                names[prefix] = size + len(auxiliary)
                auxiliary.append((word[length-1], names[prefix[:-1]], names[prefix]))
    total = size + len(auxiliary)
    edges = []
    for triple in _sequence(certificate['edges'], 'Rectangle guard'):
        q, u, v = (_integer(x, 'Rectangle edge entry') for x in _instruction(triple, 3))
        if q not in _POS or u >= size or v >= size or graph.adj[u][q] != v:
            raise ValueError('Rectangle proof uses an absent physical edge')
        if edges and (q, u, v) <= edges[-1]:
            raise ValueError('Rectangle edges must be sorted and distinct')
        edges.append((q, u, v))
    used = set()
    classes = {}

    def site(x):
        _integer(x, 'Rectangle vertex', maximum=total-1)
        return classes.get(x, x)

    def merge(target, others):
        if target in others:
            raise ValueError('Redundant rectangle terminal')
        for v, name in classes.items():
            if name in others:
                classes[v] = target
        for v in others:
            classes[v] = target

    for epoch in _sequence(certificate['epochs'], 'Rectangle proof epochs'):
        ids, crosses, end = _instruction(epoch, 3)
        # A quotient change discards both tables. Only previously checked site
        # identifications survive; no later equation can justify an earlier one.
        tables = _Differences(), _Differences()
        first = {}

        def seed(q, u, v):
            a, b = classes.get(u, u), classes.get(v, v)
            if q in first:
                tables[0].identify(a, b, *first[q])
            else:
                first[q] = (a, b)

        for edge in auxiliary:
            seed(*edge)
        previous = -1
        for index in _sequence(ids, 'Rectangle seed references'):
            _integer(index, 'Rectangle edge ID', maximum=len(edges)-1)
            if index <= previous:
                raise ValueError('Rectangle seeds must be sorted and distinct')
            used.add(index)
            previous = index
            seed(*edges[index])
        for step in _sequence(crosses, 'Rectangle transpositions'):
            side, i, j, k, last = _instruction(step, 5)
            _integer(side, 'Rectangle side', maximum=1)
            a, b, c, d = map(site, (i, j, k, last))
            # R_ab = p_a^-1 p_b, L_ab = p_a p_b^-1.
            # R_ab=R_cd iff L_ac=L_bd, and conversely with R,L exchanged.
            if not tables[side].equal(_key(a, b), _key(c, d)):
                raise ValueError('Unproved rectangle antecedent')
            tables[1-side].identify(a, c, b, d)
        if len(_sequence(end, 'Rectangle terminal')) < 4:
            raise ValueError('Incomplete rectangle terminal')
        kind = _integer(end[0], 'Rectangle terminal opcode', maximum=2)
        table = tables[_integer(end[1], 'Rectangle terminal side', maximum=1)]
        points = [site(x) for x in end[2:]]
        if kind == 0:
            if len(points) != 2 or not table.equal(_key(*points), None):
                raise ValueError('Unproved identity difference')
            merge(points[0], {points[1]})
        elif kind == 1:
            a, b, c, d = _instruction(points, 4)
            if not table.equal(_key(a, b), _key(c, d)) or (a != c and b != d):
                raise ValueError('Unproved shared-coordinate cancellation')
            if a == c:
                merge(b, {d})
            else:
                merge(a, {c})
        else:
            # With difference g, p_next=p_i g (R) or g^-1 p_i (L).
            # Closing implies g^m=1, hence g=1 under TF. Different current
            # classes are NOT assumed to be different actual group elements.
            if len(set(points)) != len(points):
                raise ValueError('Repeated quotient site in a rectangle period')
            base = _key(points[0], points[1])
            for i in range(1, len(points)):
                if not table.equal(base, _key(points[i], points[(i+1) % len(points)])):
                    raise ValueError('Unproved cyclic difference equality')
            merge(points[0], set(points[1:]))

    if len(used) != len(edges):
        raise ValueError('Unreferenced rectangle guard edge')

    def bound(vertices):
        odd = set()
        for x in vertices:
            odd.symmetric_difference_update((classes.get(x, x),))
        return len(odd)

    # Even sites omitted by discovery count here. Further identifications
    # can only decrease these bounds, so no nonidentity proof is needed.
    u, d = bound(selected), bound(names[word] for word in _D)
    if d > 2 and u+d >= 16:
        raise ValueError('Rectangle equalities do not prove a support exclusion')
    return edges
