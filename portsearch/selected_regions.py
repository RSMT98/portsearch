"""Exact partial matching counts and group reductions for B(a,b,c).

Only verified selected orbits enter the ledger. All counts below are local to
one internal x/y pattern. Neither connectivity nor absence of loops is assumed.
"""

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from math import comb, factorial, perm


@dataclass(frozen=True, slots=True)
class Profile:
    a: int
    b: int
    c: int

    def __post_init__(self):
        if any(type(x) is not int or x < 0 for x in (self.a, self.b, self.c)):
            raise ValueError('Profile counts must be nonnegative integers')
        if self.c % 2 == 0 or min(self.inventory) < 0:
            raise ValueError('Expected a balanced nonnegative profile with odd selected count')

    @property
    def inventory(self):
        a, b, c = self.a, self.b, self.c
        return a+c-b, a, b, a, 2*a+2*c-3*b, c, a+c-b

    @property
    def selected(self):
        return 2*self.a+self.c

    @property
    def attachments(self):
        m = self.a+self.c
        return comb(m, self.b)*perm(m, self.b)

    @property
    def patterns(self):
        return perm(self.selected, self.a)**2

    @property
    def raw(self):
        _, a, b, _, d, c, e = self.inventory
        return factorial(self.selected)**2 * factorial(b+c+d) * factorial(a+d+e)

    @property
    def tail(self):
        # Type 2 named by x source, types 0 and 6 by remainders. Type 4
        # named by the remaining w sources, before choosing z.
        _, a, b, _, d, c, e = self.inventory
        names = factorial(b)*factorial(e)**2*factorial(d)
        w, z = b+c+d, a+d+e
        return names * acyclic(w, w, c, w)//factorial(d) * acyclic(z, z, d, z)

    def native_header(self):
        if sum(self.inventory) > 255 or 10*self.a+8*self.c-6*self.b > 180:
            raise ValueError('Profile exceeds native v1 capacity; use symbolic search with --attachments 0')
        return bytes((self.a, self.b, self.c))

    @property
    def protect_yxz(self):
        _, a, b, _, d, c, _ = self.inventory
        return (2*a+c < 14) or (b+c+d < 14) or (2*a+c == 15 and 2*b > c)


def acyclic(left, right, common, edges):
    """Size-edges partial injections with no directed cycle.

    Inclusion-exclusion over disjoint directed cycles: on any j>=2 common
    points, permutations cancel by sign. Only the single-loop term survives.
    """
    total = comb(left, edges)*perm(right, edges)
    if not edges:
        return total
    return total - common*comb(left-1, edges-1)*perm(right-1, edges-1)


@lru_cache(maxsize=65536)
def _trees(slots):
    """Directed spanning trees with distinct physical outgoing/incoming slots.

    Distinguish an edge, then contract it. Each finished tree has precisely
    m-1 distinguished versions, even for equal component inventories.
    """
    if len(slots) == 1:
        return 1
    count = 0
    for i, (x, y) in enumerate(slots):
        for j in range(i):
            u, v = slots[j]
            ways = x*v + u*y
            if ways:
                rest = slots[:j] + slots[j+1:i] + slots[i+1:]
                merged = (x+u-1, y+v-1)
                count += ways*_trees(tuple(sorted((*rest, merged))))
    trees, remainder = divmod(count, len(slots)-1)
    if remainder:
        raise ValueError('Inconsistent distinguished-edge count')
    return trees


def _reduce(word):
    stack = []
    for c in word:
        if stack and stack[-1] == -c:
            stack.pop()
        else:
            stack.append(c)
    while stack and stack[0] == -stack[-1]:
        stack = stack[1:-1]
    for p in range(1, len(stack)//2+1):
        if len(stack) % p == 0 and stack[:p]*(len(stack)//p) == stack:
            return tuple(stack[:p])
    return tuple(stack)


@lru_cache(maxsize=131072)
def _domain(word):
    """Sufficient subgroup-domain and character shapes; see K3_SEARCH.md."""
    r = _reduce(word)
    if not r:
        return False
    for g in (1, 2):
        places = [i for i, c in enumerate(r) if abs(c) == g]
        if len(places) == 1:
            return True
        if len(places) == 2:
            i, j = places
            m = sum(r[i+1:j])//(3-g)
            n = sum(r[j+1:] + r[:i])//(3-g)
            if r[i] == r[j] and abs(m-n) <= 2:
                return True
            if r[i] != r[j] and min(abs(m), abs(n)) == 1:
                return True
    for g in (1, 2):
        for h in (3-g, g-3):
            smaller = _reduce(s for c in r for s in (
                (g, h) if c == g else (-h, -g) if c == -g else (c,)))
            if len(smaller) < len(r) and _domain(smaller):
                return True
    return False


def _forced_cancellation(parents, first, n):
    # A pure cycle makes the generator 1 in a TF completion. All its
    # edges, even those outside the cycle, then equate selected potentials.
    group = list(range(n))
    for target, source in enumerate(parents, first):
        u, v = group[target], group[source]
        if u != v:
            group = [v if a == u else a for a in group]
    odd = set()
    for v in group:
        odd.symmetric_difference_update((v,))
    return len(odd)


@lru_cache(maxsize=32768)
def _relations(cycles):
    # Every directed internal cycle reads a positive word in x,y. If one
    # recognized shape forces <x,y> to have a character unless trivial,
    # independent exponent rows force both generators to be trivial.
    shape = any(map(_domain, cycles))
    if shape:
        r = cycles[0]
        if any(w.count(1)*len(r) != r.count(1)*len(w) for w in cycles[1:]):
            return True, True
    return False, shape


def _components(a, n, x, y):
    # BFS records literal root-to-vertex words for the later loop test.
    adj = [[] for _ in range(n)]
    for v, u in enumerate(x+y):
        letter = 1 if v < a else 2
        adj[u].append((v, letter))
        adj[v].append((u, -letter))
    labels = [-1]*n
    paths = [()]*n
    count = 0
    for start in range(n):
        if labels[start] >= 0:
            continue
        labels[start] = count
        todo = [start]
        for u in todo:
            for v, letter in adj[u]:
                if labels[v] < 0:
                    labels[v] = count
                    paths[v] = paths[u]+(letter,)
                    todo.append(v)
        count += 1
    return labels, paths, count


def _bridge_counts(p, x, y, cycles, shape, left, right):
    # A connected assignment on m components needs m-1 cross edges. When
    # b=m we can count those with exactly one internal edge separately.
    m = p.c + len(cycles)
    if not ((shape and p.b == m-1) or p.b == m):
        return 0
    labels, paths, count = _components(p.a, p.selected, x, y)
    if m != count:
        raise ValueError('Selected component count differs from the orbit key')
    slots = [(0, 0)]*m
    for u in left:
        i = labels[u]
        slots[i] = slots[i][0]+1, slots[i][1]
    for v in right:
        i = labels[v]
        slots[i] = slots[i][0], slots[i][1]+1
    if p.b == m-1:
        return _trees(tuple(sorted(slots)))
    accepted = [0]*m
    for u in left:
        i = labels[u]
        for v in right:
            if u != v and labels[v] == i and (shape or _domain(
                    paths[u]+(1, -2)+tuple(-q for q in reversed(paths[v])))):
                accepted[i] += 1
    total = 0
    for i, number in enumerate(accepted):
        if number:
            remaining = slots.copy()
            remaining[i] = slots[i][0]-1, slots[i][1]-1
            total += number*_trees(tuple(sorted(remaining)))
    return total


def partition(p, x, y, key):
    """Return disjoint excluded attachment counts: entire chart, cycles, bridges."""
    n, b = p.selected, p.b
    cycles = tuple(tuple(letter+1 for letter, _ in cycle) for cycle in key[1])
    trivial, shape = _relations(cycles)
    if n+10 < 16 or trivial:
        return p.attachments, 0, 0
    for letter, parents, start in ((1, x, 0), (2, y, p.a)):
        if any(word.count(letter) == len(word) for word in cycles):
            # After x=1 or y=1, D has at most four terms. If exactly four,
            # Nielsen–Soelberg requires a partner of size >=14, else the
            # even support is zero or a regular binomial. Not a blanket ban.
            if n < 14 or _forced_cancellation(parents, start, n) < 14:
                return p.attachments, 0, 0
    left = set(range(n)).difference(x)
    right = set(range(n)).difference(y)
    allowed = acyclic(len(left), len(right), len(left & right), b)
    bridges = _bridge_counts(p, x, y, cycles, shape, left, right)
    if not 0 <= bridges <= allowed:
        raise ValueError('Inconsistent connected attachment count')
    return 0, p.attachments-allowed, bridges


def skipped(p, x, y, xs, ys):
    """Pointwise counterpart of the cycle/bridge partition, not a heuristic."""
    nxt = dict(zip(xs, ys))
    for start in xs:
        end = start
        while end in nxt:
            end = nxt[end]
            if end == start:
                return True
    labels, paths, m = _components(p.a, p.selected, x, y)
    if p.b not in (m-1, m):
        return False
    roots = list(range(m))
    internal = []
    for u, v in zip(xs, ys):
        i, j = labels[u], labels[v]
        if i == j:
            internal.append((u, v))
        elif roots[i] != roots[j]:
            f, t = roots[i], roots[j]
            roots = [t if r == f else r for r in roots]
    if len(set(roots)) != 1 or len(internal) != p.b-m+1:
        return False
    # Read directed cycles in positive orientation, using the same rotation
    # convention as the symbolic criterion (a different screen could overlap).
    from .selected_verify import chart_key
    key = chart_key(p.a, p.c, x, y)
    if any(_domain(tuple(label+1 for label, _ in cycle)) for cycle in key[1]):
        return True
    if not internal:
        return False
    u, v = internal[0]
    return _domain(paths[u]+(1, -2)+tuple(-q for q in reversed(paths[v])))


@lru_cache(maxsize=65536)
def _trees_by_g(nodes):
    """Spanning trees partitioned by remaining untouched (1,1) slot vertices."""
    if len(nodes) == 1:
        return ((nodes[0][2], 1),)
    acc = Counter()
    m = len(nodes)
    for i, (xi, yi, qi) in enumerate(nodes):
        for j in range(i):
            xj, yj, qj = nodes[j]
            w0 = (xi-qi)*(yj-qj) + (xj-qj)*(yi-qi)
            w1 = qi*(yj-qj) + (xi-qi)*qj + qj*(yi-qi) + (xj-qj)*qi
            w2 = 2*qi*qj
            if not (w0 or w1 or w2):
                continue
            rest = nodes[:j] + nodes[j+1:i] + nodes[i+1:]
            for dq, w in ((0, w0), (1, w1), (2, w2)):
                if w:
                    merged = (xi+xj-1, yi+yj-1, qi+qj-dq)
                    for g, c in _trees_by_g(tuple(sorted((*rest, merged)))):
                        acc[g] += w*c
    result = []
    for g, c in sorted(acc.items()):
        trees, remainder = divmod(c, m-1)
        if remainder:
            raise ValueError('Inconsistent distinguished-edge count by g')
        result.append((g, trees))
    return tuple(result)


@lru_cache(maxsize=4096)
def _acyclic_by_g(m_all, s, b, e):
    lim = min(e, s)
    moments = [comb(s, i)*acyclic(m_all-i, m_all-i, s-i, b) for i in range(lim+1)]
    return tuple(
        sum(((-1)**(i-g))*comb(i, g)*moments[i] for i in range(g, lim+1)) if g <= lim else 0
        for g in range(e+1)
    )


def open_by_g(p, x, y, key):
    """Count E015-surviving attachments partitioned by g = |x_0 & y_6|."""
    e = p.inventory[0]
    rejected, cyc, joins = partition(p, x, y, key)
    if rejected == p.attachments:
        return (0,)*(e+1)
    n, b = p.selected, p.b
    left = set(range(n)).difference(x)
    right = set(range(n)).difference(y)
    both = left & right
    res = list(_acyclic_by_g(len(left), len(both), b, e))
    if sum(res) != p.attachments-cyc:
        raise ValueError('Inconsistent acyclic partition by g')
    if not joins:
        return tuple(res)
    cycles = tuple(tuple(letter+1 for letter, _ in cycle) for cycle in key[1])
    _, shape = _relations(cycles)
    m = p.c+len(cycles)
    labels, paths, count = _components(p.a, n, x, y)
    if m != count:
        raise ValueError('Selected component count differs from the orbit key')
    nodes = [[0, 0, 0] for _ in range(m)]
    for u in left:
        nodes[labels[u]][0] += 1
    for v in right:
        nodes[labels[v]][1] += 1
    for w in both:
        nodes[labels[w]][2] += 1
    nodes = [tuple(t) for t in nodes]
    if b == m-1:
        for g, c in _trees_by_g(tuple(sorted(nodes))):
            res[g] -= c
    else:
        accepted = Counter()
        for u in left:
            i = labels[u]
            for v in right:
                if u != v and labels[v] == i and (shape or _domain(
                        paths[u]+(1, -2)+tuple(-q for q in reversed(paths[v])))):
                    accepted[i, (u in both)+(v in both)] += 1
        for (i, dq), num in accepted.items():
            rem = nodes.copy()
            rem[i] = (rem[i][0]-1, rem[i][1]-1, rem[i][2]-dq)
            for g, c in _trees_by_g(tuple(sorted(rem))):
                res[g] -= num*c
    if any(v < 0 for v in res) or sum(res) != p.attachments-rejected-cyc-joins:
        raise ValueError('Inconsistent E015 remainder by g')
    return tuple(res)
