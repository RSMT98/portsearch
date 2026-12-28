"""Literal selected + type-2 graph controls for both mixed ledgers."""

from collections import Counter
from itertools import combinations, permutations
import unittest

from portsearch.mixed import Mixed
from portsearch.selected_regions import Profile, _domain, partition
from portsearch.selected_verify import chart_key, check


def _forest(n, edges):
    # Add physical edges in order. A chord reads the unique return path in
    # the current forest, not a word assembled from contracted block slots.
    tree = [[] for _ in range(n)]

    def walk(start):
        todo = [(start, -1, ())]
        for u, parent, path in todo:
            yield u, path
            for v, letter in tree[u]:
                if v != parent:
                    todo.append((v, u, path + (letter,)))

    words = []
    for u, v, letter in edges:
        for end, path in walk(v):
            if end == u:
                words.append((letter,) + path)
                break
        else:
            tree[u].append((v, letter))
            tree[v].append((u, -letter))

    unseen = set(range(n))
    components = []
    while unseen:
        group = {u for u, _ in walk(unseen.pop())}
        unseen.difference_update(group)
        components.append(group)
    return components, words


def _classify(p, x, y, base, initial, xs, ys):
    # Strip paths from the partial injection. Only directed cycles remain.
    pairs = dict(zip(xs, ys))
    for u in set(xs).difference(ys):
        while u in pairs:
            u = pairs.pop(u)
    if pairs:
        return 'directed'

    n = p.selected
    edges = base.copy()
    for target, (u, v) in enumerate(zip(xs, ys), n):
        edges.extend(((u, target, 1), (v, target, 2)))
    groups, words = _forest(n + p.b, edges)
    # E015's independent Python word recognizer, applied to literal chords.
    if not any(map(_domain, words)):
        return 'no_domain'
    if len(groups) == 1:
        inside = sum(any(u in group and v in group for group in initial)
                     for u, v in zip(xs, ys))
        if inside <= 1 and p.b - inside == len(initial) - 1:
            return 'tree_or_loop'
        return 'connected'

    rows = [(w.count(1) - w.count(-1), w.count(2) - w.count(-2)) for w in words]
    if any(a*d != b*c for (a, b), (c, d) in combinations(rows, 2)):
        return 'rank_two'
    if len(groups) != 2:
        return 'many'

    # Actually name the w ports: unpaired x and y slots give types 0 and 6,
    # and type 5 occurs on BOTH sides. No contracted charge formula here.
    roots = set(range(2*p.a, n))
    sources = (set(range(n)).difference(x, xs), roots, set(range(n)).difference(y, ys))
    targets = roots.union(range(n, n + p.b))
    total = sum(map(len, sources))
    largest = max(sum(len(group & ports) for ports in (*sources, targets)) for group in groups)
    if largest > total:
        return 'two_cosets'
    return 'equal' if largest == total else 'below'


class BlockAlgebraTests(unittest.TestCase):
    def test_whole_chart_precedes_mixed_census(self):
        # These are not active charts. Neither mixed engine should be asked
        # to subtract its own region from one of these a second time.
        for p, x, y in (
            (Profile(1, 2, 3), (2,), (3,)),                 # support sum
            (Profile(2, 2, 3), (0, 4), (4, 5)),           # x = 1
            (Profile(3, 3, 3), (3, 4, 1), (0, 2, 6)),     # xy and xxy
        ):
            self.assertEqual(partition(p, x, y, chart_key(p.a, p.c, x, y)),
                             (p.attachments, 0, 0))

    def _compare(self, p, charts):
        packet = bytearray()
        labels = []
        for x, y, weight in charts:
            key = check(p.a, p.c, x, y, weight)
            cuts = partition(p, x, y, key)
            self.assertLess(sum(cuts), p.attachments)
            base = [(u, i, 1 if i < p.a else 2) for i, u in enumerate(x + y)]
            initial, _ = _forest(p.selected, base)
            left = sorted(set(range(p.selected)).difference(x))
            right = sorted(set(range(p.selected)).difference(y))
            row = []
            for xs in combinations(left, p.b):
                for ys in permutations(right, p.b):
                    packet.extend(x + y + xs + ys)
                    row.append(_classify(p, x, y, base, initial, xs, ys))
            self.assertEqual(cuts, (0, row.count('directed'), row.count('tree_or_loop')))
            labels.append(row)

        old = {'connected', 'rank_two'}
        for enabled, accepted in ((False, old), (True, old | {'two_cosets'})):
            engine = Mixed(p, p.b, 1, version=2 if enabled else 1)
            expected = [bytes(label in accepted for label in row) for row in labels]
            self.assertEqual(engine.counts(charts), list(map(sum, expected)), (p, enabled))
            self.assertEqual(engine.membership(packet), b''.join(expected), (p, enabled))
        accepted = old | {'two_cosets'}
        if p.a == p.b == p.c:
            accepted.update(('below', 'equal'))
        engine = Mixed(p, p.b, 1, version=3)
        expected = [bytes(label in accepted for label in row) for row in labels]
        self.assertEqual(engine.counts(charts), list(map(sum, expected)))
        self.assertEqual(engine.membership(packet), b''.join(expected))
        return Counter(label for row in labels for label in row)

    def test_two_components_after_bridges_only(self):
        # One initial xy relation and four components. Ending with two
        # components uses BOTH pairs as bridges, no cyclic block at all.
        counts = self._compare(Profile(2, 2, 3), [((2, 4), (0, 5), 24)])
        for label in ('two_cosets', 'equal', 'below', 'directed'):
            self.assertGreater(counts[label], 0, label)

    def test_mixed_relations_and_strict_charge(self):
        # Initially a forest. With two attachments, any ambiguity in edge
        # order is just a reversal of the unique cross-component cycle.
        counts = self._compare(Profile(2, 2, 3), [((4, 5), (4, 2), 24)])
        for label in ('two_cosets', 'equal', 'no_domain'):
            self.assertGreater(counts[label], 0, label)

    def test_connected_cycle_and_recognized_initial_relations(self):
        # First chart: one rooted chain and two isolated roots. Connected
        # completions are unicyclic. Even when disconnected, an isolated
        # root admits at most two incident pairs, so there is no choice of
        # three parallel edges for a cycle basis. In the other charts the
        # initial xy already certifies domain, and exponent rank is invariant.
        counts = self._compare(Profile(2, 3, 3), [
            ((4, 0), (1, 2), 12),
            ((2, 4), (0, 4), 12),
            ((2, 4), (0, 5), 24),
        ])
        for label in ('connected', 'rank_two', 'tree_or_loop', 'two_cosets'):
            self.assertGreater(counts[label], 0, label)
        uniform = self._compare(Profile(3, 3, 3), [((3, 6, 7), (0, 6, 7), 108)])
        self.assertGreater(uniform['two_cosets'], 0)
