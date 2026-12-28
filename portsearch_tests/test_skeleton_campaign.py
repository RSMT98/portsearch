import itertools
from math import factorial
from pathlib import Path
import struct
import tempfile
import unittest

from portsearch.skeleton_campaign import _audit, _inputs, _run, campaign
from portsearch.support import _build_native


class SkeletonCampaignTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.check = _build_native('skeleton_check', 'xyw-check')
        cls.search = _build_native('skeleton_search', 'xyw-search')
        cls.row = ((15, 16, 17), (15, 16, 17), 36)
        cls.data = _inputs([cls.row])

    def test_exact_unvisited_mass_and_replay(self):
        with tempfile.TemporaryDirectory() as name:
            state = Path(name)
            empty = campaign(state, depth=0, limit=0)
            self.assertEqual(empty['open_named'], (factorial(9)*2//3)**4)
            result = campaign(state, depth=0, limit=1)
            self.assertLess(result['open_named'], empty['open_named'])
            self.assertGreater(result['open_named'], 0)
            replay = campaign(state)
            self.assertEqual(replay['open_named'], result['open_named'])
            self.assertEqual(result['raw_named'], result['checked_excluded'] + result['open_named'])
            shard, = state.glob('*.gz')
            shard.write_bytes(shard.read_bytes()[:-1])
            with self.assertRaises(ValueError):
                campaign(state)

    def test_chart_binding_and_corrupt_rejection(self):
        proof = _run([self.search, '2'], self.data)
        _audit(self.check, [self.row], proof)
        with self.assertRaises(ValueError):
            _audit(self.check, [self.row], proof[:-1])
        with self.assertRaises(ValueError):
            _audit(self.check, [((9, 10, 11), self.row[1], 1)], proof)
        for record in (self.data[:18] + b'\x03', self.data[:18] + b'\x01\x01\xff\0\0\0\x01',
                       bytes([3])*18 + b'\0', self.data[:18] + b'\x02\0'):
            with self.subTest(record=record), self.assertRaises(ValueError):
                _run([self.check], record)

    def test_acyclic_prefix_count_matches_literal_permutations(self):
        # Join the three selected stars via type-2 paths, using a connected
        # graph so w splits are licensed independent of any algebra terminal.
        graph = bytes([9, 10, 11, 15, 16, 17, 3, 4, 5,
                       4, 5, 3, 15, 16, 17, 9, 10, 11])
        sources = (0, 1, 2, 15, 16, 17, 18, 19, 20)
        targets = (6, 7, 8, 15, 16, 17)
        def tree(n):
            return b'\0' if n == 4 else b'\x02' + tree(n+1)*(9-n)
        result = _run([self.check], graph + tree(0))
        def acyclic(order):
            edges = dict(zip(order, targets))
            for v in (15, 16, 17):
                seen = set()
                while v in edges:
                    if v in seen:
                        return False
                    seen.add(v)
                    v = edges[v]
            return True
        expected = sum(map(acyclic, itertools.permutations(sources, 6)))
        self.assertEqual(struct.unpack_from('<I', result, 18)[0], expected)

    def test_refinement_cannot_borrow_a_character_or_a_case(self):
        from portsearch.skeleton_campaign import _refinement
        # Two x/y components. Both component cycles yield the same xy^-1
        # relator, so a rank-two character obstruction would be invalid.
        graph = bytes([9, 10, 11, 15, 16, 17, 3, 4, 5,
                       4, 3, 5, 15, 16, 17, 9, 10, 11])
        with self.assertRaises(ValueError):
            _run([self.check, 'refine'], graph + b'\x06\x00')
        with self.assertRaises(ValueError):
            _refinement(self.check, graph + b'\0', self.data[:18], [36])
        with self.assertRaises(ValueError):
            _refinement(self.check, b'', graph, [36])
        self.assertEqual(_refinement(self.check, graph + b'\0', graph, [36]), (0, 0))

    def test_z_scope_cannot_change_fixed_matching(self):
        from portsearch.skeleton_campaign import z_tail
        sources = (3, 11, 17, 4, 5, 9, 10, 15, 16, 3, 9, 11, 5, 4, 10, 15, 16, 17,
                   1, 15, 16, 18, 19, 20, 0, 2, 17)
        targets = (*range(9), 6, 7, 8, 9, 10, 11, 18, 19, 20, 6, 7, 8, 15, 16, 17, 12, 13, 14)
        edges = [[(0, 1, 6)[i//9], u, v] for i, (u, v) in enumerate(zip(sources, targets))]
        graph = {'k': 3, 'types': [i//3 for i in range(21)], 'edges': edges}
        with tempfile.TemporaryDirectory() as name:
            path = Path(name)/'proof.gz'
            result = z_tail(graph, path)
            self.assertGreater(result['checked_excluded'], 0)
            self.assertEqual(z_tail(graph, path, audit=True), result)
            edges[-1][1], edges[-2][1] = edges[-2][1], edges[-1][1]
            with self.assertRaises(ValueError):
                z_tail(graph, path, audit=True)
            edges[-1] = [2, 0, 3]
            with self.assertRaises(ValueError):
                z_tail(graph, path, audit=True)

    def test_singleton_forces_a_shared_coset_only_in_new_contract(self):
        # 17 is the only selected vertex in its x/y component. The other
        # component gives a commutator. Both conditions are necessary here.
        xy = bytes([15, 16, 17, 4, 5, 9, 3, 10, 11, 16, 3, 5, 15, 4, 9, 10, 11, 17])
        proof = xy + b'\x08\x00'
        self.assertEqual(_run([self.check, 'singleton'], proof), xy + bytes(4))
        with self.assertRaises(ValueError):
            _run([self.check, 'refine'], proof)
        with self.assertRaises(ValueError):
            _run([self.check, 'singleton'], self.data[:18] + b'\x08\x00')
