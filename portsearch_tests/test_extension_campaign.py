from hashlib import sha256
import gzip
import json
from pathlib import Path
import shutil
import struct
import tempfile
import unittest

from portsearch import extension_campaign as ec
from portsearch import skeleton_campaign as sc


# Final canonical chart, orbit size 36. On this first attachment, x and y
# both take 3 to 6. Eliminate x using that relator, then check x=y.
_XY = bytes((9, 10, 11, 15, 16, 17, 3, 4, 5, 3, 4, 5, 15, 16, 17, 9, 10, 11))
_CLOSE = b'\x0b\x00\x00\x05'
_W = bytes((0, 1, 2, 18, 19, 20))
_UNIT = 36 * 6**4 * 241920


class ExtensionCampaignTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.state = Path(tmp.name)
        self.queue = self.state / 'queue'
        self.queue.mkdir()
        self.directory = self.state / 'stages' / '0780'
        self.directory.mkdir(parents=True)
        self.manifest = {'schema': 'portsearch-k3-xyw-frontier-v1', 'shards': {}}
        for i in range(0, 785, 5):
            name = f'{i:04}.bin'
            (self.queue / name).touch()
            self.manifest['shards'][name] = {'sha256': sha256().hexdigest(), 'tasks': 0, 'open_named': 0}
        self._tasks(_XY + b'\0', 1, 40320 * _UNIT)

    def _tasks(self, data, tasks, mass):
        (self.queue / '0780.bin').write_bytes(data)
        self.manifest['shards']['0780.bin'] = {'sha256': sha256(data).hexdigest(),
                                             'tasks': tasks, 'open_named': mass}
        self.manifest['open_named'] = mass
        (self.state / 'queue.json').write_text(json.dumps(self.manifest))

    def _stage(self, n, proof, opened):
        (self.directory / f'{n:03}.gz').write_bytes(gzip.compress(proof))
        (self.directory / f'{n:03}.open.gz').write_bytes(gzip.compress(opened))

    def _extend(self):
        return ec.run(self.state, depth=0, start=775, stop=785, workers=2)

    def _replay(self, fresh):
        # Exercise the read-only join on a small exact queue, without having
        # to reconstruct the 1,884,000-case source partition in every test.
        return ec._campaign(self.state, self.manifest, 2, regenerated=fresh, start=775)

    def test_partial_w_list_z_split_and_resume(self):
        second = bytes((1, 0, 2, 18, 19, 20))
        self._tasks(_XY + b'\x01\x02\0' + _W + second, 1, 2 * _UNIT)
        # z target 12 cannot use source 12. Discard its first open child in
        # round two. With 0 -> 12 fixed, 8!*(1-2/8) tails remain in that child.
        leaves = [_XY + _W + b'\xff'*3 + bytes([s]) + b'\xff'*5
                  for s in (0, 1, 2, 9, 10, 11, 13, 14)]
        self._stage(0, b'\x02\x0c' + b'\0'*8 + _CLOSE, b''.join(leaves))
        self._stage(1, _CLOSE + b'\0'*7, b''.join(leaves[1:]))
        fresh = shutil.copytree(self.queue, self.state / 'fresh')
        replay = self._replay(fresh)
        self.assertEqual(replay['open_named'], (241920-30240) * 36 * 6**4)
        self.assertEqual(replay['open_records'], 7)
        self.assertEqual(replay['shards']['0780']['stages'][0]['open_named'], _UNIT)
        result = self._extend()
        self.assertEqual(result['written'], 1)
        self.assertEqual(result['producer']['roots'], 7)
        self.assertEqual(result['shards']['0780']['stages'][2]['input_named'], replay['open_named'])
        self.assertEqual(result['sha256'], self._replay(fresh)['sha256'])
        self.assertFalse((self.directory / '003.gz').exists())

    def test_whole_split_weights_and_stale_open_permutation(self):
        leaves = [_XY + bytes([s]) + b'\xff'*14 for s in (0, 1, 2, 15, 16, 17, 18, 19, 20)]
        self._stage(0, b'\x01\x06' + b'\0'*9, b''.join(leaves))
        self._stage(1, _CLOSE + b'\0'*8, b''.join(leaves[1:]))
        fresh = shutil.copytree(self.queue, self.state / 'fresh')
        # Fixing 0 -> 6 leaves P(8,5)*(1-3/8) = 4,200 choices.
        self.assertEqual(self._replay(fresh)['open_named'], (40320-4200) * _UNIT)
        leaves[1], leaves[2] = leaves[2], leaves[1]
        (self.directory / '000.open.gz').write_bytes(gzip.compress(b''.join(leaves)))
        with self.assertRaises(ValueError):
            self._extend()
        self.assertFalse((self.directory / '002.gz').exists())

    def test_queue_binding_and_unstarted_mass(self):
        fresh = shutil.copytree(self.queue, self.state / 'fresh')
        result = self._replay(fresh)
        self.assertEqual((result['open_records'], result['open_named']), (1, 40320*_UNIT))
        changed = _XY[:9] + bytes((4, 5, 3)) + _XY[12:] + b'\0'
        (self.queue / '0780.bin').write_bytes(changed)
        with self.assertRaises(ValueError):
            self._extend()
        # A self-consistent replacement manifest is not evidence for E012.
        self._tasks(changed, 1, 40320*_UNIT)
        with self.assertRaises(ValueError):
            self._replay(fresh)
        (self.queue / '0000.bin').unlink()
        with self.assertRaises(ValueError):
            self._extend()

    def test_different_chart_weights_and_queue_publication(self):
        rows = ec._charts()[780:]
        other = next(row for row in rows if row[2] != 36)
        graph = bytes(sc._inputs([other])[:18])
        self._tasks(graph + b'\x01\x01\0' + _W + _XY + b'\0', 2,
                    other[2] * 6**4 * 241920 + 40320 * _UNIT)
        fresh = shutil.copytree(self.queue, self.state / 'fresh')
        self._stage(0, b'\0' + _CLOSE, graph + _W + b'\xff'*9)
        self.assertEqual(self._replay(fresh)['open_named'], other[2] * 6**4 * 241920)
        # Interrupted publication: an OPEN file alone cannot close a task.
        (self.directory / '000.gz').unlink()
        (self.directory / '000.open.gz').write_bytes(b'')
        self.assertEqual(self._replay(fresh)['open_named'], self.manifest['open_named'])
        result = self._extend()
        self.assertEqual(result['producer']['roots'], 2)
        self.assertEqual(self._replay(fresh)['sha256'], result['sha256'])

    def test_invalid_stages_cannot_be_extended(self):
        opened = _XY + b'\xff'*15
        for proof in (b'', b'\0\0', b'\x01\x06\0', b'\x05'):
            self._stage(0, proof, opened)
            with self.subTest(proof=proof), self.assertRaises(ValueError):
                self._extend()
        for suffix in ('.gz', '.open.gz'):
            self._stage(0, b'\0', opened)
            path = self.directory / ('000' + suffix)
            path.write_bytes(path.read_bytes()[:-1])
            with self.subTest(suffix=suffix), self.assertRaises(ValueError):
                self._extend()
        self._stage(0, _CLOSE, b'')
        self.assertEqual(self._extend()['written'], 0)
        (self.directory / '000.open.gz').write_bytes(b'')
        with self.assertRaises(ValueError):
            self._extend()
        self._stage(0, _CLOSE, b'')
        self._stage(2, b'\0', opened)
        with self.assertRaises(ValueError):
            self._extend()
        self._stage(1, b'\0', opened)
        with self.assertRaises(ValueError):
            self._extend()

    def test_no_overlapping_tasks_or_inflated_counts(self):
        self._tasks((_XY + b'\0') * 2, 2, 80640 * _UNIT)
        with self.assertRaises(ValueError):
            self._extend()
        counts, opened = self.state / 'counts', self.state / 'opened'
        opened.write_bytes(_XY + b'\xff'*15)
        for data in (b'', struct.pack('<Q', 4), struct.pack('<QQ', 2, 0), struct.pack('<Q', 0)):
            counts.write_bytes(data)
            with self.subTest(data=data), self.assertRaises(ValueError):
                ec._tally([(1296, 3)], counts, 3*1296, opened)

    def test_invalid_budget_or_empty_shard_selection(self):
        for options in ({'work': -1}, {'workers': False}, {'start': 1, 'stop': 5}, {'order': 10}):
            with self.subTest(options=options), self.assertRaises(ValueError):
                ec.run(self.state, depth=0, **options)

    def test_shared_readers_exclude_writers(self):
        with sc._lock(self.state, True):
            with self.assertRaises(BlockingIOError):
                self._extend()
            # Missing E012 proofs fail instead of accepting queue.json alone.
            with self.assertRaises(ValueError):
                ec.audit(self.state, base=self.state)

    def test_table_proof_cannot_change_goal_or_reuse_an_eliminated_letter(self):
        # Real residual after all w edges. The recorded definitions and
        # relator scans close a cycle for x. No equation mentions z yet.
        source = self.state / 'source'
        source.write_bytes(bytes.fromhex(
            '030a110405090b0f100f09040a03050b1011141002131101' + 'ff'*9))
        proof = bytes.fromhex(
            '0b07080b03040602000201020204032503040003000402250204010501020324'
            '0305020503020a240a020d240d020403072c0703040405021222122213020522'
            '050305041125112d1103095a09040603182c18261948194a0300000001')
        cert, counts, opened = (self.state / name for name in ('proof', 'counts', 'opened'))
        checker = ec._build_native('extension_check', 'extension-check')

        def replay(data):
            cert.write_bytes(data)
            with cert.open('rb') as stream:
                ec._native([checker, source, opened, 'resume'], counts, stream)
            return struct.unpack('<Q', counts.read_bytes())[0]

        self.assertEqual(replay(b'\0'), 241920)
        self.assertEqual(replay(proof), 0)
        for bad in (proof[:-3] + b'\x03\0\x01',       # z is unconstrained
                    proof[:3] + b'\x0c\x08\0' + proof[3:],
                    proof[:7] + b'\x02\x01' + proof[9:],  # unknown table row
                    proof[:-1], proof[:-1] + b'\0'):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                replay(bad)

    def test_scheduled_resume_does_not_consume_a_closed_shard(self):
        self._stage(0, b'\0', _XY + b'\xff'*15)
        worker = ec._build_native('extension_search', 'extension-search')
        schedule = [(worker, '0', '2', '0', '0', '0')]*3
        result = ec._campaign(self.state, self.manifest, 1, start=780, plan=True, search=schedule)
        self.assertEqual(result['open_named'], 0)
        self.assertEqual(result['written'], 1)
        replay = ec._campaign(self.state, self.manifest, 1, start=780, plan=True, search=schedule)
        self.assertEqual(replay['written'], 0)
        self.assertEqual(replay['sha256'], result['sha256'])
