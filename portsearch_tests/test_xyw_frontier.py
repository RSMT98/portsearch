from itertools import permutations
from pathlib import Path
import struct
import tempfile
import unittest

from portsearch import skeleton_campaign as sc
from portsearch import xyw_frontier as frontier
from portsearch.skeleton import charts


# Both three-cycles through type 2 give (xy^-1)^3, hence x=y under TF.
# Opcode 4 may close any branch. Deliberately leave different prefixes open
# in the base and the refinement, including short leaves with cyclic extensions.
def _graph(ys):
    return bytes((9, 10, 11, 15, 16, 17, 3, 4, 5, *ys, 15, 16, 17, 9, 10, 11))


_FIRST = _graph((4, 5, 3))
_LAST = _graph((5, 3, 4))
_CLOSED = _graph((3, 4, 5))


def _partial(source):
    # Literal permutation reference. Follow the forward graph, not the
    # decoder's incoming paths or the checker's contraction count.
    raw = bytearray()
    others = [v for v in (0, 1, 2, 15, 16, 17, 18, 19, 20) if v != source]
    for tail in permutations(others, 5):
        w = (source, *tail)
        edges = dict(zip(w, (6, 7, 8, 15, 16, 17)))
        for start in (15, 16, 17):
            v = start
            for _ in range(3):
                v = edges.get(v)
            if v in (15, 16, 17):
                break
        else:
            raw.extend(w)
    return struct.pack('<BH', 1, len(raw)//6) + raw


class FrontierTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.checker, cls.decoder = frontier._tools()

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.state = Path(directory.name)

    def test_exact_order_and_replacement_of_whole_only(self):
        rows = [r for r in charts(3) if not (sc._cycle(r[0], 3) or sc._cycle(r[1], 9))][-5:]
        graphs = sc._inputs(rows)
        base, replacement, expected = bytearray(), bytearray(), bytearray()
        # Explicit splits through target 16 include open cyclic prefixes.
        subtree = b'\0'
        for children in (5, 6, 7, 8):
            subtree = b'\x02' + children * subtree
        for i in range(0, len(graphs), 18):
            graph = graphs[i:i+18]
            if graph == _FIRST:
                base.extend(graph + b'\x02' + subtree + 8*b'\x04')
                expected.extend(graph + _partial(0))
                continue
            base.extend(graph + b'\0')
            if graph == _LAST:
                replacement.extend(graph + b'\x02' + 8*b'\x04' + b'\0')
                expected.extend(graph + _partial(20))
            elif graph == _CLOSED:
                replacement.extend(graph + b'\x04')
            else:
                replacement.extend(graph + b'\0')
                expected.extend(graph + b'\0')
        self.assertIn(_FIRST, expected)
        self.assertIn(_LAST, expected)
        self.assertNotIn(_CLOSED, expected)
        sc._publish(self.state/'xyw-v1-0780.gz', 6, base)
        sc._publish(self.state/'singleton-v3-0780.gz', 6, replacement, sc._SINGLETON)
        self.assertEqual(frontier.shard(self.state, 780), expected)

    def test_invalid_source_and_scope_rejected(self):
        rows = [((15, 16, 17), (15, 16, 17), 36)]
        graphs = sc._inputs(rows)
        proof = b''.join(graphs[i:i+18] + b'\0' for i in range(0, len(graphs), 18))
        sc._publish(self.state/'xyw-v1-0000.gz', 6, proof)
        path = self.state/'singleton-v3-0000.gz'
        for depth, data in [(6, None), (6, b''), (5, proof), (6, proof[19:] + proof[:19]),
                            (6, proof[:-1] + b'\x09'), (6, proof[:-19])]:
            if data is not None:
                sc._publish(path, depth, data, sc._SINGLETON)
            with self.subTest(depth=depth, size=data and len(data)), self.assertRaises(ValueError):
                frontier._extract(self.state, 0, rows, self.checker, self.decoder)

    def test_decoder_must_match_each_checked_record_not_just_total(self):
        report = sc._run([self.checker], _FIRST + b'\0' + _LAST + b'\x04')
        swapped = _FIRST + b'\x04' + _LAST + b'\0'
        with self.assertRaises(ValueError):
            list(frontier._records([self.decoder], swapped, report))
        for tree in (b'\x09', b'\x02\0', b'\x01\x01\0', b'\x08\0'):
            with self.subTest(tree=tree), self.assertRaises(ValueError):
                sc._run([self.decoder], _FIRST + tree)

    def test_bad_block_boundaries(self):
        for start in (False, -5, 1, 780.0, 785):
            with self.subTest(start=start), self.assertRaises(ValueError):
                frontier.shard(self.state, start)
