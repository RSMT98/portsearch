import gzip
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from itertools import combinations, permutations
import json
from math import factorial
import os
from pathlib import Path
import tempfile
import sys
import unittest
from unittest.mock import patch

from portsearch.cli import main
from portsearch.selected_campaign import Frontier, Layout, _checker, _indices, _native, campaign
from portsearch.selected_regions import Profile


class SelectedCampaignTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.state = self.dir/'state'

    def test_attachment_rank_bijections(self):
        for n in range(6):
            for k in range(n+1):
                for ordered, method in ((False, combinations), (True, permutations)):
                    for i, choice in enumerate(method(range(n), k)):
                        self.assertEqual(_indices(n, k, i, ordered), choice)

    def invoke(self, k, *options):
        with redirect_stdout(StringIO()) as out:
            self.assertEqual(main(['solve', '--k', str(k), '--state', str(self.state), *options]), 0)
        return json.loads(out.getvalue())

    def test_cli_one_button_and_resume_after_zero_budget(self):
        for manual in (False, True):
            with self.subTest(manual=manual):
                self.state = self.dir / str(manual)
                if manual:
                    empty = self.invoke(1, '--charts', '0', '--attachments', '0')
                    self.assertEqual(empty['charts'], 0)
                    self.assertEqual(empty['status'], 'CHECKED_PARTIAL')
                    self.assertEqual(self.invoke(1, '--audit-only')['charts'], 0)
                solved = self.invoke(1)
                self.assertEqual(solved['backend'], 'selected')
                self.assertEqual(solved['checked_excluded'], factorial(3)**4)
                self.assertEqual(solved['open_named'], 0)
                self.assertEqual(self.invoke(1, '--audit-only')['open_named'], 0)
                self.assertNotIn('stop_reason', solved)

    def test_automatic_catalogue_budget_resumes_one_fragment_at_a_time(self):
        with patch('portsearch.selected_campaign._AUTO_CHARTS', 3), \
                patch('portsearch.selected_campaign._AUTO_BATCH', 4):
            for charts in (3, 6):
                result = self.invoke(5, '--workers', '1')
                self.assertEqual(result['charts'], charts)
                self.assertEqual(result['new_charts'], 3)
                self.assertEqual(result['status'], 'CHECKED_PARTIAL')
                self.assertEqual(result['stop_reason'], 'automatic_chart_budget')
                self.assertGreater(result['unseen_patterns'], 0)
                self.assertEqual(self.invoke(5, '--audit-only')['exclusions'], result['exclusions'])

    def test_automatic_preflight_rejects_aggregate_stage_bytes_before_writing(self):
        self.invoke(5, '--charts', '0', '--attachments', '0')
        for i in range(2):
            with (self.state / f'stage-{i:08}.gz').open('wb') as stage:
                stage.truncate(128*1024**2 + i)
        before = {p.name: p.stat().st_mtime_ns for p in self.state.iterdir()}
        with redirect_stderr(StringIO()) as err:
            self.assertEqual(main(['solve', '--k', '5', '--state', str(self.state)]), 2)
        self.assertIn('256 MiB', err.getvalue())
        self.assertIn('--attachments', err.getvalue())
        self.assertIn('--audit-only', err.getvalue())
        self.assertEqual({p.name: p.stat().st_mtime_ns for p in self.state.iterdir()}, before)

    def test_manual_search_and_audit_can_replay_over_automatic_limit(self):
        p = Profile(0,0,9)
        first = campaign(self.state, p)
        with patch('portsearch.selected_campaign._AUTO_REPLAY_MIB', 0):
            replay = campaign(self.state, p, audit=True)
            self.assertEqual(replay['open_named'], first['open_named'])
            more = campaign(self.state, p, refine=1, splits=1)
            self.assertGreater(more['open_extension_records'], first['open_extension_records'])
            self.assertEqual(campaign(self.state, p, audit=True)['exclusions'], more['exclusions'])

    def test_cli_partial_catalogue_automatic_resume_and_wrong_size(self):
        args = ['solve', '--k', '5', '--state', str(self.state)]
        first = self.invoke(5, '--charts', '10', '--attachments', '0')
        self.assertEqual(first['backend'], 'selected')
        self.assertEqual(first['charts'], 10)
        self.assertTrue(1 <= first['workers'] <= 10)
        if hasattr(os, 'sched_getaffinity'):
            self.assertLessEqual(first['workers'], len(os.sched_getaffinity(0)))
        self.assertEqual(first['raw_named'], factorial(15)**4)
        self.assertGreater(first['unseen_patterns'], 0)
        self.assertEqual(first['status'], 'CHECKED_PARTIAL')
        more = self.invoke(5, '--charts', '8', '--attachments', '10', '--workers', '2')
        self.assertEqual(more['workers'], 2)
        self.assertEqual(more['charts'], 18)
        self.assertLessEqual(more['open_named'], first['open_named'])
        self.assertEqual(self.invoke(5, '--audit-only')['open_named'], more['open_named'])
        with redirect_stderr(StringIO()):
            self.assertEqual(main(['solve','--k','7','--state', str(self.state)]), 2)
            self.assertEqual(main(args+['--backend','matching']), 2)
            self.assertEqual(main(args+['--audit-only','--charts','5']), 2)
            self.assertEqual(main(args+['--models','0']), 2)
            self.assertEqual(main(args+['--workers','0']), 2)

    def test_cli_mixed_z_refinement_and_read_only_replay(self):
        manual = ['--charts', '10', '--attachments', '0', '--block-edges', '1']
        prior = self.invoke(5, *manual, '--joint-relators')
        self.assertEqual(prior['mixed']['schema'], 'portsearch-mixed-v4')
        with redirect_stderr(StringIO()):
            self.assertEqual(main(['solve', '--k', '5', '--state', str(self.state),
                                   '--audit-only', '--z-cycles']), 2)
        self.assertEqual(self.invoke(5, '--audit-only')['mixed']['schema'], 'portsearch-mixed-v4')
        upgraded = self.invoke(5, '--charts', '0', '--attachments', '0', '--z-cycles')
        self.assertEqual(upgraded['mixed']['schema'], 'portsearch-mixed-v5')
        self.assertEqual(self.invoke(5, '--audit-only')['open_named'], upgraded['open_named'])
        self.state = self.dir / 'fresh'
        fresh = self.invoke(5, *manual, '--z-cycles')
        self.assertEqual(fresh['mixed']['schema'], 'portsearch-mixed-v5')
        self.assertEqual(fresh['open_named'], upgraded['open_named'])

    def test_bound_v6_replays_after_catalogue_growth_across_sizes(self):
        for k in (3, 5, 7):
            with self.subTest(k=k):
                p = Profile(k,k,k)
                state = self.dir / str(k)
                first = campaign(state, p, chart_budget=24, attachments=20, workers=2,
                                 block_edges=2, dual_z=True)
                before = first['mixed']['binding']
                self.assertEqual(before['status'], 'bound')
                stage = state/'stage-00000000.gz'
                saved = stage.read_bytes()
                more = campaign(state, p, chart_budget=24, attachments=20)
                self.assertEqual(stage.read_bytes(), saved)
                after = more['mixed']['binding']
                self.assertGreater(after['active_charts'], before['active_charts'])
                self.assertNotEqual(after['census_sha256'], before['census_sha256'])
                replay = campaign(state, p, audit=True, workers=2)
                self.assertEqual(replay['mixed']['binding'], after)
                self.assertEqual(replay['exclusions'], more['exclusions'])

    def test_v6_rejects_changed_owners_before_publishing_a_fragment(self):
        p = Profile(3,3,3)
        campaign(self.state, p, block_edges=2, chart_budget=48, attachments=100)
        campaign(self.state, p, dual_z=True, chart_budget=0, attachments=50)
        path = self.state/'blocks.json'
        original = json.loads(path.read_bytes())
        for field in ('predicate', 'census_sha256', 'activation_sha256', 'active_charts'):
            with self.subTest(field=field):
                bad = original.copy()
                bad[field] = original[field]+1 if field == 'active_charts' else '0'*64
                path.write_text(json.dumps(bad))
                snapshot = {f.name: f.read_bytes() for f in self.state.iterdir()}
                with self.assertRaises(ValueError):
                    campaign(self.state, p, chart_budget=12, attachments=0)
                self.assertEqual({f.name: f.read_bytes() for f in self.state.iterdir()}, snapshot)

    def test_v6_census_binds_chart_order_even_without_stages(self):
        p = Profile(3,3,3)
        campaign(self.state, p, block_edges=2, dual_z=True, chart_budget=48, attachments=0)
        path = self.state/'charts.gz'
        rows = gzip.decompress(path.read_bytes()).splitlines(keepends=True)
        path.write_bytes(gzip.compress(b''.join(reversed(rows))))
        with self.assertRaisesRegex(ValueError, 'per-chart counts changed'):
            campaign(self.state, p, audit=True)

    def test_v6_rejects_equal_length_reordered_inputs(self):
        p = Profile(3,3,3)
        campaign(self.state, p, block_edges=2, dual_z=True, chart_budget=80, attachments=200)
        original = Frontier.tasks

        def reverse(frontier, *args):
            tasks = list(original(frontier, *args))
            self.assertNotEqual(tasks[0][0], tasks[-1][0])
            yield from reversed(tasks)

        with patch.object(Frontier, 'tasks', reverse):
            with self.assertRaisesRegex(ValueError, 'ordered extension inputs changed'):
                campaign(self.state, p, audit=True)

    def test_v6_checkpoint_failure_rolls_back_only_the_uncommitted_fragment(self):
        p = Profile(3,3,3)
        campaign(self.state, p, block_edges=2, chart_budget=24, attachments=40)
        before = campaign(self.state, p, dual_z=True, chart_budget=0, attachments=30)
        snapshot = {f.name: f.read_bytes() for f in self.state.iterdir()}
        replace = os.replace

        def fail_marker(src, dst):
            if Path(dst) == self.state/'blocks.json':
                raise OSError('injected checkpoint failure')
            replace(src, dst)

        with patch('os.replace', fail_marker):
            with self.assertRaisesRegex(OSError, 'checkpoint failure'):
                campaign(self.state, p, chart_budget=24, attachments=20)
        self.assertEqual({f.name: f.read_bytes() for f in self.state.iterdir()}, snapshot)
        after = campaign(self.state, p, audit=True)
        self.assertEqual(after['mixed']['binding'], before['mixed']['binding'])
        self.assertEqual(after['exclusions'], before['exclusions'])

    def test_unbound_v6_only_recomputes_at_the_activation_boundary(self):
        p = Profile(3,3,3)
        for count in (0, 40):
            state = self.dir / str(count)
            campaign(state, p, block_edges=2, dual_z=True, chart_budget=24, attachments=count)
            marker = state/'blocks.json'
            legacy = {'schema': 'portsearch-mixed-v6', 'inventory': list(p.inventory),
                      'max_edges': 2, 'after': 0, 'z_after': 0}
            marker.write_text(json.dumps(legacy))
            if count:
                # The historical header had no digest either.
                stage = state/'stage-00000000.gz'
                header, proof = gzip.decompress(stage.read_bytes()).split(b'\n', 1)
                stage.write_bytes(gzip.compress(json.dumps(json.loads(header)[:-1]).encode()+b'\n'+proof))
            before = {f.name: f.read_bytes() for f in state.iterdir()}
            if count:
                with self.assertRaisesRegex(ValueError, 'Unbound mixed v6'):
                    campaign(state, p, audit=True)
            else:
                result = campaign(state, p, audit=True)
                self.assertEqual(result['mixed']['binding']['status'], 'legacy-recomputed')
            with self.assertRaisesRegex(ValueError, 'Unbound mixed v6'):
                campaign(state, p, chart_budget=12, attachments=10)
            self.assertEqual({f.name: f.read_bytes() for f in state.iterdir()}, before)

    def test_pre_v6_markers_and_stages_keep_their_historical_shape(self):
        p = Profile(3,3,3)
        for version in range(1,6):
            with self.subTest(version=version):
                state = self.dir / str(version)
                campaign(state, p, chart_budget=24, attachments=0)
                packet = dict(schema=f'portsearch-mixed-v{version}', inventory=list(p.inventory),
                              after=0, max_edges=2)
                if version == 5:
                    packet['z_after'] = 0
                path = state/'blocks.json'
                path.write_text(json.dumps(packet))
                result = campaign(state, p, chart_budget=0, attachments=40)
                with gzip.open(state/'stage-00000000.gz', 'rb') as stage:
                    fields = json.loads(stage.readline())
                self.assertEqual(fields[3:], [2] if version == 1 else [2, version])
                self.assertEqual(json.loads(path.read_bytes()), packet)
                audit = campaign(state, p, audit=True)
                self.assertNotIn('binding', audit['mixed'])
                self.assertEqual(audit['exclusions'], result['exclusions'])

    def test_cli_symbolic_only_size_requires_explicit_selected_backend(self):
        options = ['--charts', '0', '--attachments', '0']
        with redirect_stderr(StringIO()):
            self.assertEqual(main(['solve', '--k', '17', '--state', str(self.state), *options]), 2)
        self.assertFalse(self.state.exists())
        symbolic = self.invoke(17, '--backend', 'selected', *options)
        self.assertEqual(symbolic['raw_named'], factorial(51)**4)
        self.assertEqual(self.invoke(17, '--audit-only')['backend'], 'selected')

    def test_complete_small_and_truncated_duplicate_orbit(self):
        p = Profile(1,1,1)
        report = campaign(self.state, p)
        self.assertEqual(report['checked_excluded'], 1296)
        self.assertEqual(report['open_named'], 0)
        path = self.state/'charts.gz'
        data = path.read_bytes()
        path.write_bytes(data+data)
        with self.assertRaises(ValueError):
            campaign(self.state, p, audit=True)
        path.write_bytes(data[:-2])
        with self.assertRaises(ValueError):
            campaign(self.state, p, audit=True)
        path.write_bytes(b'')
        with self.assertRaises(ValueError):
            campaign(self.state, p, audit=True)

    def test_bad_stage_cannot_enumerate_unbounded_unproved_work(self):
        p = Profile(0, 0, 9)
        campaign(self.state, p, attachments=0)
        path = self.state/'stage-00000000.gz'
        for header in ([1, 0, 0], [1, 10**15, 0], [1, 1, 0]):
            path.write_bytes(gzip.compress(json.dumps(header).encode()+b'\\n'))
            with self.assertRaises(ValueError):
                campaign(self.state, p, audit=True)

    def test_oversized_symbolic_requests_are_explicit(self):
        from portsearch.selected import charts
        with self.assertRaisesRegex(ValueError, 'recursion'):
            next(charts(sys.getrecursionlimit(), 1))
        limit = sys.get_int_max_str_digits()
        if limit:
            with self.assertRaisesRegex(ValueError, 'decimal'):
                campaign(self.state, Profile(0, 0, 2*limit+1), attachments=0, chart_budget=0)
            self.assertFalse(self.state.exists())

    def test_nonuniform_open_fifo_splits_and_corrupt_tree(self):
        p = Profile(0,0,9)
        first = campaign(self.state, p, splits=0)
        self.assertEqual(first['open_named'], p.tail)
        self.assertEqual(first['open_extension_records'], 1)
        self.assertGreater(first['open_named'], 2**64)
        more = campaign(self.state, p, splits=1, refine=1)
        self.assertGreater(more['open_extension_records'], 1)
        replay = campaign(self.state, p, audit=True)
        self.assertEqual(replay['open_named'], more['open_named'])
        self.assertEqual(replay['attachment_ranks_scanned'], 1)
        stage = self.state/'stage-00000001.gz'
        data = gzip.decompress(stage.read_bytes())
        stage.write_bytes(gzip.compress(data[:-1]))
        with self.assertRaises(ValueError):
            campaign(self.state, p, audit=True)

    def test_unrepresentable_prefixes_remain_open(self):
        p = Profile(0,0,11)
        result = campaign(self.state, p, splits=5, table_rows=16)
        self.assertEqual(result['open_named'], p.tail)
        self.assertEqual(result['open_extension_records'], 1)
        self.assertEqual(campaign(self.state, p, audit=True)['open_named'], p.tail)
        with self.assertRaises(ValueError):
            Profile(17,17,17).native_header()

    def test_x_identity_is_not_an_unconditional_terminal(self):
        checker = _checker()
        for k in (3, 5, 7, 9):
            p = Profile(k,k,k)
            ids = Layout(p).selected
            one, three, five = (bytes(ids[i:i+k]) for i in range(0,3*k,k))
            graph = three+one+five + three+one+five
            source = self.dir/'input'
            source.write_bytes(p.native_header()+graph+Layout(p).free)
            packet = self.dir/'proof'
            packet.write_bytes(b'\x0b\x00\x00\x05')  # x loop, eliminate x; assert protected
            def replay(mode='profile'):
                with packet.open('rb') as f:
                    _native([checker,source,self.dir/'open',mode],self.dir/'count',f)
            if k == 3:
                replay()
                self.assertEqual(int((self.dir/'count').read_bytes()), 0)
            else:
                with self.assertRaises(ValueError):
                    replay()
            if k <= 7:
                replay('profile-flow')
                self.assertEqual(int((self.dir/'count').read_bytes()), 0)
            else:
                with self.assertRaises(ValueError):
                    replay('profile-flow')
            packet.write_bytes(b'\0')
            replay()
            self.assertEqual(int((self.dir/'count').read_bytes())*Layout(p).names, p.tail)
