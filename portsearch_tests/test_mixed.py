"""Finite controls for mixed blocks, overlap, and character hypotheses."""

import gzip
import itertools
import json
from pathlib import Path
import tempfile
import subprocess
import unittest

from portsearch.mixed import Mixed
from portsearch.selected import charts
from portsearch.selected_campaign import campaign
from portsearch.selected_regions import Profile, partition, skipped
from portsearch.selected_verify import check


def _controls(p):
    for x, y, weight in charts(p.a, p.c):
        key = check(p.a, p.c, x, y, weight)
        if sum(partition(p, x, y, key)) < p.attachments:
            yield x, y, weight


def _assignments(p, x, y):
    left = sorted(set(range(p.selected)).difference(x))
    right = sorted(set(range(p.selected)).difference(y))
    return itertools.product(itertools.combinations(left, p.b), itertools.permutations(right, p.b))


def _necessary(p, x, y, xs, ys):
    # Independent spanning forest in the uncontracted selected graph. The
    # exponent span is invariant under the choice of cycle basis. A particular
    # basis need not itself contain a recognized subgroup shape.
    links = [[] for _ in range(p.selected)]
    for i, u in enumerate(x+y):
        g = 1 if i < p.a else 2
        links[u].append((i,(g,)))
        links[i].append((u,(-g,)))
    for u, v in zip(xs, ys):
        links[u].append((v,(1,-2)))
        links[v].append((u,(2,-1)))
    paths, components, rows = {}, 0, []
    for i in range(p.selected):
        if i in paths:
            continue
        components += 1
        paths[i] = ()
        todo = [i]
        for u in todo:
            for v, w in links[u]:
                path = paths[u]+w
                if v not in paths:
                    paths[v] = path
                    todo.append(v)
                else:
                    r = path+tuple(-t for t in reversed(paths[v]))
                    rows.append((r.count(1)-r.count(-1), r.count(2)-r.count(-2)))
    return components == 1 or any(a*d != b*c for a,b in rows for c,d in rows)


class MixedTests(unittest.TestCase):
    def test_histograms_match_every_physical_injection(self):
        for p in (Profile(1,3,5), Profile(2,3,3), Profile(3,2,1), Profile(2,4,5)):
            rows = list(itertools.islice(_controls(p), 6 if p.b == 4 else 36))
            previous = [0]*len(rows)
            for limit in range(1, p.b+1):
                engine = Mixed(p,limit,2,version=1)
                totals = engine.counts(rows)
                for i, (x, y, _) in enumerate(rows):
                    pairs = list(_assignments(p,x,y))
                    packet = b''.join(bytes(x+y+xs+ys) for xs,ys in pairs)
                    hits = engine.membership(packet)
                    self.assertEqual(sum(hits), totals[i], (p,x,y,limit))
                    self.assertGreaterEqual(totals[i], previous[i])
                    if limit == p.b:
                        for (xs,ys), hit in zip(pairs,hits):
                            if hit:
                                self.assertFalse(skipped(p,x,y,xs,ys))
                                self.assertTrue(_necessary(p,x,y,xs,ys))
                previous = totals
            self.assertGreater(sum(previous),0)

    def test_parallel_pair_is_not_a_bridge(self):
        # Two x/y components joined by opposite type-2 paths. In the first
        # case the paths form a literal xY cycle, already owned by v1.
        p = Profile(2,2,3)
        x,y = (4,5),(4,5)
        engine = Mixed(p,2,1)
        self.assertEqual(engine.membership(bytes(x+y+(0,1)+(1,0))), b'\0')
        with self.assertRaises(ValueError):
            engine.membership(bytes(x+y+(0,0)+(2,3)))

    def test_join_prior_proofs_without_double_count(self):
        with tempfile.TemporaryDirectory() as d:
            p = Profile(2,3,3)
            before, after = Path(d)/'before', Path(d)/'after'
            old = campaign(before,p,attachments=3000)
            upgraded = campaign(before,p,attachments=0,block_edges=3)
            fresh = campaign(after,p,attachments=3000,block_edges=3)
            self.assertGreater(upgraded['mixed']['already_excluded'],0)
            self.assertGreater(upgraded['checked_excluded'],old['checked_excluded'])
            self.assertEqual(upgraded['open_named'],fresh['open_named'])
            self.assertEqual(upgraded['open_extension_records'],fresh['open_extension_records'])
            extended = campaign(before,p,attachments=300,refine=10,splits=1)
            replay = campaign(before,p,audit=True,workers=2)
            self.assertEqual(extended['open_named'],replay['open_named'])
            self.assertLessEqual(extended['open_named'],upgraded['open_named'])
            with self.assertRaises(ValueError):
                campaign(before,p,block_edges=1)
            marker = before/'blocks.json'
            settings = json.loads(marker.read_text())
            settings['after'] = 0
            marker.write_text(json.dumps(settings))
            with self.assertRaises(ValueError):
                campaign(before,p,audit=True)

    def test_joint_singleton_respects_prior_bfs_tie(self):
        # Two shortest paths to 3. E015 takes XYXYY, the mixed forest
        # takes xyxyx. Only the former exposes a single-word domain proof.
        p = Profile(5,2,1)
        x,y = (9,0,5,6,8),(1,2,3,7,4)
        xs,ys = (3,10),(8,0)
        self.assertTrue(skipped(p,x,y,xs,ys))
        engine = Mixed(p,2,1,version=4)
        self.assertEqual(engine.membership(bytes(x+y+xs+ys)),bytes(1))
        pairs = list(_assignments(p,x,y))
        hits = engine.membership(b''.join(bytes(x+y+u+v) for u,v in pairs))
        self.assertEqual(engine.counts([(x,y,1)]),[sum(hits)])
        self.assertTrue(all(not skipped(p,x,y,u,v) for (u,v),hit in zip(pairs,hits) if hit))

    def test_joint_proof_and_modular_character_on_real_attachments(self):
        p = Profile(5,5,5)
        # Connected, y^-3 x y^2 X; then two components, with neither
        # YXYxyx nor YXyXyX individually recognized by E016.
        rows = [
            ((10,5,6,11,12), (10,1,5,7,8), (0,3,7,9,13), (14,0,13,6,12)),
            ((10,6,1,2,11), (0,10,3,7,2), (0,4,5,9,14), (4,13,1,5,8)),
        ]
        packet = b''.join(bytes(x+y+xs+ys) for x,y,xs,ys in rows)
        self.assertEqual(Mixed(p,5,1,version=3).membership(packet), bytes(2))
        self.assertEqual(Mixed(p,5,1,version=4).membership(packet), bytes((1,1)))
        for x,y,xs,ys in rows:
            self.assertFalse(skipped(p,x,y,xs,ys))

    def test_joint_census_and_membership_agree(self):
        p = Profile(3,3,3)
        charts0 = list(itertools.islice(_controls(p), 0, 360, 9))
        engine = Mixed(p,3,3,version=4)
        result = engine.counts(charts0)
        self.assertEqual(result, Mixed(p,3,1,version=4).counts(charts0))
        self.assertGreater(engine.report()['table_proofs'],0)
        packet = b''.join(bytes(x+y+xs+ys) for x,y,_ in charts0 for xs,ys in _assignments(p,x,y))
        hits = engine.membership(packet)
        old = Mixed(p,3,1,version=3).membership(packet)
        self.assertTrue(all(b >= a for a,b in zip(old,hits,strict=True)))
        self.assertGreater(sum(hits),sum(old))
        for i,(x,y,_) in enumerate(charts0):
            part = hits[i*p.attachments:(i+1)*p.attachments]
            self.assertEqual(sum(part),result[i])
            for hit,(xs,ys) in zip(part,_assignments(p,x,y),strict=True):
                if hit:
                    self.assertFalse(skipped(p,x,y,xs,ys))

    def test_joint_upgrade_preserves_prior_splits_and_census(self):
        p = Profile(3,3,3)
        with tempfile.TemporaryDirectory() as d:
            path, fresh = Path(d)/'upgrade', Path(d)/'fresh'
            opts = dict(chart_budget=2201,attachments=8000,splits=1)
            campaign(path,p,**opts)
            before = campaign(path,p,block_edges=3,**opts)
            after = campaign(path,p,joint_relators=True,chart_budget=0,attachments=0)
            direct = campaign(fresh,p,block_edges=3,joint_relators=True,**opts)
            direct = campaign(fresh,p,**opts)
            self.assertGreater(after['checked_excluded'],before['checked_excluded'])
            for field in ('open_named','open_extension_records','attachment_ranks_scanned'):
                self.assertEqual(after[field],direct[field])
            more = campaign(path,p,chart_budget=0,attachments=100,refine=25,splits=1)
            self.assertEqual(campaign(path,p,audit=True)['open_named'],more['open_named'])
            marker = path/'blocks.json'
            packet = json.loads(marker.read_bytes())
            packet['v3_after'] = packet['after']
            marker.write_text(json.dumps(packet))
            with self.assertRaises(ValueError):
                campaign(path,p,audit=True)

    def test_exact_capacity_guard(self):
        for limit in (0,-1,True,4):
            with self.assertRaises(ValueError):
                Mixed(Profile(3,3,3),limit,1)
        with self.assertRaises(ValueError):
            Mixed(Profile(13,13,13),2,1)

    def test_bad_policy_never_changes_the_saved_catalogue(self):
        with tempfile.TemporaryDirectory() as d:
            p = Profile(3,3,3)
            path = Path(d)
            with self.assertRaises(ValueError):
                campaign(path,p,chart_budget=3,block_edges=4)
            self.assertFalse(any(path.iterdir()))
            campaign(path,p,chart_budget=3,attachments=0,block_edges=2)
            previous = (path/'charts.gz').read_bytes()
            with self.assertRaises(ValueError):
                campaign(path,p,chart_budget=5,attachments=0,block_edges=3)
            self.assertEqual((path/'charts.gz').read_bytes(),previous)

    def test_whole_flow_chart_uses_bulk_rank_cursor(self):
        p = Profile(7,7,7)
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)
            campaign(path,p,chart_budget=0,attachments=0)
            row = (tuple(range(7)),tuple(range(14,21)),5040)
            (path/'charts.gz').write_bytes(gzip.compress(json.dumps(row).encode()+b'\n'))
            result = campaign(path,p,chart_budget=0,attachments=p.attachments,block_edges=1)
            self.assertEqual(result['mixed']['bypassed_flow_ranks'], p.attachments)
            self.assertEqual(result['extension_inputs'], 0)
            self.assertEqual(result['open_named'], (p.patterns-5040)*p.attachments*p.tail)
            self.assertEqual(campaign(path,p,audit=True)['open_named'], result['open_named'])

    def test_large_components_remain_open_and_native_overflow_is_rejected(self):
        p = Profile(1,1,21)
        engine = Mixed(p,1,1)
        self.assertEqual(engine.counts([((0,), (2,), 21)]),[0])
        self.assertEqual(engine.report()['over_limit_charts'],1)
        bad = subprocess.run([engine.binary,'9','18','19','1','1','count2'],
                             input=b'',capture_output=True)
        self.assertNotEqual(bad.returncode,0)
        self.assertIn(b'capacity',bad.stderr)
