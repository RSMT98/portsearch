"""Independent checks of the mixed z tail, including partly assigned strings."""

from collections import Counter
from itertools import permutations
import json
from math import factorial
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from portsearch.selected_campaign import Layout, campaign
from portsearch.selected_regions import Profile
from portsearch.z_cycles import full_cut, partial_cut


def _literal(layout, row, incoming):
    # Walk the actual powers y z^r X on selected vertices, without
    # contracting any strings or using the determinant recurrence.
    links = dict(zip(incoming,layout.targets[1]))
    for start in incoming:
        v = start
        for _ in range(len(links)):
            if v not in links:
                break
            v = links[v]
            if v == start:
                return False  # Already owned by the pure z ledger.
    x,y = layout.key(row)
    x_inv = dict(zip(layout.targets[1],x))
    e = layout.profile.inventory[0]
    nxt = dict(zip(y, layout.sources[1][e:]))
    for r in range(1,layout.profile.inventory[4]+2):
        nxt = {u:links[v] for u,v in nxt.items() if v in links}
        if r > 1 and r % 2:
            continue
        for start in y:
            at = start
            for _ in y:
                if nxt.get(at) not in x_inv:
                    break
                at = x_inv[nxt[at]]
                if at == start:
                    return True
    return False


def _frame(layout, shared):
    p = layout.profile
    ids = layout.selected
    x = ids[:p.a]
    y = ids[p.a-shared:2*p.a-shared]
    e = p.inventory[0]
    header = bytearray(layout.width)
    header[e:e+p.a] = bytes(x)
    header[p.selected+p.b:p.selected+p.b+p.a] = bytes(y)
    return bytes(header[:-len(layout.targets[1])])


class ZCycleTests(unittest.TestCase):
    def test_partial_and_full_against_direct_cycle_walks(self):
        for p in (Profile(1,1,1), Profile(2,2,1), Profile(2,1,1), Profile(3,4,3),
                  Profile(2,3,3), Profile(1,2,3)):
            layout = Layout(p)
            n = len(layout.targets[1])
            for shared in range(1,p.a+1):
                header = _frame(layout,shared)
                base = header + bytes([255])*n
                # Several orders force non-prefix holes, closed paths,
                # mismatched end lengths and interleaved pure cycles.
                orders = [tuple(range(n)), tuple(range(n-1,-1,-1)),
                          (*range(0,n,2), *range(1,n,2))]
                totals = Counter()
                for slots in permutations(layout.sources[1]):
                    hit = int(_literal(layout,base,slots))
                    for order in orders:
                        partial = bytearray([255])*n
                        for pos in order:
                            partial[pos] = slots[pos]
                            totals[order,bytes(partial)] += hit
                    totals[None,layout.empty_z] += hit
                expected = totals[None,layout.empty_z]
                self.assertEqual(full_cut(p.a,p.inventory[0],p.inventory[4],shared),expected)
                for (_,suffix),number in totals.items():
                    self.assertEqual(partial_cut(layout,header+suffix),number,(p,shared,suffix))

    def test_larger_partial_counts_conserve_mass_under_splits(self):
        for k in (3,5,7):
            layout = Layout(Profile(k,k,k))
            head = _frame(layout,k)
            slots = bytearray(layout.empty_z)
            sources = list(layout.sources[1])
            for j in (k,k+1,0,1,k+2,2):
                before = partial_cut(layout,head+slots)
                children = []
                for source in sources:
                    slots[j] = source
                    children.append(partial_cut(layout,head+slots))
                self.assertEqual(sum(children),before)
                i = children.index(max(children))
                slots[j] = sources.pop(i)
            self.assertLess(full_cut(k,k,k,k),2*k*factorial(3*k-1))

    def test_saved_upgrade_preserves_earlier_boundaries(self):
        p = Profile(3,3,3)
        with tempfile.TemporaryDirectory() as root:
            old = Path(root)/'old'
            fresh = Path(root)/'fresh'
            opts = dict(chart_budget=2201,attachments=2500,splits=1)
            campaign(old,p,**opts)
            campaign(old,p,block_edges=3,**opts)
            prior = campaign(old,p,joint_relators=True,refine=50,**opts)
            result = campaign(old,p,z_cycles=True,attachments=0)
            self.assertGreater(result['exclusions']['z_chains'],0)
            self.assertEqual(prior['open_named']-result['open_named'],result['exclusions']['z_chains'])
            self.assertEqual(campaign(old,p,audit=True)['open_named'],result['open_named'])
            next_step = campaign(old,p,refine=300,attachments=800,workers=2,splits=2)
            self.assertLessEqual(next_step['open_named'],result['open_named'])
            self.assertEqual(campaign(old,p,audit=True)['open_named'],next_step['open_named'])
            direct = campaign(fresh,p,block_edges=3,z_cycles=True,chart_budget=2201,attachments=7500,splits=1)
            self.assertGreaterEqual(direct['open_named'],result['open_named'])
            marker = old/'blocks.json'
            packet = json.loads(marker.read_bytes())
            packet['z_after'] = 1
            marker.write_text(json.dumps(packet))
            with self.assertRaises(ValueError):
                campaign(old,p,audit=True)

    def test_automatic_stage_budget_is_per_invocation_and_replayable(self):
        p = Profile(2,3,3)
        with tempfile.TemporaryDirectory() as root, patch('portsearch.selected_campaign._AUTO_BATCH', 16):
            scanned = 0
            for stages in (4, 8):
                result = campaign(root,p,automatic=True)
                self.assertEqual(result['status'], 'CHECKED_PARTIAL')
                self.assertEqual(result['stop_reason'], 'automatic_stage_budget')
                self.assertEqual(result['stages'], stages)
                # The scheduler can reduce new ranks when the FIFO grows.
                self.assertGreater(result['attachment_ranks_scanned'], scanned)
                self.assertLessEqual(result['attachment_ranks_scanned'] - scanned, 4*64)
                scanned = result['attachment_ranks_scanned']
                self.assertGreater(result['open_named'], 0)
                self.assertEqual(result['open_named'] + result['checked_excluded'], p.raw)
                self.assertGreaterEqual(result['elapsed_seconds'], result['census_seconds'] +
                                        sum(result['extension_seconds'].values()))
                audit = campaign(root,p,audit=True)
                for key in ('exclusions', 'open_named', 'open_extension_records',
                            'attachment_ranks_scanned', 'proof_bytes'):
                    self.assertEqual(audit[key], result[key])
                self.assertNotIn('stop_reason', audit)

    def test_automatic_rounds_close_transfer_inventory(self):
        p = Profile(2,3,3)
        with tempfile.TemporaryDirectory() as root:
            result = campaign(root,p,automatic=True,workers=2)
            self.assertEqual(result['open_named'],0)
            self.assertEqual(result['checked_excluded'],p.raw)
            self.assertEqual(result['open_extension_records'],0)
            self.assertGreater(result['stages'],1)
            self.assertNotIn('stop_reason',result)
            self.assertGreater(result['search']['native']['roots'],0)
            self.assertGreater(result['elapsed_seconds'],result['replay_seconds'])
            self.assertGreaterEqual(result['elapsed_seconds'],
                                    result['search']['elapsed_seconds']+result['replay_seconds'])

    def test_fragmented_catalogue_and_automatic_limit_resume(self):
        p = Profile(2,3,3)
        with tempfile.TemporaryDirectory() as root:
            chunks, direct = Path(root)/'chunks', Path(root)/'direct'
            for budget in (10,30,200):
                result = campaign(chunks,p,chart_budget=budget,attachments=0,
                                  block_edges=1,z_cycles=True)
            baseline = campaign(direct,p,chart_budget=1000,attachments=0,block_edges=1,z_cycles=True)
            self.assertEqual(result['exclusions'],baseline['exclusions'])
            self.assertEqual(campaign(chunks,p,audit=True)['open_named'],result['open_named'])
            part = chunks/'charts-00000010.gz'
            part.rename(chunks/'charts-00000012.gz')
            with self.assertRaisesRegex(ValueError,'fragment'):
                campaign(chunks,p,audit=True)
            for _ in range(2):
                final = campaign(Path(root)/'auto',Profile(1,2,3),automatic=True,block_edges=1)
                self.assertEqual(final['mixed']['max_edges'],1)
                self.assertEqual(final['open_named'],0)
