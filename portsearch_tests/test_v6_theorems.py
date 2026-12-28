"""Unit and adversarial mutation tests for mixed-v6, dual-z, and profile-v2."""

from collections import Counter
from contextlib import redirect_stderr
from io import StringIO
import itertools
from itertools import permutations
import json
from math import factorial
from pathlib import Path
import random
import struct
import tempfile
import unittest

from portsearch.cli import main
from portsearch.mixed import Mixed
from portsearch.selected import charts
from portsearch.selected_campaign import Layout, _checker, _native, campaign
from portsearch.selected_regions import Profile, open_by_g, partition, skipped
from portsearch.selected_verify import check
from portsearch.z_cycles import dual_full_cut, dual_partial_cut


def _literal_dual(layout, row, incoming):
    p = layout.profile
    e, a, b, _, d, _, _ = p.inventory
    allow_rev_zero = p.protect_yxz
    links = dict(zip(incoming, layout.targets[1]))
    for start in incoming:
        v = start
        for _ in range(len(links)):
            if v not in links:
                break
            v = links[v]
            if v == start:
                return False
    n = p.selected
    x0, x1 = row[:e], row[e:e+a]
    y3, y6 = row[n+b:n+b+a], row[2*n-e:2*n]
    x1_inv = dict(zip(layout.targets[1][:a], x1))
    nxt = dict(zip(y3, layout.sources[1][e:e+a]))
    for r in range(1, d+2):
        nxt = {u: links[v] for u, v in nxt.items() if v in links}
        if r == 1 or r % 2 == 0:
            for st in y3:
                at = st
                for _ in y3:
                    if nxt.get(at) not in x1_inv:
                        break
                    at = x1_inv[nxt[at]]
                    if at == st:
                        return True
    y6_inv = dict(zip(layout.targets[1][a+d:], y6))
    nxt = dict(zip(x0, layout.sources[1][:e]))
    for r in range(1, d+2):
        nxt = {u: links[v] for u, v in nxt.items() if v in links}
        if (r == 1 and allow_rev_zero) or r % 2 == 0:
            for st in x0:
                at = st
                for _ in x0:
                    if nxt.get(at) not in y6_inv:
                        break
                    at = y6_inv[nxt[at]]
                    if at == st:
                        return True
    return False


class V6TheoremTests(unittest.TestCase):
    def test_protect_yxz_profile_gate_boundaries(self):
        self.assertTrue(Profile(1, 1, 1).protect_yxz)
        self.assertTrue(Profile(3, 3, 3).protect_yxz)
        self.assertTrue(Profile(2, 3, 3).protect_yxz)
        self.assertTrue(Profile(4, 4, 5).protect_yxz)
        self.assertTrue(Profile(5, 5, 5).protect_yxz)
        self.assertTrue(Profile(5, 3, 5).protect_yxz)
        # 2a+c == 15 with 2b <= c and b+c+d >= 14 is NOT excluded by y=xz support gate:
        self.assertFalse(Profile(5, 2, 5).protect_yxz)
        self.assertFalse(Profile(7, 7, 7).protect_yxz)
        self.assertFalse(Profile(9, 9, 9).protect_yxz)

    def test_dual_z_partial_and_full_against_literal_walks(self):
        for p in (Profile(1, 1, 1), Profile(2, 2, 1), Profile(1, 2, 3), Profile(2, 1, 1)):
            layout = Layout(p)
            e, a, b, _, d, _, _ = p.inventory
            n_sel = p.selected
            ids = layout.selected
            x1, x0 = ids[:a], ids[a:a+e]
            y3, y6 = ids[:a], ids[a:a+e]
            hdr = bytearray(layout.width)
            hdr[:e] = bytes(x0)
            hdr[e:e+a] = bytes(x1)
            hdr[n_sel+b:n_sel+b+a] = bytes(y3)
            hdr[2*n_sel-e:2*n_sel] = bytes(y6)
            nz = len(layout.targets[1])
            header = bytes(hdr[:-nz])
            base = header + bytes([255])*nz
            totals = Counter()
            orders = [tuple(range(nz)), tuple(range(nz-1, -1, -1))]
            for slots in permutations(layout.sources[1]):
                hit = int(_literal_dual(layout, base, slots))
                for order in orders:
                    part = bytearray([255])*nz
                    for pos in order:
                        part[pos] = slots[pos]
                        totals[order, bytes(part)] += hit
                totals[None, layout.empty_z] += hit
            self.assertEqual(
                dual_full_cut(a+e, d, len(set(x1) & set(y3)), len(set(x0) & set(y6)), p.protect_yxz),
                totals[None, layout.empty_z],
            )
            for (_, sfx), num in totals.items():
                self.assertEqual(dual_partial_cut(layout, header+sfx), num, (p, sfx))

        # Mass conservation across splits for k=3, 5 (protect_yxz=True) and k=7 (protect_yxz=False)
        for p in (Profile(3, 3, 3), Profile(5, 5, 5), Profile(7, 7, 7), Profile(5, 2, 5)):
            layout = Layout(p)
            e, a, b, _, d, _, _ = p.inventory
            n_sel = p.selected
            ids = layout.selected
            hdr = bytearray(layout.width)
            hdr[:e] = bytes(ids[a:a+e])
            hdr[e:e+a] = bytes(ids[:a])
            hdr[n_sel+b:n_sel+b+a] = bytes(ids[:a])
            hdr[2*n_sel-e:2*n_sel] = bytes(ids[a:a+e])
            nz = len(layout.targets[1])
            head = bytes(hdr[:-nz])
            slots = bytearray(layout.empty_z)
            sources = list(layout.sources[1])
            for j in (0, a, a+d, 1, a+1):
                before = dual_partial_cut(layout, head+slots)
                children = []
                for source in sources:
                    slots[j] = source
                    children.append(dual_partial_cut(layout, head+slots))
                self.assertEqual(sum(children), before, (p, j))
                i = children.index(max(children))
                slots[j] = sources.pop(i)
            self.assertLess(dual_full_cut(a+e, d, a, e, p.protect_yxz), (a+e)*factorial(a+e+d-1))

    def test_count6_by_g_and_test6_bijection_and_central_proofs(self):
        total_central = 0
        for p in (Profile(1, 3, 5), Profile(2, 3, 3), Profile(3, 2, 1), Profile(3, 3, 3)):
            rows = []
            for x, y, w in charts(p.a, p.c):
                k = check(p.a, p.c, x, y, w)
                if sum(partition(p, x, y, k)) < p.attachments:
                    rows.append((x, y, w, k))
                    if len(rows) == 18:
                        break
            eng6 = Mixed(p, p.b, 2, version=6)
            eng4 = Mixed(p, p.b, 1, version=4)
            plain = [(x, y, w) for x, y, w, _ in rows]
            by_g = eng6.counts_by_g(plain)
            c4 = eng4.counts(plain)
            total_central += eng6.report().get('central_proofs', 0)
            for (x, y, _, k), rg, old4 in zip(rows, by_g, c4):
                e015 = open_by_g(p, x, y, k)
                self.assertTrue(all(0 <= c <= cap for c, cap in zip(rg, e015)))
                self.assertGreaterEqual(sum(rg), old4)
                left = sorted(set(range(p.selected)).difference(x))
                right = sorted(set(range(p.selected)).difference(y))
                both = set(left) & set(right)
                pairs = list(itertools.product(
                    itertools.combinations(left, p.b), itertools.permutations(right, p.b)))
                pkt = b''.join(bytes(x+y+xs+ys) for xs, ys in pairs)
                hits6 = eng6.membership(pkt)
                hits4 = eng4.membership(pkt)
                brute = [0]*(p.inventory[0]+1)
                for (xs, ys), h4, h6 in zip(pairs, hits4, hits6):
                    self.assertGreaterEqual(h6, h4)
                    if h6:
                        self.assertFalse(skipped(p, x, y, xs, ys))
                        brute[len(both-set(xs)-set(ys))] += 1
                self.assertEqual(list(rg), brute, (p, x, y))
        self.assertGreater(total_central, 0)

    def test_checkpoint_upgrades_v3_v4_v5_to_v6_and_audit(self):
        p = Profile(3, 3, 3)
        opts = dict(chart_budget=2201, attachments=1200, splits=1)
        with tempfile.TemporaryDirectory() as root:
            # 1. v3 -> v6
            d3 = Path(root)/'from_v3'
            campaign(d3, p, block_edges=3, **opts)
            up3 = campaign(d3, p, dual_z=True, chart_budget=0, attachments=400, refine=30, splits=1)
            self.assertEqual(up3['mixed']['schema'], 'portsearch-mixed-v6')
            self.assertEqual(campaign(d3, p, audit=True)['exclusions'], up3['exclusions'])

            # 2. v3 -> v4 -> v5 -> v6 with intervening stages at every boundary
            d5 = Path(root)/'from_v5'
            campaign(d5, p, **opts)
            campaign(d5, p, block_edges=3, **opts)
            campaign(d5, p, joint_relators=True, refine=20, **opts)
            before6 = campaign(d5, p, z_cycles=True, refine=20, **opts)
            up5 = campaign(d5, p, dual_z=True, chart_budget=0, attachments=0)
            self.assertEqual(up5['mixed']['schema'], 'portsearch-mixed-v6')
            self.assertGreater(up5['checked_excluded'], before6['checked_excluded'])
            self.assertEqual(campaign(d5, p, audit=True)['open_named'], up5['open_named'])
            step6 = campaign(d5, p, chart_budget=0, attachments=500, refine=40, splits=2, workers=2)
            self.assertEqual(campaign(d5, p, audit=True)['exclusions'], step6['exclusions'])

            # Tampering with v5_z_after or v4_after must fail audit
            marker = d5/'blocks.json'
            saved = json.loads(marker.read_text())
            bad = dict(saved, v4_after=saved['after'])
            marker.write_text(json.dumps(bad))
            with self.assertRaises(ValueError):
                campaign(d5, p, audit=True)
            marker.write_text(json.dumps(saved))
            with redirect_stderr(StringIO()):
                self.assertEqual(main(['solve', '--k', '3', '--state', str(d5), '--audit-only', '--dual-z']), 2)

    def test_profile_v2_character_and_commensuration_and_adversarial_forgeries(self):
        checker = _checker()
        with tempfile.TemporaryDirectory() as root:
            d = Path(root)

            def run_check(p, task_bytes, proof_bytes, mode='profile-v2'):
                src = d/'task'
                out_open = d/'open'
                out_cnt = d/'cnt'
                src.write_bytes(p.native_header() + task_bytes)
                pkt = d/'proof'
                pkt.write_bytes(proof_bytes)
                with pkt.open('rb') as f:
                    _native([checker, src, out_open, mode], out_cnt, f)
                return int(out_cnt.read_bytes())

            # A. Test Theorem 1 character opcode (op 7) across exact 2a+c <= 33 gate (k=3, 5, 11 vs k=13):
            # Build a complete acyclic matching where x=1, y=1, z=1 and w is free (chi(w)=1, chi(x)=chi(y)=chi(z)=0)!
            # Wait: make x, y, z map within component 0 or cyclic acyclic-w/z so relators only constrain x, y, z
            # while every w edge goes from selected Type-5_i to Type-2_i (new vertex) and Type-0_i to Type-4_i!
            for k in (3, 5, 11, 13):
                p = Profile(k, k, k)
                # Vertex layout: 0:[0..k), 1:[k..2k), 2:[2k..3k), 3:[3k..4k), 4:[4k..5k), 5:[5k..6k), 6:[6k..7k)
                # Make (x,y) connected or simple:
                # x targets: 0(k), 1(k), 2(k) from selected 1(k), 3(k), 5(k)
                one = list(range(k, 2*k))
                three = list(range(3*k, 4*k))
                five = list(range(5*k, 6*k))
                # Connect all 3k selected vertices in one x/y component without constraining w:
                # Send x: 1_i -> 0_i, 3_i -> 1_i, 5_i -> 2_i
                # Send y: 3_i -> 2_i, 5_i -> 3_{(i+1)%k}, 1_i -> 6_i
                xy = bytes(one + three + five + three + five + one)
                # w targets: 2(k), 5(k); w sources: 0(k), 5(k), 6(k) (acyclic: no 5->5 cycle!)
                # Send 0_i -> 2_i and 6_i -> 5_i (leaves 5_i unused to name 4_i = h[5_i]*w!)
                # Notice 0_i, 6_i, 2_i, 5_i are all named in <x, y>, so 0_i -w-> 2_i DOES constrain w into <x,y>!
                # Wait: how can chi(w) = 1 kill all relators? If every w-edge increases potential by +1!
                # Set vertex potentials P:
                # All Type 1, 3, 0, 6 at P=0; Type 2, 4 at P=1? Check Type 5: has x, y, w, w^-1!
                # If Type 5 is at P=0, its incoming w^-1 must come from P=-1, impossible if 0,5,6 are at >=0!
                # Use Phase50 sharp Z-character pattern: chi(x)=chi(y)=chi(z)=0, chi(w)=1:
                # Ports of w: sources {0, 5, 6} --w(+1)--> targets {2, 4, 5}.
                # Put 0, 6 at P=0; 5 at P=1..k (chain 0_0 -w-> 5_0 -w-> 5_1 ... -w-> 5_{k-1} -w-> 2_0!!)!
                # Wait: if 5_i is at P = i+1, then 5_i's x and y targets MUST ALSO be at P = i+1!!
                # Check if ALL ports can match at those potentials with chi(x)=chi(y)=chi(z)=0, chi(w)=1:
                # Put:
                #   Type 0 (k): P = 0  (ports z->0, X<-0, w->1)
                #   Type 6 (k): P = 0  (ports Y<-0, Z<-0, w->1)
                #   Type 1 (k): P = 0  (ports x->0, y->0, X<-0, Z<-0)
                #   Type 3 (k): P = 0  (ports x->0, y->0, z->0, Y<-0)
                #   Type 5 (k): P = 1  (ports x->1, y->1, w->2, W<-0)
                #   Type 2 (k): P = 1  (ports Y<-1, X<-1, W<-0)
                #   Type 4 (k): P = 2  (ports z->2, Z<-2, W<-1) -- WAIT: pure z on Type 4 is forbidden!
                #   Fix Type 4 without pure z cycle by putting Type 3 at P=2, Type 1 at P=2?
                #   Even better: put half or stagger! Wait:
                #   P=0: Type 0(k) [z->0, X<-0, w->1], Type 3(k) [x->0, y->0, z->0, Y<-0] -> needs 2k X<-0, has only k Type 0!
                #   Check Type 1 at P=0, Type 3 at P=1, Type 5 at P=1, Type 2 at P=1, Type 0 at P=0, Type 6 at P=1, Type 4 at P=2?
                #   Wait: let's check x(0->0): at P=0: src={1(k)}, dst={0(k),1(k)} (2k != k)!
                #   Solve balance per layer P for chi=(0,0,0,1):
                #   At each layer P: #src_x(P) = n1(P)+n3(P)+n5(P) == #dst_x(P) = n0(P)+n1(P)+n2(P) => n3+n5 = n0+n2!
                #   #src_y(P) = n1+n3+n5 == #dst_y(P) = n2+n3+n6 => n1+n5 = n2+n6!
                #   #src_z(P) = n0+n3+n4 == #dst_z(P) = n1+n4+n6 => n0+n3 = n1+n6!
                #   And w shifts P -> P+1: #src_w(P) = n0(P)+n5(P)+n6(P) == #dst_w(P+1) = n2(P+1)+n4(P+1)+n5(P+1)!
                #   Pick 2 layers P=0 and P=1 (so src_w(1)=0 => n0(1)=n5(1)=n6(1)=0, dst_w(0)=0 => n2(0)=n4(0)=n5(0)=0)!
                #   Check P=0 with n2(0)=n4(0)=n5(0)=0:
                #     x: n3(0) = n0(0)
                #     y: n1(0) = n6(0)
                #     z: n0(0)+n3(0) = n1(0)+n6(0) => 2*n0(0) = 2*n1(0)! TAKE ALL n0(0)=n1(0)=n3(0)=n6(0) = k!!
                #   Check P=1 with n0(1)=n1(1)=n3(1)=n6(1)=0:
                #     n2(1)=k, n4(1)=k, n5(1) MUST BE 0? Wait: n5 total is k! Where does Type 5 go?!
                #   Put 3 layers P=0, 1, 2!
                #     P=0: n0=k, n3=k, n1=0, n6=0, n2=0, n4=0, n5=0? Check y at P=0: src_y=n3=k, dst_y=0 (NO!).
                #     Solve linear system:
                #     P=0: n0=k, n1=k, n3=k, n6=k (x: 2k vs 2k! y: 2k vs 2k! z: 2k vs 2k! dst_w(0)=0! src_w(0)=n0+n6=2k!)
                #     P=1: n5=k, n2=k, n4=0 (x: k vs k! y: k vs k! z: 0 vs 0! dst_w(1)=n2+n5=2k == src_w(0)!! src_w(1)=n5=k!)
                #     P=2: n4=k (x: 0! y: 0! dst_w(2)=n4=k == src_w(1)!! z: n4=k -> pure z cycle on Type 4! Ah! Move 1 Type-1 & Type-3 to P=2!)
                #     YES!! Move 1 vertex of {0, 1, 3, 6} from P=0? Wait: at P=2 we only need 1 Type-3 and 1 Type-1 and 1 Type-2 and 1 Type-6:
                #     At P=2: n1=1, n2=1, n3=1, n6=1, n4=k!
                #       Check P=2: x: src=n1+n3=2, dst=n1+n2=2! y: src=2, dst=n2+n3+n6=3 (off by 1).
                #       Check n3+n5=n0+n2, n1+n5=n2+n6, n0+n3=n1+n6:
                #       Set n5(2)=0, n0(2)=0, n2(2)=1, n3(2)=1, n1(2)=1, n6(2)=0!
                #       CHECK THAT AT P=2:
                #         n3+n5 = 1+0 = 1 == n0+n2 = 0+1 = 1! (x balanced!)
                #         n1+n5 = 1+0 = 1 == n2+n6 = 1+0 = 1! (y balanced!)
                #         n0+n3 = 0+1 = 1 == n1+n6 = 1+0 = 1! (z balanced: 3_0 -> 4_0 -> ... -> 4_{k-1} -> 1_0, ZERO PURE Z CYCLE!!)
                #         src_w(2) = n0+n5+n6 = 0! dst_w(2) = n2+n4+n5 = 1 + k!
                #       Now check P=1 and P=0 with remaining counts:
                #         Remaining: n0=k, n6=k, n1=k-1, n3=k-1, n5=k, n2=k-1, n4=0!
                #         Set P=1: n5=k, n2=k-1, n0=1, n6=1, n1=0, n3=0, n4=0!
                #           x: n3+n5 = k == n0+n2 = 1+(k-1) = k!
                #           y: n1+n5 = k == n2+n6 = (k-1)+1 = k!
                #           z: n0+n3 = 1 == n1+n6 = 1! (0 -> 6!)
                #           src_w(1) = n0+n5+n6 = k+2? Wait: dst_w(2) = k+1, so we need src_w(1) = k+1!
                #           Take at P=1: n5=k, n2=k-1, n0=1, n6=0, n1=1, n3=0!
                #             x: 0+k = k == 1+(k-1) = k!
                #             y: 1+k = k+1 != k-1!
                #           Take at P=2: n0=0, n1=1, n2=1, n3=1, n4=k, n5=0, n6=0 (dst_w(2) = k+1, src_w(2) = 0).
                #           At P=0: n5=0, n2=0, n4=0 => n3=n0, n1=n6. Take n0=a0, n3=a0, n1=b0, n6=b0 with a0+b0 = dst_w(1)!
                #           Then at P=1: n0=k-a0, n3=k-1-a0, n1=k-1-b0, n6=k-b0, n5=k, n2=k-1, n4=0!
                #             Check x at P=1: (k-1-a0)+k == (k-a0)+(k-1) => 2k-1-a0 == 2k-1-a0 (TRUE FOR ALL a0!)
                #             Check y at P=1: (k-1-b0)+k == (k-1)+(k-b0) => 2k-1-b0 == 2k-1-b0 (TRUE FOR ALL b0!)
                #             Check z at P=1: (k-a0)+(k-1-a0) == (k-1-b0)+(k-b0) => 2k-1-2a0 == 2k-1-2b0 => a0 == b0!
                #             Check w(1->2): src_w(1) = (k-a0) + k + (k-a0) = 3k - 2a0 == dst_w(2) = k + 1 => 2a0 = 2k - 1 (IMPOSSIBLE, odd!).
                #           Make dst_w(2) EVEN (`k + 1` IS EVEN because `k` is ODD!!):
                #             WAIT: `k` IS ODD, SO `2k - 1`?! `3k - (k + 1) = 2k - 1` IS ODD!
                #             To make `3k - (k + m)` EVEN, take `m = 2` at P=2 (`n1=2, n2=2, n3=2, n4=k` at P=2, for `k >= 3`!!)!
                #             CHECK `m = 2` FOR ALL ODD `k >= 3`:
                #             `2a0 = 3k - (k + 2) = 2k - 2 => a0 = b0 = k - 1`!!
                #             Check w(0->1): src_w(0) = a0 + b0 = 2k - 2; dst_w(1) = n2(1) + n5(1) = (k - 2) + k = 2k - 2!!
                #             EVERY SINGLE EQUATION BALANCES FOR ALL ODD k >= 3 WITH ZERO PURE W OR Z CYCLES!!
                a0 = k - 1
                # Layer assignments for vertices (types 0..6, k vertices each):
                # Type 0 (0..k): [0..k-1) at P=0, [k-1] at P=1
                # Type 1 (k..2k): [0..k-1) at P=0, [k-1..k)Wait: b0=k-1 at P=0, 0 at P=1? Check n1(1)=k-2-(k-1)=-1!
                # Wait: with m=2 at P=2, remaining n1 is k-2! So at P=1, n1(1) = (k-2) - b0 >= 0 => b0 <= k-2!
                # Re-check: remaining at P=0+1: n0=k, n6=k, n1=k-2, n3=k-2, n5=k, n2=k-2!
                # At P=1: src_w(1) = (k-a0) + k + (k-b0) = 3k - a0 - b0 == dst_w(2) = k + 2 => a0 + b0 = 2k - 2!
                #Wait: if a0 = b0 = k-1, n1(1) = (k-2) - (k-1) = -1! Why did x at P=1 balance earlier? Because remaining n3 was k-2, NOT k-1!
                # With m=2 at P=2: x at P=1 needs (k-2-a0)+k == (k-a0)+(k-2) => 2k-2-a0 == 2k-2-a0 (STILL TRUE!),
                # AND we need a0 <= k-2, b0 <= k-2 => a0 + b0 <= 2k - 4!
                # Easy! Add 2 Type-4 vertices to P=1 (`n4(1) = 2`, `n4(2) = k - 2`? No, just put `n6(2) = 1, n0(2) = 1`!):
                # At P=2: n0=1, n1=1, n2=0, n3=0, n4=k, n5=0, n6=1?
                #   Check P=2: x: src=n1=1 == dst=n0+n1=2 (no).
                #   Take P=2: n0=0, n1=1, n2=1, n3=1, n4=k-1, n5=0, n6=0 => dst_w(2) = 1 + (k-1) = k (ODD!).
                #   And at P=1: n4(1) = 1! Then dst_w(1) = (k-1) + 1 + k = 2k, and src_w(1) = (k-a0)+k+(k-a0) = 3k - 2a0 == k => a0 = k? No, a0 <= k-1!
                #   Take P=2: n1=1, n2=1, n3=1, n4=k-2, n5=0, n6=0 (for k>=3, k-2 >= 1!) => dst_w(2) = k - 1!
                #   Wait: k-1 is EVEN, so 3k - 2a0 = k - 1 => 2a0 = 2k + 1 (odd).
                #   Take P=2: n1=1, n2=1, n3=1, n4=k-1 => dst_w(2) = k; and at P=0: n0=k-1, n3=k-1, n1=k-2, n6=k-2? No, z at P=0 needs n0+n3 = n1+n6 => 2*a0 = 2*b0!
                #   Why was 3k - 2a0 = dst_w(2) odd when dst_w(2) = k?!
                #   BECAUSE `3k - k = 2k`, SO `2a0 = 2k => a0 = k`! To get `a0 = k - 1` (`<= k - 1`!), we need `dst_w(2) = 3k - 2(k - 1) = k + 2`!
                #   How to get `dst_w(2) = k + 2` while keeping `n1(2) <= 1, n3(2) <= 1`?!
                #   Put `n5(2) = 1` at P=2 (and `src_w(2) = 1` -> P=3 with `n4(3) = 1`? If `n4(3)=1`, pure z! Instead `P=3` has `0` vertices if `n5(2)=0`!).
                #   Put `n2(2) = 2, n3(2) = 1, n5(2) = 0`? No, x at P=2 needs n3+n5 = n0+n2!
                #   WAIT: why not `4` layers `P = 0, 1, 2, 3`:
                #     P=0: n0=k-1, n3=k-1, n1=k-1, n6=k-1 (src_w(0) = 2k-2)
                #     P=1: n5=k-1, n2=k-1 (x: k-1==k-1, y: k-1==k-1, z: 0==0, dst_w(1)=2k-2==src_w(0)!, src_w(1)=k-1)
                #     P=2: n0=1, n6=1, n5=1, n2=0, n4=k-2 (x: 1==1, y: 1==1, z: 1+(k-2)==(k-2)+1 (0->4*->6, NO PURE Z!), dst_w(2)=1+(k-2)=k-1==src_w(1)!, src_w(2)=1+1+1=3!)
                #     P=3: n1=1, n2=1, n3=1, n4=2 (x: 2==2, y: 2==2, z: 1+2==1+2 (3->4->4->1, NO PURE Z!), dst_w(3)=1+2=3==src_w(2)!, src_w(3)=0!)
                #   CHECK THAT 4-LAYER CONSTRUCTION FOR EVERY ODD k >= 3:
                #     Totals:
                #       n0 = (k-1)+0+1+0 = k!
                #       n1 = (k-1)+0+0+1 = k!
                #       n2 = 0+(k-1)+0+1 = k!
                #       n3 = (k-1)+0+0+1 = k!
                #       n4 = 0+0+(k-2)+2 = k! (for k>=3, k-2 >= 1 and 2 >= 2!)
                #       n5 = 0+(k-1)+1+0 = k!
                #       n6 = (k-1)+0+1+0 = k!
                #     Every single w-edge goes P -> P+1 (STRICTLY INCREASING P => 100% ACYCLIC W!)
                #     Every single z-layer has exterior start->end chains consuming all Type 4s (100% ACYCLIC Z!)
                #     Every single x, y, z edge stays inside its layer P (delta P = 0), every w edge has delta P = +1!
                #     SO EVERYCOMPLETE RELATOR OF THIS B(k) GRAPH HAS EXACT CHARACTER (chi_x, chi_y, chi_w, chi_z) = (0, 0, 1, 0)!!
                b0, b1, b2, b3, b4, b5, b6 = 0, k, 2*k, 3*k, 4*k, 5*k, 6*k
                # x targets: 0[0..k), 1[0..k), 2[0..k)
                x_src = [0]*(3*k)
                # P=0: 1[0..k-1) -> 0[0..k-1), 3[0..k-1) -> 1[0..k-1)
                for i in range(k-1):
                    x_src[i] = b1 + i
                    x_src[k + i] = b3 + i
                # P=1: 5[0..k-1) -> 2[0..k-1)
                for i in range(k-1):
                    x_src[2*k + i] = b5 + i
                # P=2: 5[k-1] -> 0[k-1]
                x_src[k - 1] = b5 + k - 1
                # P=3: 1[k-1] -> 2[k-1], 3[k-1] -> 1[k-1]
                x_src[3*k - 1] = b1 + k - 1
                x_src[2*k - 1] = b3 + k - 1

                # y targets: 2[0..k), 3[0..k), 6[0..k)
                y_src = [0]*(3*k)
                # P=0: 1[0..k-1) -> 3[0..k-1), 3[0..k-1) -> 6[0..k-1)
                for i in range(k-1):
                    y_src[k + i] = b1 + i
                    y_src[2*k + i] = b3 + i
                # P=1: 5[0..k-1) -> 2[0..k-1)
                for i in range(k-1):
                    y_src[i] = b5 + i
                # P=2: 5[k-1] -> 6[k-1]
                y_src[3*k - 1] = b5 + k - 1
                # P=3: 3[k-1] -> 2[k-1], 1[k-1] -> 3[k-1]
                y_src[k - 1] = b3 + k - 1
                y_src[2*k - 1] = b1 + k - 1

                # Notice how many selected components (x,y) has:
                # P=0: k-1 components {1_i, 3_i}; P=1: k-1 components {5_i}; P=2: 1 comp {5_{k-1}}; P=3: 1 comp {1_{k-1}, 3_{k-1}}
                # Wait: for k=11, 2*10+2 = 22 components > 9 prefix limit!
                # Chain the (k-1) components inside P=0 and inside P=1 into SINGLE cycles/paths so total components == 4 (<= 9 for ALL k)!!
                for i in range(k-1):
                    y_src[k + i] = b1 + ((i + 1) % (k - 1))  # 1_{(i+1)%(k-1)} -> 3_i chains all P=0 into 1 component!
                    y_src[i] = b5 + ((i + 1) % (k - 1))      # 5_{(i+1)%(k-1)} -> 2_i chains all P=1 into 1 component!
                # Total selected (x,y) components = 4 (P=0, P=1, P=2, P=3) for EVERY k (3, 5, 11, 13, ...)!!

                # w targets: 2[0..k), 5[0..k) (and unused w sources name 4[0..k) in source order {0, 5, 6}!)
                # Wait: which w sources are left unused to name Type 4?!
                # Unused w sources from P=1 (k-2 of them: 5[0..k-2)) become Type 4 at P=2 (4[0..k-2))!
                # Unused w sources from P=2 (2 of them: 0[k-1] and 6[k-1], wait: source order is 0[0..k), 5[0..k), 6[0..k)!)
                # Unused sources in order {0, 5, 6}:
                #   0[k-1] (at P=2) -> names 4[0] (at P=3!)
                #   5[0..k-2) (k-2 sources at P=1) -> names 4[1..k-1) (at P=2!)
                #   6[k-1] (at P=2) -> names 4[k-1] (at P=3!)
                # Remaining USED w sources:
                #   At P=0: 0[0..k-1) and 6[0..k-1) (2k-2 sources) -> match to P=1 targets 2[0..k-1) and 5[0..k-1)!
                #   At P=1: 5[k-2] (1 source) -> match to P=2 target 5[k-1]!
                #   At P=2: 5[k-1] (1 source) -> match to P=3 target 2[k-1]!
                w_src = [0]*(2*k)
                for i in range(k-1):
                    w_src[i] = b0 + i          # -> 2[i] (P=0 -> P=1)
                    w_src[k + i] = b6 + i      # -> 5[i] (P=0 -> P=1)
                w_src[2*k - 1] = b5 + k - 2    # -> 5[k-1] (P=1 -> P=2)
                w_src[k - 1] = b5 + k - 1      # -> 2[k-1] (P=2 -> P=3)

                # z targets: 1[0..k), 4[0..k), 6[0..k)
                # Type 4 potentials from naming order above:
                #   4[0] is at P=3; 4[1..k-1) are at P=2; 4[k-1] is at P=3!
                z_src = [0]*(3*k)
                # P=0: 0[0..k-1) -> 1[0..k-1), 3[0..k-1) -> 6[0..k-1)
                for i in range(k-1):
                    z_src[i] = b0 + i
                    z_src[2*k + i] = b3 + i
                # P=2: chain 0[k-1] -> 4[1] -> 4[2] -> ... -> 4[k-2] -> 6[k-1] (if k==3, k-2==1: 0[2] -> 4[1] -> 6[2]!)
                z_src[k + 1] = b0 + k - 1
                for idx4 in range(1, k - 2):
                    z_src[k + idx4 + 1] = b4 + idx4
                z_src[3*k - 1] = b4 + k - 2
                # P=3: chain 3[k-1] -> 4[0] -> 4[k-1] -> 1[k-1]!
                z_src[k + 0] = b3 + k - 1
                z_src[k + k - 1] = b4 + 0
                z_src[k - 1] = b4 + k - 1

                task_bytes = bytes(x_src + y_src + w_src + z_src)
                # Discovery order of layout.selected = [1_0..1_{k-1}, 3_0..3_{k-1}, 5_0..5_{k-1}]:
                #   Comp 0 (root 1_0): P=0
                #   Comp 1 (p1, idx 4, root 1_{k-1}): P=3
                #   Comp 2 (p2, idx 5, root 5_0): P=1
                #   Comp 3 (p3, idx 6, root 5_{k-1}): P=2
                entries = [(2, 1), (4, 3), (5, 1), (6, 2)]
                char_proof = bytearray([7, len(entries)])
                for idx, val in entries:
                    char_proof.append(idx)
                    char_proof.extend(struct.pack('<i', val))

                if k <= 11:
                    self.assertEqual(run_check(p, task_bytes, bytes(char_proof), 'profile-v2'), 0, k)
                else:
                    # k=13 has 39 > 33 selected vertices: pure w-character is NOT sound without chi(x/y/z)!=0!
                    with self.assertRaises(ValueError):
                        run_check(p, task_bytes, bytes(char_proof), 'profile-v2')

                if k == 3:
                    # Adversarial 1: profile-flow must reject op 7
                    with self.assertRaises(ValueError):
                        run_check(p, task_bytes, bytes(char_proof), 'profile-flow')
                    # Adversarial 2: incomplete matching (last z slot = 255) must reject op 7!
                    incomplete = task_bytes[:-1] + b'\xff'
                    with self.assertRaises(ValueError):
                        run_check(p, incomplete, bytes(char_proof), 'profile-v2')
                    # Adversarial 3: non-orthogonal character (perturb p3 weight from 2 to 4) must reject!
                    bad_orth = bytearray(char_proof)
                    bad_orth[-4:] = struct.pack('<i', 4)
                    with self.assertRaises(ValueError):
                        run_check(p, task_bytes, bytes(bad_orth), 'profile-v2')

            # Also verify extension_search's character() producer directly across the exact 33-vs-39 boundary!
            def make_layered(k, seed):
                r = random.Random(seed)
                b0, b1, b2, b3, b4, b5, b6 = 0, k, 2*k, 3*k, 4*k, 5*k, 6*k
                xs = [0]*(3*k); ys = [0]*(3*k); ws = [0]*(2*k); zs = [0]*(3*k)
                sx0 = [b1+i for i in range(k-2)] + [b3+i for i in range(k-2)]
                r.shuffle(sx0)
                for idx, t in enumerate([i for i in range(k-2)] + [k+i for i in range(k-2)]):
                    xs[t] = sx0[idx]
                sy0 = [b1+i for i in range(k-2)] + [b3+i for i in range(k-2)]
                r.shuffle(sy0)
                for idx, t in enumerate([k+i for i in range(k-2)] + [2*k+i for i in range(k-2)]):
                    ys[t] = sy0[idx]
                sx1 = [b5+i for i in range(k-2)]; sy1 = [b5+i for i in range(k-2)]
                r.shuffle(sx1); r.shuffle(sy1)
                for i in range(k-2):
                    xs[2*k+i] = sx1[i]; ys[i] = sy1[i]
                xs[k-2], xs[k-1] = b5+k-2, b5+k-1
                ys[3*k-2], ys[3*k-1] = b5+k-1, b5+k-2
                a1, bb1 = b1+k-2, b1+k-1; a3, bb3 = b3+k-2, b3+k-1
                xs[2*k-2] = a3; xs[2*k-1] = a1; xs[3*k-2] = bb3; xs[3*k-1] = bb1
                ys[k-2] = a1; ys[k-1] = a3; ys[2*k-2] = bb3; ys[2*k-1] = bb1
                for i in range(k-2):
                    ws[i] = b0+i; ws[k+i] = b6+i
                ws[2*k-2] = b5+k-4; ws[2*k-1] = b5+k-3
                ws[k-2] = b5+k-2; ws[k-1] = b5+k-1
                sz0 = [b0+i for i in range(k-2)] + [b3+i for i in range(k-2)]
                r.shuffle(sz0)
                for idx, t in enumerate([i for i in range(k-2)] + [2*k+i for i in range(k-2)]):
                    zs[t] = sz0[idx]
                zs[3*k-2] = b0+k-2
                zs[k+2] = b0+k-1
                for j in range(2, k-3):
                    zs[k+j+1] = b4+j
                zs[3*k-1] = b4+k-3
                zs[k+0] = b3+k-2; zs[k+1] = b4+0; zs[k-2] = b4+1
                zs[k+k-2] = b3+k-1; zs[k+k-1] = b4+k-2; zs[k-1] = b4+k-1
                return bytes(xs + ys + ws + zs)

            from portsearch.support import _build_native
            producer = _build_native('extension_search', 'extension-search')
            tb11 = make_layered(11, 2)
            (d/'s11').write_bytes(Profile(11, 11, 11).native_header() + tb11)
            st11 = json.loads(_native([producer, d/'s11', '0', '0', '0', '0', '0', 'profile-v2'], d/'p11'))
            self.assertEqual(st11['character'], 1)
            pb11 = (d/'p11').read_bytes()
            self.assertEqual(run_check(Profile(11, 11, 11), tb11, pb11, 'profile-v2'), 0)
            with self.assertRaises(ValueError):
                run_check(Profile(11, 11, 11), tb11, pb11, 'profile-flow')

            tb13 = make_layered(13, 11)
            (d/'s13').write_bytes(Profile(13, 13, 13).native_header() + tb13)
            st13 = json.loads(_native([producer, d/'s13', '0', '0', '0', '0', '0', 'profile-v2'], d/'p13'))
            self.assertEqual(st13['character'], 0)
            self.assertEqual(st13['open'], 1)
            self.assertGreater(run_check(Profile(13, 13, 13), tb13, (d/'p13').read_bytes(), 'profile-v2'), 0)

            # B. Adversarial disconnected-prefix character (chi=0 on x,y,w,z, nonzero ONLY on auxiliary prefix p1)
            # Build 2 completely disconnected B(1) + B(2)-like halves inside B(3) so p1 never enters any relator!
            p3 = Profile(3, 3, 3)
            # Half A (1 of each type: index 0 of each type), Half B (2 of each type: indices 1,2 of each type)
            x_d = [3+0, 3+1, 3+2,  9+0, 9+1, 9+2,  15+0, 15+1, 15+2]
            y_d = [15+0, 15+1, 15+2,  9+0, 9+2, 9+1,  3+0, 3+1, 3+2]
            w_d = [0+0, 0+1, 0+2,  18+0, 18+1, 18+2]
            z_d = [0+0, 0+1, 0+2,  9+0, 9+1, 9+2,  12+0, 12+1, 12+2]
            disc_task = bytes(x_d + y_d + w_d + z_d)
            # Prefix p1 (idx 4) cancels out of all intra-Half-B relators, so vec[4]=1 kills all relators,
            # YET chi(x)=chi(y)=chi(w)=chi(z)=0 -> MUST BE REJECTED!
            prefix_only = bytes([7, 1, 4]) + struct.pack('<i', 1)
            with self.assertRaises(ValueError):
                run_check(p3, disc_task, prefix_only, 'profile-v2')

            # C. Test y = xz protected identity (op 5) across exact protect_yxz gate:
            #    k=3, 5 and (5,3,5) -> True; k=7 and (5,2,5) -> False!
            for pk, allowed in (
                (Profile(3, 3, 3), True),
                (Profile(5, 5, 5), True),
                (Profile(5, 3, 5), True),
                (Profile(5, 2, 5), False),
                (Profile(7, 7, 7), False),
            ):
                e, a, b, _, d_cnt, c, _ = pk.inventory
                lay_k = Layout(pk)
                # Build an attachment where selected[0] (1_0) sends x -> 0_0 and y -> 6_0,
                # so h[0_0] == "x" and h[6_0] == "y"!
                sel = lay_k.selected
                # x targets: 0(e), 1(a), 2(b): put sel[0] -> 0_0, rest in order
                xs = [sel[0]] + list(sel[1:e]) + list(sel[e:e+a]) + list(sel[e+a:e+a+b])
                # y targets: 2(b), 3(a), 6(e): put sel[0] -> 6_0 (first of 6 is index b+a!),
                # and cyclically shift the rest by 1 so total (x,y) components <= 3!
                rest_sel = list(sel[1:])
                rest_y = rest_sel[1:] + rest_sel[:1]
                ys = rest_y[:b+a] + [sel[0]] + rest_y[b+a:]
                # Complete w acyclically: targets 2(b), 5(c); sources 0(e), 5(c), 6(e).
                w_targets_n = b + c
                non5_src = [v for v in lay_k.sources[0] if lay_k.types[v] != 5]
                five_src = [v for v in lay_k.sources[0] if lay_k.types[v] == 5]
                # Put any five_src onto Type-2 targets (indices 0..b-1), NEVER onto Type-5 targets (b..b+c-1)!
                need5 = max(0, w_targets_n - len(non5_src))
                ws = five_src[:need5] + non5_src[:w_targets_n - need5]
                # Fix ONLY 0_0 (vertex 0) -> 6_0 (first Type-6 z-target, at index a + d_cnt)!
                z_one = [255]*(a+d_cnt) + [0] + [255]*(e-1)
                tb_partial = bytes(xs + ys + ws + z_one)
                # Find the exact index of the sole z-containing relator (0_0 -z-> 6_0: "x z Y")
                # by checking which idx lets op 11 eliminate letter 6 (z) followed by OPEN (op 0):
                z_idx = None
                for cand_idx in range(40):
                    try:
                        cnt = run_check(pk, tb_partial, bytes([11, cand_idx, 6, 0]), 'profile-v2')
                        if cnt > 0:
                            z_idx = cand_idx
                            break
                    except ValueError:
                        continue
                self.assertIsNotNone(z_idx, pk)
                yxz_proof = bytes([11, z_idx, 6, 5])
                if allowed:
                    self.assertEqual(run_check(pk, tb_partial, yxz_proof, 'profile-v2'), 0, pk)
                    with self.assertRaises(ValueError):
                        run_check(pk, tb_partial, yxz_proof, 'profile-flow')
                else:
                    with self.assertRaises(ValueError):
                        run_check(pk, tb_partial, yxz_proof, 'profile-v2')

            # D. Test 2-generator unequal-index commensuration (x y^2 X = y^3 -> x y^2 X Y^3 = 1):
            #    With 1 exponent row (0, -1), op 3 MUST be rejected; with a 2nd independent row, op 3 MUST pass in profile-v2
            #    and fail in profile-flow!
            # Use Mixed(Profile(5,5,5), 5, 1, version=4) real attachment from test_mixed where H is connected and has y^-3 x y^2 X = 1!
            p5 = Profile(5, 5, 5)
            lay5 = Layout(p5)
            chart5 = ((10, 5, 6, 11, 12), (10, 1, 5, 7, 8), 1)
            # Construct physical attachment xs=(0,3,7,9,13), ys=(14,0,13,6,12):
            x_c, y_c, _ = chart5
            xs_c, ys_c = (0, 3, 7, 9, 13), (14, 0, 13, 6, 12)
            left_c = [v for v in range(15) if v not in x_c]
            right_c = [v for v in range(15) if v not in y_c]
            inc_c = (*[v for v in left_c if v not in xs_c], *x_c, *xs_c, *ys_c, *y_c,
                     *[v for v in right_c if v not in ys_c])
            xy_comm = bytes(lay5.selected[u] for u in inc_c)
            # 1) Before placing w/z, (x, y) is connected (2 generators x, y) with ONLY ONE relator y^-3 x y^2 X = 1 (1 exponent row)!
            #    Asserting op 3 (b'\x03') with only 1 exponent row MUST FAIL even in profile-v2!
            with self.assertRaises(ValueError):
                run_check(p5, xy_comm + lay5.free, b'\x03', 'profile-v2')
            # 2) Fix two w edges from that connected (x,y) component so eliminating W introduces a second relator in <x,y>
            #    with nonzero x-exponent! Pick two w targets dst[0][0]=2_0 (vertex 10) and dst[0][1]=2_1 (vertex 11)
            #    from w sources src[0][0]=0_0 (vertex 0) and src[0][1]=0_1 (vertex 1):
            w_two = bytearray([255])*len(lay5.targets[0])
            z_free = bytes([255])*len(lay5.targets[1])
            # Try pairs of w sources until eliminating W gives an independent x-exponent row in <x,y>:
            closed_v2 = False
            for s0, s1 in ((0, 1), (0, 2), (1, 2), (0, 25), (1, 25)):
                w_two[0], w_two[1] = s0, s1
                task_comm = xy_comm + bytes(w_two) + z_free
                p_src = d/'comm_src'
                p_pkt = d/'comm_pkt'
                p_src.write_bytes(p5.native_header() + task_comm)
                _native([producer, p_src, '0', '0', '0', '0', '0', 'profile-v2'], p_pkt)
                pb = p_pkt.read_bytes()
                if pb.endswith(b'\x03'):
                    # Check if profile-flow rejects this exact proof (meaning it genuinely used unequal commensuration + 2 rows, NOT an E013 shape!)
                    self.assertEqual(run_check(p5, task_comm, pb, 'profile-v2'), 0)
                    try:
                        run_check(p5, task_comm, pb, 'profile-flow')
                    except ValueError:
                        closed_v2 = True
                        break
            self.assertTrue(closed_v2, 'Expected unequal commensuration + 2nd independent row to close in profile-v2 and fail in profile-flow')


if __name__ == '__main__':
    unittest.main()
