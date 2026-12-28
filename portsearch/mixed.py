"""Versioned mixed-cycle refinement of a selected matching ledger.

The native counter separates nonbridge blocks from a residual forest. Its
pointwise implementation instead deletes one edge at a time. Both use the
same order on vertices and chords and the same group-theoretic predicate.
"""

from hashlib import sha256
from itertools import islice
import json
from math import comb, perm
from pathlib import Path
import subprocess
from time import perf_counter

from .support import _build_native
from .words import canonical_json


# Predicate identity is semantic, not a binary or source hash. Change it
# when either census or membership ownership changes, not for a new build.
BOUND_V6 = 'portsearch-mixed-v6-bound-v1'
PREDICATE = 'mixed-v6-tc64-raw22-reduced20-coset128-dualz-v1'


class Mixed:
    def __init__(self, p, limit, workers, *, version=3):
        if type(version) is not int or version not in (1, 2, 3, 4, 5, 6):
            raise ValueError('Unknown mixed block schema')
        if type(limit) is not int or not 1 <= limit <= p.b:
            raise ValueError('Block size must be positive and at most the type-2 count')
        # Histogram values count j-edge submatchings; they need not grow
        # monotonically with j. Check every possible layer, not just j=b.
        m = p.a + p.c
        if p.selected > 100 or any(comb(m, j)*perm(m, j) >= 1 << 62 for j in range(p.b+1)):
            raise ValueError('Profile exceeds mixed block v1 exact count capacity')
        self.profile, self.limit = p, limit
        self.version = version
        self.workers = min(128, workers)
        self.binary = _build_native('mixed_blocks', 'mixed-blocks', flags=('-pthread',))
        self.seconds = 0.0
        self.stats = {}
        self.excluded = self.overlap = self.filtered = 0
        self.offset = p.inventory[0]
        self.forced = set()
        self.forced_indices = set()
        self.bypassed = 0
        self.binding = self._saved = None
        self._legacy = False
        self._census = None

    def _invoke(self, mode, data, workers=1):
        p = self.profile
        # V5 changes the z accounting only (x/y filter v4). V6 upgrades both to count6/test6.
        if self.version == 1:
            action = mode
        elif self.version >= 6:
            action = mode + '6'
        else:
            action = mode + str(min(self.version, 4))
        command = [self.binary, str(p.a), str(p.b), str(p.c), str(self.limit), str(workers), action]
        start = perf_counter()
        result = subprocess.run(command, input=data, capture_output=True)
        self.seconds += perf_counter()-start
        if result.returncode:
            raise ValueError('Mixed block calculation failed: '+result.stderr.decode(errors='replace')[-1000:])
        if mode == 'count':
            for name, value in json.loads(result.stderr).items():
                if name == 'component_limit':
                    self.stats[name] = value
                else:
                    self.stats[name] = self.stats.get(name, 0) + value
        return result.stdout

    def counts_by_g(self, charts):
        if self.version < 6:
            raise ValueError('Per-g block census requires mixed schema v6')
        data = bytearray()
        for x, y, _ in charts:
            data.append(0)
            data.extend(x)
            data.extend(y)
        raw = self._invoke('count', data, self.workers)
        width = self.profile.inventory[0] + 1
        rows = [tuple(map(int, line.split())) for line in raw.splitlines()]
        if len(rows) != len(charts) or any(len(r) != width for r in rows):
            raise ValueError('Incomplete per-g block census')
        return rows

    def counts(self, charts):
        if self.version >= 6:
            return [sum(row) for row in self.counts_by_g(charts)]
        data = bytearray()
        for x, y, _ in charts:
            data.append(0)
            data.extend(x)
            data.extend(y)
        raw = self._invoke('count', data, self.workers)
        counts = list(map(int, raw.splitlines()))
        if len(counts) != len(charts):
            raise ValueError('Incomplete block census')
        return counts

    def membership(self, data):
        result = self._invoke('test', data)
        if len(result)*2*(self.profile.a+self.profile.b) != len(data) or result.translate(None, b'\0\1'):
            raise ValueError('Malformed block membership stream')
        return result

    def screen(self, layout, inputs):
        # Original x sources at 0,1,2 then y sources at 2,3,6. The native
        # membership kernel uses local selected indices, not graph IDs.
        local = bytearray([255])*256
        for i, v in enumerate(layout.selected):
            local[v] = i
        p = self.profile
        s, a, n, b = self.offset, p.a, p.selected, p.b
        while batch := list(islice(inputs, 32768)):
            data = bytearray()
            # Siblings of an extension split share the same x/y assignment.
            # Encode one representative per consecutive run, never w/z slots.
            runs = []
            previous = None
            for record, _ in batch:
                key = record[s:s+a]+record[n+b:n+b+a]+record[n-b:n+b]
                if key != previous:
                    data.extend(key)
                    previous = key
                    runs.append(0)
                runs[-1] += 1
            hits = self.membership(data.translate(local))
            offset = 0
            for size, hit in zip(runs, hits, strict=True):
                if self.forced and layout.key(batch[offset][0]) in self.forced:
                    hit = 1
                for _ in range(size):
                    yield batch[offset], hit
                    offset += 1

    def remaining(self, layout, inputs):
        for item, hit in self.screen(layout, inputs):
            if hit:
                self.filtered += 1
            else:
                yield item

    def extend(self, frontier, start, *, filter_only=False):
        """Only new orbits need block counts; no prior stage touched them."""
        for offset in range(start,len(frontier.active),160000):
            batch = frontier.active[offset:offset+160000]
            if filter_only:
                counts, rows_g = None, None
            elif self.version >= 6:
                rows_g = self.counts_by_g(batch)
                counts = [sum(r) for r in rows_g]
            else:
                counts, rows_g = self.counts(batch), None
            self._credit(frontier, batch, offset, counts, rows_g)

    def _credit(self, frontier, batch, offset, counts, rows_g=None):
        layout = frontier.layout
        p = self.profile
        # A pure selected cycle kills its generator under TF. Replace
        # (never add to) the mixed count by the full v1 remainder when
        # the inventory flow bound licenses it.
        from .selected_regions import open_by_g, partition
        from .selected_verify import chart_key
        total = 0
        use_flow = self.version >= 3 and 2*p.inventory[0]-1 < 14 <= p.selected
        for local, (x, y, weight) in enumerate(batch):
            i = local + offset
            n = counts[local] if counts is not None else 0
            forced_chart = use_flow and (_pure_cycle(0, x) or _pure_cycle(p.a, y))
            key = None
            if forced_chart:
                self.forced_indices.add(i)
                self.forced.add((bytes(layout.selected[i] for i in x),
                                 bytes(layout.selected[i] for i in y)))
                key = chart_key(p.a, p.c, x, y)
                n = layout.pairings-sum(partition(p, x, y, key))
            if not 0 <= n <= layout.pairings:
                raise ValueError('Block count exceeds the attachment universe')
            if self._census is not None and rows_g is not None:
                # Bind even flow-replaced rows, their replacement mass and
                # orbit weights. Batch boundaries and worker order are absent.
                self._census.update(canonical_json(
                    [x, y, weight, forced_chart, n, rows_g[local]]).encode('ascii'))
                self._check_prefix(i+1)
            total += weight*n
            if self.version == 5:
                frontier.z_cut -= weight*n*frontier.z_tail(x,y)
            elif self.version >= 6 and rows_g is not None and not forced_chart:
                if key is None:
                    key = chart_key(p.a, p.c, x, y)
                e015_g = open_by_g(p, x, y, key)
                row_g = rows_g[local]
                if any(not 0 <= c <= cap for c, cap in zip(row_g, e015_g)):
                    raise ValueError('Per-g block count exceeds E015 remainder')
                f = len(set(x).intersection(y))
                for g, (cap, c) in enumerate(zip(e015_g, row_g)):
                    rem = cap - c
                    if rem:
                        frontier.z_cut += weight * rem * frontier.z_tail_fg(f, g)
        self.excluded += total * frontier.tail

    def _check_prefix(self, count):
        if (self._saved and count == self._saved['active_charts'] and
                self._census.hexdigest() != self._saved['census_sha256']):
            raise ValueError('Mixed v6 per-chart counts changed; cannot reuse the saved coverage')

    def activate(self, frontier, scratch, *, filter_only=False):
        """Subtract previously visited full tails less their OPEN descendants."""
        layout = frontier.layout
        prior = frontier.mixed
        bind = self.version == 6 and not filter_only
        if bind:
            scope = canonical_json([BOUND_V6, PREDICATE, self.profile.inventory, self.limit]).encode('ascii')
            self._census = sha256(scope)
            self._check_prefix(0)
            activation = sha256(scope)
        if self.version >= 6:
            frontier.z_cut = 0
            frontier.z_empty = 0
        self.extend(frontier, 0, filter_only=filter_only)
        if frontier.scanned:
            def scanned():
                for i, count in enumerate(frontier.indices):
                    if prior and i in prior.forced_indices:
                        continue
                    for j in range(count):
                        item = frontier.original(i, j)
                        if item is not None:
                            yield item
            inputs = scanned()
            if prior:
                # Prior mixed filter already removed all of its hits, including
                # descendants open at its activation. Count only additional full
                # tails, then subtract surviving descendants of those tails below.
                self.overlap = prior.overlap
                inputs = (item for item, hit in prior.screen(layout, inputs) if not hit)
            for (record, weight), hit in self.screen(layout, inputs):
                if bind:
                    activation.update(record)
                    activation.update(b'\1' if hit else b'\0')
                if hit:
                    self.overlap += weight*frontier.tail
                elif self.version == 5 and not filter_only:
                    # Previously visited, not owned by either mixed filter.
                    # Only its actual OPEN descendants can still be counted.
                    frontier.z_cut -= weight*frontier.z_tail(*layout.key(record))
                elif self.version >= 6 and not filter_only:
                    frontier.z_cut -= weight*frontier.z_tail_record(record)
        if bind:
            # Separate the two fixed-width streams, even if one is empty.
            activation.update(b'\xff')
        if frontier.pending:
            filtered = scratch / f'residual-v{self.version}'
            kept = 0
            with filtered.open('wb') as out:
                for (record, weight), hit in self.screen(layout, frontier.previous(frontier.pending)):
                    if bind:
                        activation.update(record)
                        activation.update(b'\1' if hit else b'\0')
                    if hit:
                        self.overlap -= weight * layout.mass(record)
                    else:
                        if self.version in (5, 6):
                            frontier.credit_z(record, weight, layout.mass(record))
                        out.write(record)
                        kept += 1
            frontier.queue = filtered
            frontier.consumed = 0
            frontier.pending = kept
        if not 0 <= self.overlap <= frontier.closed or not filter_only and self.overlap > self.excluded:
            raise ValueError('Inconsistent overlap with the old selected ledger')
        if bind:
            digest = activation.hexdigest()
            if self._saved and digest != self._saved['activation_sha256']:
                raise ValueError('Mixed v6 activation ownership changed; cannot reuse the saved frontier')
            self.binding = dict(schema=BOUND_V6, predicate=PREDICATE,
                                active_charts=len(frontier.active), census_sha256=self._census.hexdigest(),
                                activation_sha256=digest)
        frontier.mixed = self

    def report(self):
        return {'schema': f'portsearch-mixed-v{self.version}',
                'uniform_slots': self.version >= 3 and len(set(self.profile.inventory)) == 1,
                'flow_charts': len(self.forced),
                'bypassed_flow_ranks': self.bypassed,
                'max_edges': self.limit,
                'gross_named': self.excluded, 'already_excluded': self.overlap,
                **({'binding': dict(self.binding, status='legacy-recomputed' if self._legacy else 'bound')}
                   if self.binding else {}),
                'filtered_attachments': self.filtered, 'native_seconds': self.seconds, **self.stats}


def _pure_cycle(start, parents):
    seen = set()
    for seed in range(start, start+len(parents)):
        if seed in seen:
            continue
        path = set()
        v = seed
        while start <= v < start+len(parents) and v not in seen:
            if v in path:
                return True
            path.add(v)
            v = parents[v-start]
        seen.update(path)
    return False


def policy(state: Path, p, stages, requested, workers, joint_relators=False, z_cycles=False,
           dual_z=False, automatic=False, *, audit=False):
    marker = state/'blocks.json'
    exists = marker.exists()
    if automatic and not exists and requested is None and p.b and p.selected <= 100:
        m = p.a+p.c
        if all(comb(m,j)*perm(m,j) < 1 << 62 for j in range(p.b+1)):
            # Full block census for affordable attachment universes; the
            # larger held-out workload was measured through two edges only.
            requested = p.b if p.attachments <= 10_000_000 else min(2,p.b)
    if not exists and requested is None:
        if joint_relators or z_cycles or dual_z:
            raise ValueError('Specify --block-edges for a new joint census')
        return None, None
    if exists:
        stored = json.loads(marker.read_bytes())
        if type(stored) is not dict:
            raise ValueError('Malformed mixed block policy')
        start, limit = stored.get('after'), stored.get('max_edges')
        if (type(start) is not int or not 0 <= start <= len(stages) or
                (requested is not None and requested != limit)):
            raise ValueError('Cannot change the mixed block policy of a saved ledger')
    else:
        start, limit = len(stages), requested
    schema = stored.get('schema') if exists else 'portsearch-mixed-v3'
    if schema != BOUND_V6 and schema not in tuple(f'portsearch-mixed-v{i}' for i in range(1,7)):
        raise ValueError('Unknown mixed block schema')
    packet = {'schema': schema, 'inventory': list(p.inventory),
              'after': start, 'max_edges': limit}
    version = 6 if schema == BOUND_V6 else int(schema[-1])
    legacy = schema == 'portsearch-mixed-v6'
    if legacy and (not audit or start != len(stages)):
        raise ValueError('Unbound mixed v6 policy: only an audit at the activation boundary is safe; '
                         'use the original predicate for later stages or rebuild from an earlier checkpoint')
    if schema == BOUND_V6:
        if stored.get('predicate') != PREDICATE:
            raise ValueError('Different mixed v6 predicate; use the original version or rebuild the campaign')
        active = stored.get('active_charts')
        if type(active) is not int or active < 0:
            raise ValueError('Invalid bound active chart count')
        packet.update(predicate=PREDICATE, active_charts=active)
        for field in ('census_sha256', 'activation_sha256'):
            value = stored.get(field)
            if type(value) is not str or len(value) != 64 or any(c not in '0123456789abcdef' for c in value):
                raise ValueError('Invalid mixed v6 ownership digest')
            packet[field] = value
    if version >= 4 and 'v3_after' in stored:
        prior = stored['v3_after']
        if type(prior) is not int or not 0 <= prior < (stored.get('v4_after', start)):
            raise ValueError('Invalid v3 activation boundary')
        packet['v3_after'] = prior
    if version == 6 and 'v4_after' in stored:
        prior4 = stored['v4_after']
        low4 = packet.get('v3_after', -1)
        if type(prior4) is not int or not low4 < prior4 < start:
            raise ValueError('Invalid v4 activation boundary')
        packet['v4_after'] = prior4
        if 'v5_z_after' in stored:
            prior5 = stored['v5_z_after']
            if type(prior5) is not int or not prior4 <= prior5 < start:
                raise ValueError('Invalid v5 z-cycle boundary')
            packet['v5_z_after'] = prior5
    if version in (5, 6):
        boundary = stored.get('z_after')
        if type(boundary) is not int or not start <= boundary <= len(stages):
            raise ValueError('Invalid z-cycle activation boundary')
        packet['z_after'] = boundary
    if exists and canonical_json(packet) != canonical_json(stored):
        raise ValueError('Mixed block policy does not match the selected inventory')
    if automatic:
        if not exists and version >= 3:
            dual_z = True
        elif version in (3, 4):
            z_cycles = True
    if dual_z and version < 6:
        if version < 3:
            raise ValueError('Dual-z v6 refinement requires a fresh or v3..v5 block policy')
        if version == 3 and start < len(stages):
            packet['v3_after'] = start
        elif version in (4, 5) and start < len(stages):
            packet['v4_after'] = start
            if version == 5 and packet['z_after'] < len(stages):
                packet['v5_z_after'] = packet['z_after']
        version = 6
        packet['after'] = len(stages)
        packet['z_after'] = len(stages)
    else:
        if (joint_relators or z_cycles) and version < 4:
            if version != 3:
                raise ValueError('Joint refinement requires a fresh or v3 block policy')
            if start < len(stages):
                packet['v3_after'] = start
            version = 4
            packet['after'] = len(stages)
        if z_cycles and version == 4:
            version = 5
            packet['z_after'] = len(stages)
    packet['schema'] = BOUND_V6 if version == 6 and not legacy else f'portsearch-mixed-v{version}'
    engine = Mixed(p, limit, workers, version=version)
    if schema == BOUND_V6:
        engine._saved = stored
    engine._legacy = legacy
    return engine, packet
