"""Checked selected-orbit census and bounded extensions for odd B profiles.

A proof stage consumes a deterministic prefix of unused attachment ordinals
and/or previous OPEN records. Only the original charts and proofs persist:
replay reconstructs the residual FIFO, including partially assigned w/z ports.
"""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from hashlib import sha256
import gzip
import json
from math import comb, factorial, perm
from pathlib import Path
import shutil
import sys
import tempfile
from time import perf_counter
import zlib

from .extension_campaign import _native, _publish, _read_gzip
from .selected import charts
from .selected_regions import Profile, acyclic, partition, skipped
from .selected_verify import check
from .skeleton_campaign import _lock
from .support import _build_native
from .z_cycles import dual_full_cut, dual_partial_cut, full_cut, partial_cut
from .words import canonical_json

_AUTO_STAGES = 4
_AUTO_BATCH = 32_000
_AUTO_CHARTS = 550_000
_AUTO_REPLAY_MIB = 256


def _checker():
    return _build_native('extension_check', 'profile-check', flags=('-DPORTSEARCH_PROFILE',))


def _scope(p):
    return {'schema': 'portsearch-selected-v1', 'inventory': list(p.inventory),
            'field': 'F2', 'marking': 'phase41', 'connectivity': 'any',
            'girth': 1, 'goal': 'TF_and_D_nonzero'}


def _catalogue(p, path, budget, scratch, z_cycles=False, *, expected_active=None, staged=None):
    # Generator order is used only for continuation. An arbitrary collection
    # of checked non-isomorphic charts is a valid partial partition.
    raw = scratch / 'rows'
    keys, active, totals = set(), [], Counter()
    covered = 0
    pairings, patterns = p.attachments, p.patterns

    def admit(row):
        nonlocal covered
        x, y, weight = row
        x, y = tuple(x), tuple(y)
        key = check(p.a, p.c, x, y, weight)
        if key in keys:
            raise ValueError('Repeated selected orbit')
        keys.add(key)
        covered += weight
        rejected, cycles, joins = partition(p, x, y, key)
        totals['internal'] += rejected*weight
        totals['cycles'] += cycles*weight
        totals['joins'] += joins*weight
        if rejected+cycles+joins < pairings:
            active.append((x, y, weight))
            if z_cycles:
                shared = len(set(x).intersection(y))
                totals['z', shared] += (pairings-rejected-cycles-joins)*weight

    parts = sorted(path.parent.glob('charts-*.gz'), key=lambda f:(len(f.name),f.name))
    if path.exists():
        parts.insert(0,path)
    size = 0
    for part in parts:
        expected = path if not keys else path.with_name(f'charts-{len(keys):08}.gz')
        if part != expected or not part.stat().st_size:
            raise ValueError('Missing or empty selected catalogue fragment')
        size += part.stat().st_size
        try:
            with gzip.open(part, 'rb') as f:
                for line in f:
                    row = json.loads(line)
                    if (type(row) is not list or len(row) != 3 or
                            type(row[0]) is not list or type(row[1]) is not list):
                        raise ValueError('Malformed selected orbit')
                    admit(row)
        except (gzip.BadGzipFile, EOFError, zlib.error) as error:
            raise ValueError('Damaged selected catalogue') from error
    old = len(keys)
    if expected_active is not None and len(active) != expected_active:
        raise ValueError('Mixed v6 active chart count differs from the saved catalogue')
    generator = charts(p.a,p.c)
    if budget and covered < patterns:
        # Check continuation order once, even when automatic search grows
        # the catalogue over many batches. Old fragments remain immutable.
        for part in parts:
            with gzip.open(part, 'rb') as prior:
                for line in prior:
                    expected = next(generator, None)
                    if expected is None or line != json.dumps(expected, separators=(',', ':')).encode()+b'\n':
                        raise ValueError('Different selected enumeration order on resume')

    def snapshot():
        if covered > patterns:
            raise ValueError('Selected orbit mass exceeds its universe')
        return active, {'charts': len(keys), 'new_charts': len(keys)-old,
                        'active_charts': len(active), 'patterns': patterns,
                        'patterns_checked': covered, 'unseen_patterns': patterns-covered,
                        'catalogue_bytes': size}, totals

    if not budget or covered >= patterns:
        yield snapshot()
        return
    while covered < patterns:
        target = path if not keys else path.with_name(f'charts-{len(keys):08}.gz')
        with raw.open('wb') as out:
            for _ in range(budget):
                row = next(generator, None)
                if row is None:
                    if covered != patterns:
                        raise ValueError('Incomplete selected generator')
                    break
                admit(row)
                out.write(json.dumps(row, separators=(',', ':')).encode()+b'\n')
                if covered == patterns:
                    break
        if staged is None:
            _publish(raw, target)
            size += target.stat().st_size
        else:
            # Do not publish a new fragment until the old prefix, activation
            # and ordered inputs of all existing stages have been checked.
            staged.append((raw, target))
        yield snapshot()


@lru_cache(maxsize=16384)
def _indices(m, b, rank, ordered):
    # Lexicographic partial permutations or increasing combinations. Bounds
    # depend on counts, not on the absolute names of the free ports.
    available = list(range(m))
    chosen = []
    for i in range(b):
        remaining = b-i-1
        if ordered:
            index, rank = divmod(rank, perm(len(available)-1, remaining))
            chosen.append(available.pop(index))
        else:
            while True:
                block = comb(len(available)-1, remaining)
                head = available.pop(0)
                if rank < block:
                    chosen.append(head)
                    break
                rank -= block
    return tuple(chosen)


class Layout:
    def __init__(self, p):
        self.profile = p
        self.types = [t for t, n in enumerate(p.inventory) for _ in range(n)]
        def vertices(*types):
            return tuple(i for i, t in enumerate(self.types) if t in types)
        self.selected = vertices(1, 3, 5)
        self.targets = vertices(2, 5), vertices(1, 4, 6)
        self.sources = vertices(0, 5, 6), vertices(0, 3, 4)
        self.depth = sum(map(len, self.targets))
        self.width = 2*p.selected+self.depth
        self.free = bytes([255])*self.depth
        self.empty_z = bytes([255])*len(self.targets[1])
        self.pairings = p.attachments
        self.permutations = perm(p.a+p.c, p.b)
        self.names = factorial(p.b)*factorial(p.inventory[0])**2*factorial(p.inventory[4])
        self._tail_mass = lru_cache(maxsize=65536)(self._count_tail)

    def attachment(self, chart, ordinal):
        p = self.profile
        x, y, _ = chart
        left = [v for v in range(p.selected) if v not in x]
        right = [v for v in range(p.selected) if v not in y]
        r, s = divmod(ordinal, self.permutations)
        xs = tuple(left[i] for i in _indices(len(left), p.b, r, False))
        ys = tuple(right[i] for i in _indices(len(right), p.b, s, True))
        if skipped(p, x, y, xs, ys):
            return None
        incoming = (*[v for v in left if v not in xs], *x, *xs, *ys, *y,
                    *[v for v in right if v not in ys])
        return bytes(self.selected[u] for u in incoming)+self.free

    def key(self, record):
        p = self.profile
        j, k = p.inventory[0], p.selected+p.b
        return record[j:j+p.a], record[k:k+p.a]

    def dual_shared(self, record):
        p = self.profile
        e, a, b, n = p.inventory[0], p.a, p.b, p.selected
        f = len(set(record[e:e+a]).intersection(record[n+b:n+b+a]))
        g = len(set(record[:e]).intersection(record[2*n-e:2*n]))
        return f, g

    def mass(self, record):
        return self._tail_mass(record[len(self.selected)*2:])

    def _count_tail(self, tail):
        pos = 0
        mass = self.names
        for targets, sources in zip(self.targets, self.sources):
            slots = tail[pos:pos+len(targets)]
            pos += len(targets)
            used = {u: t for u, t in zip(slots, targets) if u != 255}
            returning = 0
            for u, t in zip(slots, targets):
                if u != 255:
                    continue
                while t in used:
                    t = used[t]
                returning += t in sources
            n = len(sources)-len(used)
            m = len(targets)-len(used)
            mass *= acyclic(n, m, returning, m)
        return mass


class Frontier:
    def __init__(self, p, active, scratch):
        self.layout = Layout(p)
        self.active = active
        self.indices = [0]*len(active)
        self.position = 0
        self.queue = scratch / 'fifo'
        self.queue.touch()
        self.consumed = 0
        self.tail = p.tail
        self.weights = {}
        self.scanned = self.offered = self.closed = self.visited = 0
        self.pending = 0
        self.times = Counter()
        self.stats = Counter()
        self.mixed = None
        self.z_cut = 0
        self.z_prune = False
        self.z_dual = False
        self.z_empty = 0
        self.z_factor = {}
        self.z_total = acyclic(len(self.layout.sources[1]), len(self.layout.targets[1]),
                               p.inventory[4], len(self.layout.targets[1]))

    def z_tail(self, x, y):
        return self.tail // self.z_total * self.z_factor[len(set(x).intersection(y))]

    def z_tail_fg(self, f, g):
        p = self.layout.profile
        return self.tail // self.z_total * dual_full_cut(
            p.a+p.inventory[0], p.inventory[4], f, g, p.protect_yxz)

    def z_tail_record(self, record):
        return self.z_tail_fg(*self.layout.dual_shared(record))

    def z_mass(self, record, mass):
        # z cannot be assigned until w is complete. Before then, every
        # acyclic w extension has precisely the same z exclusions.
        if self.z_dual:
            if record.endswith(self.layout.empty_z):
                p = self.layout.profile
                f, g = self.layout.dual_shared(record)
                return mass // self.z_total * dual_full_cut(
                    p.a+p.inventory[0], p.inventory[4], f, g, p.protect_yxz)
            cut = self.layout.names * dual_partial_cut(self.layout, record)
            if not 0 <= cut <= mass:
                raise ValueError('Invalid partial z exclusion')
            return cut
        if record.endswith(self.layout.empty_z):
            x,y = self.layout.key(record)
            return mass // self.z_total * self.z_factor[len(set(x).intersection(y))]
        cut = self.layout.names * partial_cut(self.layout, record)
        if not 0 <= cut <= mass:
            raise ValueError('Invalid partial z exclusion')
        return cut

    def credit_z(self, record, weight, mass):
        cut = self.z_mass(record, mass)
        self.z_cut += weight*cut
        if cut == mass:
            self.z_empty += 1
            return True
        return False

    def prune_z(self, scratch):
        # Legacy streams still consume their original FIFO. Compact once
        # at the saved boundary, never before a historical stage.
        self.z_prune = True
        if not self.z_empty:
            return
        filtered = scratch / 'z-live'
        kept = 0
        with filtered.open('wb') as out:
            for record, _ in self.previous(self.pending):
                mass = self.layout.mass(record)
                if self.z_mass(record, mass) < mass:
                    out.write(record)
                    kept += 1
        self.queue = filtered
        self.consumed = 0
        self.pending = kept
        self.z_empty = 0

    def original(self, index, cursor):
        # A cyclic shift is a bijection on each chart's rank interval.
        ordinal = (cursor + 2654435761*index) % self.layout.pairings
        chart = self.active[index]
        record = self.layout.attachment(chart, ordinal)
        if record is not None:
            return record, chart[2]

    def previous(self, refine):
        width = self.layout.width
        with self.queue.open('rb') as f:
            f.seek(self.consumed*width)
            for _ in range(refine):
                record = f.read(width)
                if len(record) != width:
                    raise ValueError('Truncated previous frontier')
                yield record, self.weights[self.layout.key(record)]
        self.consumed += refine
        self.pending -= refine

    def tasks(self, span, count, refine):
        layout = self.layout
        if span > len(self.active) or refine > self.pending or (not span and count):
            raise ValueError('Selected stage has no such inputs')
        if not (count or refine):
            raise ValueError('Empty extension stage')
        used = self.scanned if span == len(self.active) else sum(self.indices[:span])
        if count > span*layout.pairings-used:
            raise ValueError('Attachment request exceeds the remaining prefix')
        if refine:
            yield from self.previous(refine)
        if not count:
            return
        self.scanned += count
        rows = self._attachments(span, count)
        if self.mixed:
            rows = self.mixed.remaining(layout, rows)
        for record, weight in rows:
            self.offered += 1
            self.weights[layout.key(record)] = weight
            yield record, weight

    def _attachments(self, span, count):
        layout = self.layout
        forced = self.mixed.forced_indices if self.mixed else ()
        # A pure cycle may erase an entire chart, including billions of
        # otherwise distinct ranks. Keep the same round-robin cursor even
        # when only flow-excluded charts remain in the requested prefix.
        for step in range(count):
            if forced and step % span == 0 and count-step >= span:
                live = [i for i in range(span) if self.indices[i] < layout.pairings]
                if all(i in forced for i in live):
                    self._skip_flow(live, span, count-step)
                    return
            for _ in range(span):
                index = self.position % span
                self.position = (index+1) % span
                if self.indices[index] < layout.pairings:
                    break
            else:
                raise ValueError('Attachment cursor would wrap')
            if index in forced:
                self.indices[index] += 1
                self.mixed.bypassed += 1
                continue
            item = self.original(index, self.indices[index])
            self.indices[index] += 1
            if item is not None:
                yield item

    def _skip_flow(self, live, span, remaining):
        live.sort(key=lambda i: (i-self.position) % span)
        self.mixed.bypassed += remaining
        while remaining:
            rounds, extra = divmod(remaining, len(live))
            if not rounds:
                for i in live[:extra]:
                    self.indices[i] += 1
                self.position = (live[extra-1]+1) % span
                break
            rounds = min(rounds, self.layout.pairings-max(self.indices[i] for i in live))
            for i in live:
                self.indices[i] += rounds
            self.position = (live[-1]+1) % span
            remaining -= rounds*len(live)
            live = [i for i in live if self.indices[i] < self.layout.pairings]

    def stage(self, path, tmp, workers, request=None):
        start = perf_counter()
        if request is None:
            proof = tmp / 'stored'
            _read_gzip(path, proof)
            stream = proof.open('rb')
        else:
            proof = tmp / 'new'
            stream = proof.open('wb')
        header = self.layout.profile.native_header()
        checker = _checker()
        with stream, self.queue.open('ab') as pending:
            version = [self.mixed.limit] if self.mixed else []
            if self.mixed and self.mixed.version > 1:
                version.append(self.mixed.version if self.z_prune else min(4,self.mixed.version))
            count_z = self.mixed and self.mixed.version in (5, 6)
            if self.mixed and self.mixed.version >= 6:
                mode = 'profile-v2'
            elif self.mixed and self.mixed.version >= 3:
                mode = 'profile-flow'
            else:
                mode = 'profile'
            binding = self.mixed.binding if self.mixed else None
            if request is not None:
                span, count, refine, options = request
                fields = [span, count, refine, *version]
                producer = _build_native('extension_search', 'extension-search')
            else:
                fields = json.loads(stream.readline())
                if binding:
                    if type(fields) is not list or len(fields) != 4+len(version):
                        raise ValueError('Missing ordered input binding for mixed v6 stage')
                    saved_inputs = fields.pop()
                if (type(fields) is not list or len(fields) != 3+len(version) or fields[3:] != version or
                        any(type(v) is not int or v < 0 for v in fields)):
                    raise ValueError('Invalid selected stage header')
                span, count, refine = fields[:3]
            body = stream.tell()
            available = proof.stat().st_size-body if request is None else None
            if binding:
                # Only the fixed-width ordered records follow this prefix.
                # Worker count and proof packetization are deliberately absent.
                scope = [binding['schema'], binding['predicate'], self.layout.profile.inventory, fields]
                ordered = sha256(canonical_json(scope).encode('ascii'))
            inputs = self.tasks(span, count, refine)
            groups = []
            # Split the input into contiguous parts. Each proof is a sequence
            # of self-delimiting trees; worker count need not match on replay.
            workers = min(workers, max(1, count+refine))
            # Most raw ranks can disappear in the mixed filter. Use short
            # contiguous packets so those remaining reach multiple workers.
            packets = workers*16 if workers > 1 else 1
            capacity = max(1, (count+refine+packets-1)//packets)
            for i in range(packets):
                tasks = tmp / f'tasks-{i}'
                meta = []
                with tasks.open('wb') as f:
                    f.write(header)
                    for _ in range(capacity):
                        item = next(inputs, None)
                        if item is None:
                            break
                        record, weight = item
                        if available is not None:
                            if not available:
                                raise ValueError('Missing extension proof tree')
                            available -= 1
                        f.write(record)
                        if binding:
                            ordered.update(record)
                        bound = self.layout.mass(record) if refine else self.tail
                        if count_z:
                            cut = self.z_mass(record, bound)
                            self.z_cut -= weight*cut
                            if cut == bound:
                                self.z_empty -= 1
                        meta.append((weight, bound))
                if meta:
                    groups.append((i, tasks, meta))
                else:
                    break
            if next(inputs, None) is not None:
                raise ValueError('Extra frontier work')
            if binding:
                if request is None and saved_inputs != ordered.hexdigest():
                    raise ValueError('Mixed v6 ordered extension inputs changed; refusing proof replay')
                fields.append(ordered.hexdigest())
            if request is not None:
                stream.write(canonical_json(fields).encode('ascii')+b'\n')
                body = stream.tell()
            prepared = perf_counter()
            self.times['prepare'] += prepared-start

            def discover(group):
                i, tasks, _ = group
                packet = tmp / f'proof-{i}'
                stats = json.loads(_native([producer, tasks, *map(str, options), mode], packet))
                return packet, stats

            # Replay the concatenation as a single stream. The verifier derives
            # both the remaining mass per input and the actual OPEN records.
            if len(groups) == 1:
                joined = groups[0][1]
            else:
                joined = tmp / 'input'
                with joined.open('wb') as out:
                    out.write(header)
                    for _, tasks, _ in groups:
                        with tasks.open('rb') as part:
                            part.seek(len(header))
                            shutil.copyfileobj(part, out)
            if request is not None:
                with ThreadPoolExecutor(max_workers=workers) as pool:
                    for packet, stats in pool.map(discover, groups):
                        self.stats.update(stats)
                        with packet.open('rb') as part:
                            shutil.copyfileobj(part, stream)
                stream.flush()
            proposed = perf_counter()
            self.times['discovery_and_io'] += proposed-prepared
            counts, opened = tmp / 'counts', tmp / 'open'
            # The subprocess inherits the OS descriptor position. A buffered
            # readline here would skip any proof bytes prefetched with the header.
            with proof.open('rb', buffering=0) as reader:
                reader.seek(body)
                _native([checker, joined, opened, mode], counts, reader)
            residue = 0
            with counts.open('rb') as f:
                for _, _, meta in groups:
                    for weight, bound in meta:
                        n = int(f.readline())*self.layout.names
                        if not 0 <= n <= bound:
                            raise ValueError('Native count exceeds selected scope')
                        self.closed += weight*(bound-n)
                        residue += weight*n
                        self.visited += 1
                if f.read(1):
                    raise ValueError('Extra native counts')
            with opened.open('rb') as f:
                while record := f.read(self.layout.width):
                    if len(record) != self.layout.width:
                        raise ValueError('Incomplete native frontier')
                    weight = self.weights[self.layout.key(record)]
                    mass = self.layout.mass(record)
                    residue -= weight*mass
                    if count_z and self.credit_z(record,weight,mass) and self.z_prune:
                        self.z_empty -= 1
                        continue
                    self.pending += 1
                    pending.write(record)
            if residue:
                raise ValueError('Extension record mass disagrees with proof replay')
            self.times['verify'] += perf_counter()-proposed
        if request is not None:
            before = perf_counter()
            _publish(proof, path)
            self.times['publish'] += perf_counter()-before
        # Reclaim consumed prefixes without rewriting the active suffix
        # every round. The FIFO is disposable; only checked stages persist.
        if self.consumed >= max(100000, self.pending):
            compact = tmp / 'compact'
            with self.queue.open('rb') as src, compact.open('wb') as dst:
                src.seek(self.consumed*self.layout.width)
                shutil.copyfileobj(src,dst)
            compact.replace(self.queue)
            self.consumed = 0


def campaign(state, profile, *, audit=False, workers=1, chart_budget=10000, attachments=1000,
             refine=0, splits=0, effort=5, table_rows=0, block_edges=None, joint_relators=False,
             z_cycles=False, dual_z=False, automatic=False):
    """Run one manual round or a bounded automatic search with replay on closure."""
    start = perf_counter()
    report = _pass(state, profile, audit=audit, workers=workers, chart_budget=chart_budget,
                   attachments=attachments, refine=refine, splits=splits, effort=effort,
                   table_rows=table_rows, block_edges=block_edges, joint_relators=joint_relators,
                   z_cycles=z_cycles, dual_z=dual_z, automatic=automatic)
    if automatic and not report['open_named']:
        verified = campaign(state, profile, audit=True, workers=workers)
        if verified['exclusions'] != report['exclusions'] or verified['stages'] != report['stages']:
            raise ValueError('Published campaign changed before final replay')
        verified['replay_seconds'] = verified['elapsed_seconds']
        verified['elapsed_seconds'] = perf_counter()-start
        verified['search'] = {key: report[key] for key in
                              ('new_charts','native','extension_seconds','census_seconds','elapsed_seconds')}
        return verified
    if automatic:
        report['elapsed_seconds'] = perf_counter()-start
    return report


def _pass(state, profile, *, audit, workers, chart_budget, attachments, refine, splits,
          effort, table_rows, block_edges, joint_relators, z_cycles, dual_z, automatic):
    from .cli import _write_checkpoint
    p = profile
    if not isinstance(p, Profile) or type(audit) is not bool:
        raise ValueError('Expected an odd selected profile')
    budgets = workers, chart_budget, attachments, refine, splits, effort, table_rows
    if (any(type(v) is not int or v < 0 for v in budgets) or not workers or
            effort > 40 or table_rows > 65535 or splits >= 2**64):
        raise ValueError('Invalid selected search budget')
    if not audit and (attachments or refine):
        p.native_header()
    if any(type(x) is not bool for x in (joint_relators,z_cycles,dual_z,automatic)) or (
            audit and (block_edges is not None or joint_relators or z_cycles or dual_z or automatic)):
        raise ValueError('Audit cannot change symbolic coverage')
    # Keep the JSON contract numeric and exact. Never disable the interpreter's
    # integer conversion guard globally, especially during untrusted replay.
    limit = sys.get_int_max_str_digits()
    if limit and (sum(p.inventory) > 2*limit or p.raw >= 10**limit):
        raise ValueError('Selected counts exceed the JSON decimal budget; raise -X int_max_str_digits')
    state = Path(state)
    if not audit:
        state.mkdir(parents=True, exist_ok=True)
    with _lock(state, audit), tempfile.TemporaryDirectory() as workdir:
        started = perf_counter()
        scope = _scope(p)
        meta = state / 'selected.json'
        stages = sorted(state.glob('stage-*.gz'), key=lambda f:(len(f.name),f.name))
        proof_bytes = sum(t.stat().st_size for t in stages)
        if automatic and proof_bytes > _AUTO_REPLAY_MIB * 1024**2:
            raise ValueError(
                f'Saved stage proofs exceed the {_AUTO_REPLAY_MIB} MiB automatic replay limit. '
                'Use explicit --charts and --attachments budgets to advance or --audit-only '
                'to verify. Both require replaying the full checkpoint.')
        from .mixed import policy
        mixed, marker = policy(state,p,stages,block_edges,workers,joint_relators,z_cycles,dual_z,
                               automatic,audit=audit)
        count_z = mixed and mixed.version in (5, 6)
        need_v5_z = mixed and (mixed.version == 5 or 'v5_z_after' in marker)
        if not meta.exists() and not audit:
            if any(state.iterdir()):
                raise ValueError('Use an empty directory for a new selected campaign')
            _write_checkpoint(meta, scope)
        if canonical_json(json.loads(meta.read_bytes())) != canonical_json(scope):
            raise ValueError('Wrong selected campaign scope')
        tmp = Path(workdir)
        path = state / 'charts.gz'
        if automatic:
            chart_budget = _AUTO_CHARTS if p.attachments <= 10_000_000 else 50_000
        staged = [] if mixed and mixed.version == 6 and not audit else None
        catalogue = _catalogue(p,path,0 if audit else chart_budget,tmp,bool(mixed and mixed.version == 5),
                               expected_active=marker.get('active_charts') if marker else None, staged=staged)
        active, facts, cuts = next(catalogue)
        catalogue.close()  # One fragment per invocation; release the checked orbit keys.
        census_time = perf_counter()-started
        frontier = Frontier(p, active, tmp)
        if need_v5_z:
            e, a, _, _, d, _, _ = p.inventory
            frontier.z_factor = {h: full_cut(a,e,d,h) for h in range(a+1)}
            if mixed.version == 5:
                frontier.z_cut = sum(cuts['z',h]*n for h,n in frontier.z_factor.items()) * (
                    frontier.tail // frontier.z_total)
        # Historical upgrades retain prior input streams until their saved
        # boundaries. Only the final policy needs a full symbolic census.
        for i in range(len(stages)+1):
            if mixed and i == marker.get('v3_after'):
                from .mixed import Mixed
                Mixed(p, mixed.limit, workers, version=3).activate(frontier, tmp, filter_only=True)
            if mixed and i == marker.get('v4_after'):
                from .mixed import Mixed
                v_prior = 5 if 'v5_z_after' in marker else 4
                Mixed(p, mixed.limit, workers, version=v_prior).activate(frontier, tmp, filter_only=True)
            if mixed and i == marker.get('v5_z_after'):
                frontier.prune_z(tmp)
            if mixed and i == marker['after']:
                if mixed.version >= 6:
                    frontier.z_dual = True
                    frontier.z_prune = False
                mixed.activate(frontier, tmp)
            if count_z and i == marker['z_after']:
                frontier.prune_z(tmp)
            if mixed and not audit and i == len(stages):
                if mixed.binding:
                    updated = {**marker, **mixed.binding}
                    policy_path = state/'blocks.json'
                    committed = False
                    try:
                        for raw, target in staged:
                            _publish(raw, target)
                            facts['catalogue_bytes'] += target.stat().st_size
                        if updated != marker:
                            _write_checkpoint(policy_path, updated)
                        committed = True
                    finally:
                        # A failure after checkpoint rename (directory fsync)
                        # must not remove a fragment the new marker references.
                        if not committed and staged and (
                                not policy_path.exists() or json.loads(policy_path.read_bytes()) != updated):
                            staged[0][1].unlink(missing_ok=True)
                elif i == marker['after'] or i == marker.get('z_after'):
                    _write_checkpoint(state/'blocks.json', marker)
            if i == len(stages):
                break
            packet = stages[i]
            if packet.name != f'stage-{i:08}.gz':
                raise ValueError('Gap in selected extension stages')
            frontier.stage(packet, tmp, 1)
        if automatic:
            # Balance new ranks with revisits. Once the queue grows large,
            # spend most work on proving deeper branches, not opening more.
            batch = min(_AUTO_BATCH, 3200*workers)
            stage_limit = len(stages) + _AUTO_STAGES
            idle = 0
            print(f'Checked {facts["charts"]} charts and {len(stages)} stages; '
                  f'{frontier.pending} OPEN records', file=sys.stderr, flush=True)
            reason = None
        while not audit:
            available = len(active)*p.attachments-frontier.scanned
            if automatic:
                if not facts['unseen_patterns'] and not frontier.pending:
                    residual = (p.patterns*p.attachments-sum(cuts[k] for k in ('internal','cycles','joins')))*p.tail
                    if mixed:
                        residual -= mixed.excluded-mixed.overlap
                    if residual == frontier.closed+frontier.z_cut:
                        break
                if len(stages) >= stage_limit:
                    reason = 'automatic_stage_budget'
                    break
                if min(shutil.disk_usage(state).free,shutil.disk_usage(tmp).free) < 4*1024**3:
                    reason = 'insufficient_free_disk'
                    break
                backlog = frontier.pending > 8*batch
                attachments = batch//2 if backlog else 4*batch
                refine = batch
                effort, splits, table_rows = (8, 8, 128) if backlog or not available else (5, 3, 64)
                before = frontier.closed + frontier.z_cut
                previous = frontier.pending
            count = min(attachments, available)
            advance = min(refine, frontier.pending)
            if count or advance:
                options = (frontier.layout.depth, effort, 0, splits, table_rows)
                new = state / f'stage-{len(stages):08}.gz'
                frontier.stage(new, tmp, workers, (len(active), count, advance, options))
                stages.append(new)
                proof_bytes += new.stat().st_size
                if automatic:
                    gain = frontier.closed + frontier.z_cut - before
                    if gain < 0:
                        raise ValueError('Automatic stage lost checked coverage')
                    print(f'Checked stage {len(stages)}: {frontier.scanned} ranks, '
                          f'{frontier.pending} OPEN records, {gain} newly excluded', file=sys.stderr, flush=True)
                    idle = idle+advance if not count and not gain and previous == frontier.pending else 0
            if not automatic:
                break
            if facts['unseen_patterns']:
                reason = 'automatic_chart_budget'
                break
            if not count and idle >= frontier.pending:
                if frontier.pending:
                    reason = 'unchanged_open_pass'
                break
        total, tail = p.raw, p.tail
        excluded = {'pure_w_z': total-p.patterns*p.attachments*tail,
                    'internal': cuts['internal']*tail, 'type2_cycles': cuts['cycles']*tail,
                    'connected_subgroup': cuts['joins']*tail, 'extensions': frontier.closed}
        if mixed:
            excluded['mixed_blocks'] = mixed.excluded-mixed.overlap
        if count_z:
            if frontier.z_cut < 0:
                raise ValueError('Negative z-cycle remainder')
            excluded['z_chains'] = frontier.z_cut
        remaining = total-sum(excluded.values())
        if remaining < 0 or (not remaining and frontier.pending):
            raise ValueError('Negative or inconsistent remaining mass')
        return {'schema': 'portsearch-selected-audit-v2' if mixed else 'portsearch-selected-audit-v1',
                'scope': scope, **({'mixed': mixed.report()} if mixed else {}),
                'external_theorem': 'Nielsen–Soelberg Theorem 1.4 (support sum and four-term bound)',
                **({'subgroup_theorem': 'Kropholler–Linnell–Moody Theorem 1.4'}
                   if mixed and mixed.version >= 3 and p.a == p.b == p.c else {}),
                'status': 'CHECKED_PARTIAL' if remaining else 'CHECKED_EXCLUDED_IN_SCOPE',
                'raw_named': total, 'checked_excluded': total-remaining, 'open_named': remaining,
                'exclusions': excluded, **facts, 'attachments_per_chart': p.attachments,
                'attachment_ranks_scanned': frontier.scanned, 'attachments_admitted': frontier.offered,
                'unchecked_active_ranks': len(active)*p.attachments-frontier.scanned,
                'extension_inputs': frontier.visited, 'open_extension_records': frontier.pending,
                'stages': len(stages), 'proof_bytes': proof_bytes,
                **({'stop_reason': reason} if automatic and reason else {}),
                'native': dict(frontier.stats), 'extension_seconds': dict(frontier.times),
                'census_seconds': census_time, 'elapsed_seconds': perf_counter()-started}
