"""Additional z exclusions after removing pure type-4 cycles.

Contract a z string from type 3 to type 1 with k internal type-4
vertices. Identifying its ends by their y and x parents gives an arc.
A monochromatic cycle (constant k) forces y = x z^(-k-1) under TF.
The protected root covers k=0 and the even-exponent rule covers odd k.
All counts are for named z ports only, before multiplying by w or names.
"""

from collections import Counter, defaultdict
from functools import cache, lru_cache
from math import factorial, isqrt, perm


def _strings(left, blocks):
    # Match the exterior ends, then order and weakly distribute the
    # remaining distinct internal blocks among the resulting strings.
    if not left:
        return int(not blocks)
    return left * factorial(left + blocks - 1)


@lru_cache(maxsize=256)
def _coefficients(left, d):
    # For one color, the signed cycle covers on j chosen parents sum to
    # (-1)^j det(ones(j,j)). Hence only one loop per color survives.
    # j distinct colors need at least 0+1+3+...+(2j-3) = (j-1)^2 blocks.
    limit = min(left, 1 + isqrt(d))
    subsets = [Counter() for _ in range(limit + 1)]
    subsets[0][0] = 1
    for k in (0, *range(1, d + 1, 2)):
        for j in range(limit, 0, -1):
            for used, count in subsets[j-1].items():
                if used + k <= d:
                    subsets[j][used+k] += count
    return tuple((-1)**(j+1) * sum(count * perm(d, used) * _strings(left-j, d-used)
                                 for used, count in subsets[j].items())
                 for j in range(1, limit + 1))


@lru_cache(maxsize=4096)
def full_cut(a, e, d, common):
    """Count pure-acyclic z permutations excluded by any eligible length."""
    if not common:
        return 0
    return sum(coefficient * perm(common, j)
               for j, coefficient in enumerate(_coefficients(a+e, d), 1) if j <= common)


def _add(u, v, limits):
    result = tuple(x+y for x, y in zip(u, v))
    if all(x <= limit for x, limit in zip(result, limits)):
        return result


def _minors(blocks):
    """Signed permutations of contracted paths, by internal block usage.

    Indeterminates mark *sizes*, not identities. The final falling factorials
    assign distinct physical blocks globally, including across colors.
    """
    sizes = tuple(blocks)
    limits = tuple(blocks.values())
    capacity = sum(size*n for size, n in blocks.items())
    unit = {(0,)*len(sizes): 1}

    @cache
    def strings(gap):
        if not gap:
            return unit
        result = Counter()
        for i, size in enumerate(sizes):
            if size > gap:
                break
            for usage, coefficient in strings(gap-size).items():
                if usage[i] < limits[i]:
                    result[usage[:i]+(usage[i]+1,)+usage[i+1:]] += coefficient
        return result

    @cache
    def minor(gaps, ends):
        # (-1)^j det(strings(gaps[i]-ends[j])). The minus sign per
        # row turns permutation sign into (-1)^(number of cycles).
        if not gaps:
            return unit
        if not 0 <= sum(gaps)-sum(ends) <= capacity:
            return {}
        result = Counter()
        for i, end in enumerate(ends):
            gap = gaps[0]-end
            if not 0 <= gap <= capacity:
                continue
            sign = 1 if i % 2 else -1
            for v, c in minor(gaps[1:], ends[:i]+ends[i+1:]).items():
                for u, b in strings(gap).items():
                    usage = _add(u, v, limits)
                    if usage is not None:
                        result[usage] += sign*b*c
        return {key: value for key, value in result.items() if value}

    return minor


def _color(k, free, fixed, minor):
    # A row needs k-a more internal vertices and a column supplies b of
    # them. Equal a's or equal b's give a zero determinant. Enumerate only
    # distinct rows and columns, merging paths of identical endpoint type.
    options = [(a, b, i, 1) for i, (a, b) in enumerate(free) if max(a, b) <= k]
    options.extend((a, b, None, n) for (a, b), n in fixed.items() if max(a, b) <= k)
    terms = Counter()
    used = [0]*len(free)

    def choose(start, gaps, ends, weight):
        for i in range(start, len(options)):
            a, b, index, n = options[i]
            if k-a in gaps or b in ends:
                continue
            rows, cols = gaps+(k-a,), ends+(b,)
            if index is not None:
                used[index] = 1
            for usage, value in minor(rows, cols).items():
                terms[(len(rows), *used, *usage)] += weight*n*value
            choose(i+1, rows, cols, weight*n)
            if index is not None:
                used[index] = 0

    choose(0, (), (), 1)
    return terms


@lru_cache(maxsize=16384)
def _partial(left, internal, isolated, paths):
    # An isolated parent may participate in any color, but only once.
    # A nonempty fixed path belongs to exactly one color. Its multiplicity
    # is local to _color; the other two resources are shared across colors.
    if not paths and all(pair == (0, 0) for pair in isolated) and all(t == 1 for t in internal):
        return full_cut(len(isolated), left-len(isolated), len(internal), len(isolated))
    fixed = defaultdict(Counter)
    for k, a, b in paths:
        fixed[k][a, b] += 1
    free = Counter(isolated)
    blocks = Counter(internal)
    minor = _minors(blocks)
    limits = (left, *free.values(), *blocks.values())
    colors = set(fixed)
    if free:
        bound = sum(internal) + max(a for a, _ in free) + max(b for _, b in free)
        colors.add(0)
        colors.update(range(1, bound+1, 2))
    counts = {(0,)*len(limits): 1}
    for k in sorted(colors):
        terms = _color(k, free, fixed[k], minor)
        product = Counter(counts)
        for u, c in terms.items():
            for v, b in counts.items():
                usage = _add(u, v, limits)
                if usage is not None:
                    product[usage] += b*c
        counts = product
    excluded = 0
    for usage, coefficient in counts.items():
        if not usage[0] or not coefficient:
            continue
        for n, taken in zip(limits[1:], usage[1:]):
            coefficient *= perm(n, taken)
        remaining = len(internal)-sum(usage[1+len(free):])
        excluded -= coefficient * _strings(left-usage[0], remaining)
    return excluded


def partial_cut(layout, record):
    """Count additional pure-acyclic exclusions under a partial z injection."""
    p = layout.profile
    e, d = p.inventory[0], p.inventory[4]
    x, y = layout.key(record)
    common = set(x).intersection(y)
    if not common:
        return 0
    sources, targets = layout.sources[1], layout.targets[1]
    nxt = {s: t for s, t in zip(record[-len(targets):], targets) if s != 255}
    if not nxt:
        return full_cut(p.a, e, d, len(common))

    # Contract each fixed z path once. It either joins two exterior ports,
    # extends a free end, or forms an unattached block of type-4 vertices.
    four = set(sources[e+p.a:])
    starts = set(sources).difference(nxt.values())
    prefix, complete = {}, {}
    suffix = {t: 0 for t in set(targets).difference(four, nxt.values())}
    internal = []
    visited = 0
    for s in starts:
        t, k = s, int(s in four)
        while t in nxt:
            t = nxt[t]
            k += t in four
        visited += k
        if s in four:
            if t in four:
                internal.append(k)
            else:
                suffix[t] = k
        elif t in four or t == s:
            prefix[s] = k
        else:
            complete[s] = t, k
    if visited != d:
        return 0  # A fixed pure z cycle leaves no pure-acyclic completions.
    left = len(prefix)
    pure = _strings(left, len(internal))
    if not pure:
        return 0

    # A complete string links the y parent of its source to the x parent
    # of its target. Keep fixed paths with *both* exterior ends available.
    x_port = dict(zip(x, targets[:p.a]))
    y_port = dict(zip(y, sources[e:e+p.a]))
    incoming = {x_port[i]: i for i in common}
    arcs = defaultdict(dict)
    isolated = []
    for i in common:
        s, t = y_port[i], x_port[i]
        if s in complete:
            end, k = complete[s]
            if end in incoming and (not k or k % 2):
                arcs[k][i] = incoming[end]
        elif t in suffix:
            isolated.append((prefix[s], suffix[t]))
    paths = []
    for k, links in arcs.items():
        for start in links.keys() - links.values():
            end = start
            while end in links:
                end = links.pop(end)
            s, t = y_port[end], x_port[start]
            if s in prefix and t in suffix:
                paths.append((k, prefix[s], suffix[t]))
        if links:
            return pure  # A forbidden monochromatic cycle is already fixed.
    return _partial(left, tuple(sorted(internal)), tuple(sorted(isolated)), tuple(sorted(paths)))


@lru_cache(maxsize=256)
def _subset_table(left, d, allow_zero):
    colors = (*((0,) if allow_zero else ()), *range(1, d+1, 2))
    limit = min(left, len(colors))
    subsets = [Counter() for _ in range(limit+1)]
    subsets[0][0] = 1
    for k in colors:
        for j in range(limit, 0, -1):
            for used, count in list(subsets[j-1].items()):
                if used+k <= d:
                    subsets[j][used+k] += count
    return tuple(dict(s) for s in subsets)


@lru_cache(maxsize=16384)
def dual_full_cut(left, d, f, g, allow_rev_zero):
    """Count pure-acyclic z permutations excluded by forward (1/3) or reverse (0/6) z chains."""
    if not f and not g:
        return 0
    sub_f = _subset_table(left, d, True)
    sub_g = _subset_table(left, d, allow_rev_zero)
    total = 0
    for j1 in range(min(f+1, len(sub_f))):
        pf = perm(f, j1)
        for j2 in range(min(g+1, len(sub_g))):
            if not (1 <= j1+j2 <= left):
                continue
            pg = perm(g, j2)
            sign = 1 if (j1+j2) % 2 else -1
            inner = 0
            for u1, c1 in sub_f[j1].items():
                for u2, c2 in sub_g[j2].items():
                    u = u1+u2
                    if u <= d:
                        inner += c1*c2*perm(d, u)*_strings(left-j1-j2, d-u)
            total += sign*pf*pg*inner
    return total


@lru_cache(maxsize=16384)
def _partial_dual(left, internal, iso_f, paths_f, iso_g, paths_g, allow_rev_zero):
    if (not paths_f and not paths_g and all(pair == (0, 0) for pair in iso_f) and
            all(pair == (0, 0) for pair in iso_g) and all(t == 1 for t in internal)):
        return dual_full_cut(left, len(internal), len(iso_f), len(iso_g), allow_rev_zero)
    fixed_f, fixed_g = defaultdict(Counter), defaultdict(Counter)
    for k, a, b in paths_f:
        fixed_f[k][a, b] += 1
    for k, a, b in paths_g:
        fixed_g[k][a, b] += 1
    free_f, free_g = Counter(iso_f), Counter(iso_g)
    blocks = Counter(internal)
    minor = _minors(blocks)
    nf, ng = len(free_f), len(free_g)
    limits = (left, *free_f.values(), *free_g.values(), *blocks.values())
    colors_f = set(fixed_f)
    if free_f:
        bound = sum(internal)+max(a for a, _ in free_f)+max(b for _, b in free_f)
        colors_f.add(0)
        colors_f.update(range(1, bound+1, 2))
    colors_g = set(fixed_g)
    if free_g:
        bound = sum(internal)+max(a for a, _ in free_g)+max(b for _, b in free_g)
        if allow_rev_zero:
            colors_g.add(0)
        colors_g.update(range(1, bound+1, 2))
    counts = {(0,)*len(limits): 1}
    z_g = (0,)*ng
    z_f = (0,)*nf
    for k in sorted(colors_f):
        terms = _color(k, free_f, fixed_f[k], minor)
        product = Counter(counts)
        for u, c in terms.items():
            u_full = (u[0], *u[1:1+nf], *z_g, *u[1+nf:])
            for v, b in counts.items():
                usage = _add(u_full, v, limits)
                if usage is not None:
                    product[usage] += b*c
        counts = product
    for k in sorted(colors_g):
        terms = _color(k, free_g, fixed_g[k], minor)
        product = Counter(counts)
        for u, c in terms.items():
            u_full = (u[0], *z_f, *u[1:1+ng], *u[1+ng:])
            for v, b in counts.items():
                usage = _add(u_full, v, limits)
                if usage is not None:
                    product[usage] += b*c
        counts = product
    excluded = 0
    for usage, coefficient in counts.items():
        if not usage[0] or not coefficient:
            continue
        for n, taken in zip(limits[1:], usage[1:]):
            coefficient *= perm(n, taken)
        remaining = len(internal)-sum(usage[1+nf+ng:])
        excluded -= coefficient*_strings(left-usage[0], remaining)
    return excluded


def dual_partial_cut(layout, record):
    """Count pure-acyclic exclusions from both forward and reverse z chains under partial z."""
    p = layout.profile
    e, a, b, _, d, _, _ = p.inventory
    allow_rev_zero = p.protect_yxz
    n = p.selected
    x0, x1 = record[:e], record[e:e+a]
    y3, y6 = record[n+b:n+b+a], record[2*n-e:2*n]
    common_f = set(x1).intersection(y3)
    common_g = set(x0).intersection(y6)
    if not common_f and not common_g:
        return 0
    sources, targets = layout.sources[1], layout.targets[1]
    nxt = {s: t for s, t in zip(record[-len(targets):], targets) if s != 255}
    if not nxt:
        return dual_full_cut(a+e, d, len(common_f), len(common_g), allow_rev_zero)

    four = set(sources[e+a:])
    starts = set(sources).difference(nxt.values())
    prefix, complete = {}, {}
    suffix = {t: 0 for t in set(targets).difference(four, nxt.values())}
    internal = []
    visited = 0
    for s in starts:
        t, k = s, int(s in four)
        while t in nxt:
            t = nxt[t]
            k += t in four
        visited += k
        if s in four:
            if t in four:
                internal.append(k)
            else:
                suffix[t] = k
        elif t in four or t == s:
            prefix[s] = k
        else:
            complete[s] = t, k
    if visited != d:
        return 0
    left = len(prefix)
    pure = _strings(left, len(internal))
    if not pure:
        return 0

    def extract(common, src_map, dst_map, allow_zero):
        incoming = {dst_map[i]: i for i in common}
        arcs = defaultdict(dict)
        isolated = []
        for i in common:
            s, t = src_map[i], dst_map[i]
            if s in complete:
                end, k = complete[s]
                if end in incoming and ((not k and allow_zero) or k % 2):
                    arcs[k][i] = incoming[end]
            elif t in suffix:
                isolated.append((prefix[s], suffix[t]))
        paths = []
        for k, links in arcs.items():
            for start in links.keys()-links.values():
                end = start
                while end in links:
                    end = links.pop(end)
                s, t = src_map[end], dst_map[start]
                if s in prefix and t in suffix:
                    paths.append((k, prefix[s], suffix[t]))
            if links:
                return None, None, True
        return tuple(sorted(isolated)), tuple(sorted(paths)), False

    iso_f, paths_f, hit_f = extract(
        common_f, dict(zip(y3, sources[e:e+a])), dict(zip(x1, targets[:a])), True)
    if hit_f:
        return pure
    iso_g, paths_g, hit_g = extract(
        common_g, dict(zip(x0, sources[:e])), dict(zip(y6, targets[a+d:])), allow_rev_zero)
    if hit_g:
        return pure
    return _partial_dual(left, tuple(sorted(internal)), iso_f, paths_f, iso_g, paths_g, allow_rev_zero)
