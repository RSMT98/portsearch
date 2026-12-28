"""Independent potential-equation proof kernel for scoped support exclusions.

Uses no native producer or SAT solver. The explicit TF-root inference follows
Phase50; the terminal recomputes parity bounds instead of assuming k=2 or that
one collision suffices. External input: Nielsen--Soelberg Theorem 1.4.
"""

from .verify import _fields, _integer, _sequence, _INV, _POS, _TYPES

_D = ((), (1,), (2,), (6,), (0, 6), (1, 6), (0, 2),
      (6, 2), (0, 6, 2), (1, 6, 2))


def verify_support(graph, certificate):
    """Return the original edges needed by a TF-conditional exclusion.

Every original potential may have an arbitrary component prefix. Auxiliary
potentials are freely defined by a D-prefix tree at the given anchor.
"""
    _fields(certificate, ('kind', 'anchor', 'edges', 'steps'), 'Potential support proof')
    if certificate['kind'] != 'potential_support_v1':
        raise ValueError('Unsupported potential support proof')
    size = len(graph.types)
    if size != sum(graph.inventory):
        raise ValueError('Support proofs require the entire named host inventory')
    selected = [v for v, t in enumerate(graph.types) if t in (1, 3, 5)]
    if len(selected) % 2 != 1:
        raise ValueError('The native support goal requires an odd selected host')
    anchor = _integer(certificate['anchor'], 'D anchor', maximum=size-1)
    original_count = sum(len(_TYPES[t]) for t in graph.types) // 2
    edges = {}
    for item in _sequence(certificate['edges'], 'Proof edges'):
        _fields(item, ('id', 'edge'), 'Indexed proof edge')
        index = _integer(item['id'], 'Edge ID', maximum=original_count-1)
        triple = tuple(_integer(v, 'Edge entry') for v in _sequence(item['edge'], 'Edge'))
        if len(triple) != 3 or triple[0] not in _POS or index in edges:
            raise ValueError('Invalid or duplicate proof edge')
        label, source, target = triple
        if source >= size or target >= size or graph.adj[source][label] != target:
            raise ValueError('A proof edge is absent from the source graph')
        edges[index] = triple
    # Build the synthetic tree independently in fixed D-term order.
    prefixes = {(): anchor}
    next_id = original_count
    for word in _D:
        for length in range(1, len(word)+1):
            prefix = word[:length]
            if prefix not in prefixes:
                prefixes[prefix] = size
                edges[next_id] = (prefix[-1], prefixes[prefix[:-1]], size)
                next_id += 1
                size += 1
    endpoints = [prefixes[word] for word in _D]
    classes = list(range(size))
    # Keep explicit equivalence classes, separate from the producer's fold
    # algorithm. A vertex changes class at most floor(log2(size)) times.
    members = [[v] for v in range(size)]
    dependencies = set()

    def vertex(value):
        return _integer(value, 'Potential vertex', maximum=size-1)

    def representative(value):
        return classes[vertex(value)]

    def merge(first, second):
        first, second = representative(first), representative(second)
        # Equal classes are a valid redundant proof step; no nonidentity claim.
        if first == second:
            return
        if len(members[first]) < len(members[second]):
            first, second = second, first
        for i in members[second]:
            classes[i] = first
        members[first].extend(members[second])
        members[second].clear()

    def advance(current, label, index):
        index = _integer(index, 'Path edge ID')
        if index not in edges:
            raise ValueError('A path uses an unlisted original edge')
        positive, source, target = edges[index]
        if label == _INV[positive]:
            source, target = target, source
        elif label != positive:
            raise ValueError('The path label disagrees with its edge')
        # Edge endpoints were checked against the host or allocated in the D tree.
        if classes[source] != current:
            raise ValueError('A path lacks a required potential equality')
        if index < original_count:
            dependencies.add(edges[index])
        return classes[target]

    def trace(start, word, identifiers):
        labels = _sequence(word, 'Path word')
        identifiers = _sequence(identifiers, 'Path edge IDs')
        if len(labels) != len(identifiers):
            raise ValueError('A path must name one edge per letter')
        current = representative(start)
        for label, index in zip(labels, identifiers):
            current = advance(current, _integer(label, 'Path label', maximum=7), index)
        return current

    for step in _sequence(certificate['steps'], 'Potential proof steps'):
        if type(step) is not dict:
            raise ValueError('A potential step must be an object')
        kind = step.get('kind')
        if kind == 'fold':
            _fields(step, ('kind', 'at', 'letter', 'targets', 'edge_ids'), 'Fold')
            targets, ids = _sequence(step['targets'], 'Fold targets'), _sequence(step['edge_ids'], 'Fold edge IDs')
            if len(targets) != 2 or len(ids) != 2:
                raise ValueError('A fold needs two edge witnesses')
            at = representative(step['at'])
            letter = _integer(step['letter'], 'Path label', maximum=7)
            for target, index in zip(targets, ids):
                if advance(at, letter, index) != representative(target):
                    raise ValueError('A fold endpoint is not witnessed')
            merge(*targets)
        elif kind == 'path':
            _fields(step, ('kind', 'start', 'end', 'word', 'edge_ids', 'closed_coordinate'), 'Parallel paths')
            starts, ends, ids = (_sequence(step[key], key) for key in ('start', 'end', 'edge_ids'))
            if len(starts) != 2 or len(ends) != 2 or len(ids) != 2:
                raise ValueError('A parallel proof needs two paths')
            for start, end, path in zip(starts, ends, ids):
                if trace(start, step['word'], path) != representative(end):
                    raise ValueError('A parallel path endpoint is not witnessed')
            closed = _integer(step['closed_coordinate'], 'Closed coordinate', maximum=1)
            if representative(starts[closed]) != representative(ends[closed]):
                raise ValueError('The designated coordinate is not closed')
            merge(starts[1-closed], ends[1-closed])
        elif kind == 'TF_root':
            _fields(step, ('kind', 'cycle', 'words', 'paths'), 'Conditional root')
            cycle, words, paths = (_sequence(step[key], key) for key in ('cycle', 'words', 'paths'))
            length = len(cycle)
            if length < 2 or len(words) != length or len(paths) != length:
                raise ValueError('A TF root needs a complete cyclic orbit of length at least two')
            for j, (word, pair) in enumerate(zip(words, paths)):
                pair = _sequence(pair, 'Root path pair')
                if len(pair) != 2:
                    raise ValueError('A root step needs two literal paths for every orbit point')
                if (trace(cycle[0], word, pair[0]) != representative(cycle[j]) or
                        trace(cycle[1], word, pair[1]) != representative(cycle[(j+1) % length])):
                    raise ValueError('The root orbit equations do not hold')
            # h_(j+1)=g*h_j, g=h_1*h_0^-1 => g^length=1 => g=1 under TF.
            merge(cycle[0], cycle[1])
        else:
            raise ValueError('Unsupported potential proof step')

    def support_bound(terms):
        odd = set()
        for term in terms:
            odd.symmetric_difference_update((representative(term),))
        return len(odd)

    u, d = support_bound(selected), support_bound(endpoints)
    if d > 2 and u + d >= 16:
        raise ValueError('The parity support bounds do not establish an exclusion')
    return sorted(dependencies)
