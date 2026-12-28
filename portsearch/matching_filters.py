"""Optional upfront girth clauses from paths entirely in the fixed graph."""

from .model import INV, POS, TYPES


def girth_guards(graph, girth, *, max_probes=200000):
    """Return checked-form singleton proposals and charged adjacency probes.

    This is only a producer. A reached probe limit returns fewer guards, never
    an infeasibility claim. All paths use fixed edges; prospective edges are
    not used to justify other proposals.
    """
    if type(girth) is not int or girth < 1:
        raise ValueError("Invalid girth")
    if type(max_probes) is not int or max_probes < 0:
        raise ValueError("Invalid girth probe budget")
    if girth == 1:
        return [], 0
    cache, cuts, probes = {}, [], 0
    for label in POS:
        targets = [v for v, t in enumerate(graph.types) if INV[label] in TYPES[t] and graph.adj[v][INV[label]] < 0]
        for source, typ in enumerate(graph.types):
            if label not in TYPES[typ] or graph.adj[source][label] >= 0:
                continue
            if source not in cache:
                paths = {source: ([], [source])}
                pending = [source]
                for current in pending:
                    labels, vertices = paths[current]
                    if len(labels) >= girth - 2:
                        continue
                    for signed in range(8):
                        if probes == max_probes:
                            return cuts, probes
                        probes += 1
                        target = graph.adj[current][signed]
                        if target >= 0 and target not in paths:
                            paths[target] = (labels + [signed], vertices + [target])
                            pending.append(target)
                cache[source] = paths
            for target in targets:
                if target not in cache[source]:
                    continue
                labels, vertices = cache[source][target]
                cuts.append({"guard": [[label, source, target]], "certificate": {
                    "kind": "girth", "labels": [label] + [INV[a] for a in reversed(labels)],
                    "vertices": [source] + list(reversed(vertices)),
                }})
    return cuts, probes
