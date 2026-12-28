"""Proof-producing component reductions for the global odd B goal."""

from itertools import permutations, product

from .constraints import CompiledFilter
from .model import Graph, INV, POS, TYPES
from .rules import discover
from .verify import verify_rejection, verify_rule


def small_odd_component(graph):
    """Find a sealed odd component with at most five formal selected terms."""
    unseen = set(range(len(graph.types)))
    while unseen:
        root = min(unseen)
        unseen.remove(root)
        queue, sealed = [root], True
        for vertex in queue:
            for label in TYPES[graph.types[vertex]]:
                target = graph.adj[vertex][label]
                if target < 0:
                    sealed = False
                elif target in unseen:
                    unseen.remove(target)
                    queue.append(target)
        if sealed and sum(graph.types[v] in (1, 3, 5) for v in queue) in (1, 3, 5):
            return {'kind': 'small_odd_component', 'vertices': sorted(queue)}
    return None


def certify_disconnected_k3():
    """Build a finite cover; failure to find any case proof raises, never closes."""
    from .component_verify import SUPPORT_THEOREM, verify_disconnected_k3
    rules, covers = {}, []
    for a, b, c in ((1, 0, 0), (0, 1, 2)):
        inventory = (a+c-b, a, b, a, 2*a+2*c-3*b, c, a+c-b)
        types = [t for t, n in enumerate(inventory) for _ in range(n)]
        pools = {label: ([v for v, t in enumerate(types) if label in TYPES[t]],
                         [v for v, t in enumerate(types) if INV[label] in TYPES[t]])
                 for label in POS}
        predicate = CompiledFilter(1, rules.values())
        cases = []
        for choices in product(*(permutations(pools[label][1]) for label in POS)):
            graph = Graph(3, types=types)
            for label, targets in zip(POS, choices):
                for source, target in zip(pools[label][0], targets):
                    graph.add_edge(label, source, target)
            certificate = predicate.check(graph)
            if certificate is None:
                for rule in discover(graph, strategy='goals', max_steps=16000):
                    rules[verify_rule(rule)] = rule
                predicate.replace_rules(rules.values())
                certificate = predicate.check(graph)
            if certificate is None:
                raise ValueError('An even component remains unresolved; no disconnected exclusion')
            verify_rejection(graph.dump(), certificate, rules=rules.values())
            cases.append(certificate)
        covers.append({'inventory': list(inventory), 'cases': cases})
    packet = {'schema': 'portsearch-disconnected-k3-v1', 'support_theorem': SUPPORT_THEOREM,
              'rules': list(rules.values()), 'covers': covers}
    verify_disconnected_k3(packet)
    return packet


def generator_power_guards(graph):
    """All x/y cycle guards licensed by the host's formal support bound.

At most five vertices can have both relevant ports when the selected bound
applies, so this finite upfront catalogue stays small. Fixed edges are omitted
from the guard, never from the witness.
"""
    from itertools import combinations
    formal_u = sum(graph.inventory[t] for t in (1, 3, 5))
    if not formal_u % 2 or formal_u > 11:
        return []
    fixed = set(graph.edges)
    result = []
    for label in (0, 1):
        eligible = [v for v, typ in enumerate(graph.types)
                    if label in TYPES[typ] and INV[label] in TYPES[typ]]
        for length in range(1, len(eligible)+1):
            for vertices in combinations(eligible, length):
                for tail in permutations(vertices[1:]):
                    cycle = (vertices[0],) + tail + (vertices[0],)
                    edges = [(label, u, v) for u, v in zip(cycle, cycle[1:])]
                    if any(graph.adj[u][label] not in (-1, v) or
                           graph.adj[v][INV[label]] not in (-1, u) for _, u, v in edges):
                        continue
                    result.append({'guard': [list(edge) for edge in sorted(set(edges)-fixed)],
                                   'certificate': {'kind': 'small_support_generator_power',
                                                   'generator': label, 'vertices': list(cycle)}})
    return result
