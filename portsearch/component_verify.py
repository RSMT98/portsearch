"""Independent closed-component support and disconnected-k3 cover admission.

External mathematical input: Nielsen--Soelberg, Small sets without unique
products in torsion-free groups, Theorem 1.4 (support sum at least 16).
The theorem is a declared literature dependency, not formally replayed here.
"""

from itertools import permutations, product

from .verify import (
    _Graph, _INV, _POS, _TYPES, _fields, _integer, _rules, _sequence, _rejection,
)

SUPPORT_THEOREM = 'nielsen-soelberg-theorem-1.4-support-sum-16'
_SMALL_EVEN = ((1, 1, 0, 1, 2, 0, 1), (1, 0, 1, 0, 1, 2, 1))


def verify_small_odd_component(graph, certificate):
    """Return all sealed component edges; added relations preserve exclusion."""
    _fields(certificate, ('kind', 'vertices'), 'Small odd component')
    if certificate['kind'] != 'small_odd_component':
        raise ValueError('Unsupported component exclusion')
    vertices = tuple(_integer(v, 'Component vertex', maximum=len(graph.types)-1)
                     for v in _sequence(certificate['vertices'], 'Component vertices'))
    if not vertices or vertices != tuple(sorted(set(vertices))):
        raise ValueError('Component vertices must be nonempty, sorted, and distinct')
    selected = sum(graph.types[v] in (1, 3, 5) for v in vertices)
    if selected not in (1, 3, 5):
        raise ValueError('The support theorem needs an odd selected count at most five')
    included = set(vertices)
    for vertex in vertices:
        if any(graph.adj[vertex][q] not in included for q in _TYPES[graph.types[vertex]]):
            raise ValueError('The component is not sealed at every signed port')
    pending, reached = [vertices[0]], {vertices[0]}
    for vertex in pending:
        for q in _TYPES[graph.types[vertex]]:
            target = graph.adj[vertex][q]
            if target not in reached:
                reached.add(target)
                pending.append(target)
    if reached != included:
        raise ValueError('The stated component is not connected')
    return [edge for edge in graph.edges if edge[1] in included]


def verify_disconnected_k3(packet):
    """Replay 384 named even-component cases and all proper odd inventories.

Each partial graph lives inside the uniform-k3 *host* inventory. Its odd
augmentation hypothesis is supplied by the completed host, not by the even
component. The admitted rules forbid TF and D nonzero in every such completion.
"""
    _fields(packet, ('schema', 'support_theorem', 'rules', 'covers'), 'Disconnected k3 cover')
    if packet['schema'] != 'portsearch-disconnected-k3-v1' or packet['support_theorem'] != SUPPORT_THEOREM:
        raise ValueError('Unsupported disconnected scope or support theorem')
    rules = _rules(packet['rules'])
    covers = _sequence(packet['covers'], 'Even component covers')
    if len(covers) != 2:
        raise ValueError('Both six-vertex even component inventories are required')
    total = 0
    for cover, inventory in zip(covers, _SMALL_EVEN):
        _fields(cover, ('inventory', 'cases'), 'Even component cover')
        counts = tuple(_integer(n, 'Component count') for n in _sequence(cover['inventory'], 'Inventory'))
        if counts != inventory:
            raise ValueError('The cover changes its even-component inventory')
        types = [typ for typ, n in enumerate(inventory) for _ in range(n)]
        sources = [[v for v, typ in enumerate(types) if q in _TYPES[typ]] for q in _POS]
        targets = [[v for v, typ in enumerate(types) if _INV[q] in _TYPES[typ]] for q in _POS]
        cases = _sequence(cover['cases'], 'Component cases')
        consumed = 0
        for images in product(*(permutations(pool) for pool in targets)):
            if consumed >= len(cases):
                raise ValueError('The component cover omits a matching')
            graph = _Graph(3, types)
            for label, rows, columns in zip(_POS, sources, images):
                for source, target in zip(rows, columns):
                    graph.link(label, source, target)
            _rejection(graph, cases[consumed], 1, rules)
            consumed += 1
        if consumed != len(cases):
            raise ValueError('The component cover contains extra cases')
        total += consumed
    # Independent exhaustive inventory arithmetic: no producer profile formula.
    proper_odd = []
    for counts in product(range(4), repeat=7):
        selected = sum(counts[t] for t in (1, 3, 5))
        if not selected % 2 or counts == (3,) * 7:
            continue
        if any(sum(counts[t] for t in range(7) if q in _TYPES[t]) !=
               sum(counts[t] for t in range(7) if _INV[q] in _TYPES[t]) for q in _POS):
            continue
        proper_odd.append(counts)
        if selected <= 5:
            continue
        complement = tuple(3-n for n in counts)
        if complement not in _SMALL_EVEN:
            raise ValueError('An odd component has an uncovered complement')
    return {
        'status': 'CHECKED_EXCLUDED_DISCONNECTED_K3',
        'scope': 'All disconnected uniform B(3) graphs, F2, Phase41, girth 1',
        'proper_odd_profiles': len(proper_odd),
        'even_component_matchings': total,
        'external_theorem': SUPPORT_THEOREM,
        'full_k3_settled': False,
        'remaining_scope': 'Connected uniform B(3) graphs; no extra girth restriction',
        'proof_level': 'Independent executable replay plus the stated literature theorem; not Lean',
    }


def verify_k3_campaign(packet, *, drat_trim=None, timeout=60):
    """Join the disconnected theorem with an unchanged full connected scope."""
    from .matching_verify import verify_problem, verify_run
    _fields(packet, ('schema', 'disconnected', 'connected', 'audit'), 'Full k3 campaign')
    if packet['schema'] != 'portsearch-k3-campaign-v1':
        raise ValueError('Unsupported full k3 campaign')
    disconnected = verify_disconnected_k3(packet['disconnected'])
    problem = packet['connected']['problem']
    graph = verify_problem(problem)
    if (graph.inventory != (3,) * 7 or graph.edges or problem['girth'] != 1 or
            problem['connectivity'] != 'connected'):
        raise ValueError('A full k3 campaign must retain every connected girth-1 B(3) graph')
    connected = verify_run(packet['connected'], drat_trim=drat_trim, timeout=timeout)
    status = {
        'CHECKED_PARTIAL': 'CHECKED_PARTIAL_FULL_K3',
        'CHECKED_EXHAUSTED_WITH_UNRESOLVED': 'CHECKED_FULL_K3_WITH_UNRESOLVED',
        'CHECKED_EXCLUDED_IN_SCOPE': 'CHECKED_EXCLUDED_FULL_K3',
    }[connected['status']]
    return {'status': status, 'scope': 'All uniform B(3) graphs, including disconnected graphs, loops and parallel edges',
            'field': 'F2', 'marking': 'phase41', 'disconnected': disconnected,
            'connected': connected, 'counterexample_certified': False}


def verify_small_support_power(graph, certificate):
    """x^n=1 or y^n=1 gives |D|<=4 under TF; apply the support-sum bound."""
    from .algebra_verify import _D
    from .verify import _walk
    _fields(certificate, ('kind', 'generator', 'vertices'), 'Small-support generator power')
    if certificate['kind'] != 'small_support_generator_power':
        raise ValueError('Unsupported small-support power')
    generator = _integer(certificate['generator'], 'Support generator', maximum=1)
    vertices = _sequence(certificate['vertices'], 'Power vertices')
    dependencies = _walk(graph, (generator,), vertices, len(vertices)-1)
    # Under TF the closed positive-power walk makes this generator identity.
    # Compute D's parity after substitution instead of trusting a supplied bound.
    odd = set()
    for term in _D:
        odd.symmetric_difference_update((tuple(q for q in term if q != generator),))
    formal_u = sum(graph.inventory[t] for t in (1, 3, 5))
    if not formal_u % 2 or formal_u + len(odd) >= 16:
        raise ValueError('The inventory exceeds the proved support-sum exclusion')
    return dependencies
