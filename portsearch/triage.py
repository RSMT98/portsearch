"""Bounded cyclic-image and free-presentation triage; failure stays UNKNOWN."""

from collections import deque
from itertools import product

from .deduction import _basis
from .model import Graph, INV, POS
from .rules import _eliminate
from .triage_verify import verify_triage
from .verify import verify_graph
from .words import canonical_word, fingerprint, primitive_power, reduce_word

D = ((), (1,), (2,), (6,), (0, 6), (1, 6), (0, 2),
     (6, 2), (0, 6, 2), (1, 6, 2))


def _free(relators):
    active = [reduce_word(word) for word in relators]
    active = [word for word in active if word]
    generators, steps = set(POS), []
    while active:
        choices = [(len(word), i, letter) for i, word in enumerate(active)
                   for letter in sorted(generators)
                   if sum(a in (letter, INV[letter]) for a in word) == 1]
        if not choices:
            return None
        _, index, letter = min(choices)
        relation = active[index]
        active = [_eliminate(relation, word, letter) for i, word in enumerate(active) if i != index]
        active = [word for word in active if word]
        if any(len(word) > 4096 for word in active):
            return None
        steps.append({"relation": index, "letter": letter})
        generators.remove(letter)
    return {"steps": steps}


def _nullspace(relators, prime):
    rows = []
    for word in relators:
        row = [sum((a == letter) - (a == INV[letter]) for a in word) % prime for letter in POS]
        if any(row):
            rows.append(row)
    pivots, rank = [], 0
    for column in range(4):
        source = next((i for i in range(rank, len(rows)) if rows[i][column]), None)
        if source is None:
            continue
        rows[rank], rows[source] = rows[source], rows[rank]
        factor = pow(rows[rank][column], -1, prime)
        rows[rank] = [v * factor % prime for v in rows[rank]]
        for i in range(len(rows)):
            if i != rank:
                factor = rows[i][column]
                rows[i] = [(a - factor * b) % prime for a, b in zip(rows[i], rows[rank])]
        pivots.append(column)
        rank += 1
    basis = []
    for free in sorted(set(range(4)) - set(pivots)):
        vector = [0] * 4
        vector[free] = 1
        for i, pivot in enumerate(pivots):
            vector[pivot] = -rows[i][free] % prime
        basis.append(vector)
    return basis


def _potentials(graph, generators, modulus):
    letters = [0] * 8
    for label, value in zip(POS, generators):
        letters[label], letters[INV[label]] = value, -value
    values = [None] * len(graph.types)
    for root in range(len(values)):
        if values[root] is not None:
            continue
        values[root] = 0
        pending = [root]
        for source in pending:
            for label, target in enumerate(graph.adj[source]):
                if target < 0:
                    continue
                expected = (values[source] + letters[label]) % modulus
                if values[target] is None:
                    values[target] = expected
                    pending.append(target)
                elif values[target] != expected:
                    return None
    return values


def triage(graph_dump, *, max_images=64):
    if type(max_images) is not int or max_images < 0:
        raise ValueError("max_images must be a nonnegative integer")
    verified = verify_graph(graph_dump)
    graph = Graph(verified.k, types=verified.types,
                  inventory=verified.inventory if verified.k is None else None)
    for edge in verified.edges:
        graph.add_edge(*edge)
    relators = [tuple(record["word"]) for record in _basis(graph.adj)]
    powers = []
    for word in relators:
        canonical = canonical_word(word)
        if canonical:
            root, exponent = primitive_power(canonical)
            if exponent > 1:
                powers.append((canonical, root, exponent))
    packet = {"schema": "portsearch-triage-v1", "source_sha256": fingerprint(graph.dump()),
              "images": [], "free": _free(relators), "torsion": None,
              "budget": {"max_images": max_images}}
    # 2-group images are useful here only for separating actual torsion roots,
    # not for proving D-nonzero in a complete odd-B graph.
    primes = (2, 3, 5, 7, 11) if powers else (3, 5, 7, 11)
    primes = sorted(primes, key=lambda p: (not any(exponent % p == 0 for _, _, exponent in powers), p))
    streams = deque(_images(graph, relators, modulus) for modulus in primes)
    while streams and len(packet["images"]) < max_images:
        stream = streams.popleft()
        image = next(stream, None)
        if image is not None:
            packet["images"].append(image)
            streams.append(stream)
    for word, root, exponent in powers:
        for index, image in enumerate(packet["images"]):
            letters = {letter: value for letter, value in zip(POS, image["generators"])}
            letters.update({INV[letter]: -letters[letter] for letter in POS})
            if sum(letters[a] for a in root) % image["modulus"] == 0:
                continue
            trace = next((path for start in range(len(graph.types))
                          if (path := graph.walk(start, word)) is not None and path[-1] == start), None)
            if trace is None:
                continue
            packet["torsion"] = {
                "root": list(root), "exponent": exponent, "separator": index,
                "fact": {"schema": "portsearch-group-fact-v1", "premises": [list(word)],
                         "derivation": [{"op": "premise", "index": 0}],
                         "conclusion": {"word": list(word), "assumptions": []}},
                "occurrences": [trace],
            }
            break
        if packet["torsion"] is not None:
            break
    verify_triage(graph.dump(), packet)
    return packet


def _coefficients(unit, modulus, dimension):
    yield from unit
    yield from product(range(modulus), repeat=dimension)


def _images(graph, relators, modulus):
    basis = _nullspace(relators, modulus)
    unit = [tuple(int(i == j) for i in range(len(basis))) for j in range(len(basis))]
    seen = set()
    for coefficients in _coefficients(unit, modulus, len(basis)):
        if not any(coefficients) or coefficients in seen:
            continue
        seen.add(coefficients)
        generators = [sum(c * row[i] for c, row in zip(coefficients, basis)) % modulus for i in range(4)]
        potentials = _potentials(graph, generators, modulus)
        if potentials is not None:
            yield {"modulus": modulus, "generators": generators, "potentials": potentials}
