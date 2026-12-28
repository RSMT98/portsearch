"""Independent bounded-triage facts about an exact marked source presentation.

Nonidentity and actual torsion are not stable under added relations. These
packets deliberately do not enter the partial-graph pruning interface.
"""

from .algebra_verify import verify_fact
from .deduction_verify import _fundamental_basis
from .verify import (
    _canonical, _eliminate, _fields, _fingerprint, _integer, _reduce,
    _sequence, _walk, _word, verify_graph,
)

_D = ((), (1,), (2,), (6,), (0, 6), (1, 6), (0, 2),
      (6, 2), (0, 6, 2), (1, 6, 2))
_POS = (0, 1, 2, 6)
_INV = (4, 3, 5, 1, 0, 2, 7, 6)


def _image(graph, packet):
    _fields(packet, ("modulus", "generators", "potentials"), "cyclic image")
    modulus = _integer(packet["modulus"], "Cyclic modulus", minimum=2)
    generators = tuple(_integer(v, "Generator image", maximum=modulus - 1)
                       for v in _sequence(packet["generators"], "Generator images"))
    if len(generators) != 4:
        raise ValueError("An image needs four marked generators")
    potentials = tuple(_integer(v, "Vertex potential", maximum=modulus - 1)
                       for v in _sequence(packet["potentials"], "Vertex potentials"))
    if len(potentials) != len(graph.types):
        raise ValueError("Every source vertex needs a potential")
    letters = [0] * 8
    for label, value in zip(_POS, generators):
        letters[label], letters[_INV[label]] = value, -value
    for source, row in enumerate(graph.adj):
        for label, target in enumerate(row):
            if target >= 0 and (potentials[source] + letters[label] - potentials[target]) % modulus:
                raise ValueError("The claimed cyclic map violates a source edge")
    return modulus, letters


def _free(graph, certificate):
    _fields(certificate, ("steps",), "free-presentation certificate")
    relators = [_reduce(record["word"]) for record in _fundamental_basis(graph.adj)]
    relators = [word for word in relators if word]
    generators, images = set(_POS), [(letter,) for letter in _POS]
    for step in _sequence(certificate["steps"], "Tietze steps"):
        _fields(step, ("relation", "letter"), "Tietze elimination")
        source = _integer(step["relation"], "Elimination relation", maximum=len(relators) - 1)
        letter = _integer(step["letter"], "Eliminated letter", maximum=7)
        if letter not in generators:
            raise ValueError("The eliminated generator is absent or not positive")
        relation = relators[source]
        images = [_eliminate(relation, image, letter) for image in images]
        relators = [_eliminate(relation, word, letter)
                    for i, word in enumerate(relators) if i != source]
        relators = [word for word in relators if word]
        generators.remove(letter)
    if relators:
        raise ValueError("The presentation still has unproved relators")
    expanded = {}
    for letter, image in zip(_POS, images):
        expanded[letter] = image
        expanded[_INV[letter]] = tuple(_INV[a] for a in reversed(image))
    terms = [_reduce(tuple(a for letter in word for a in expanded[letter])) for word in _D]
    support = set()
    for term in terms:
        support.symmetric_difference_update((term,))
    return {"rank": len(generators), "D_status": "NONZERO" if support else "ZERO",
            "marking_images": [list(word) for word in images]}


def verify_triage(graph_dump, packet):
    graph = verify_graph(graph_dump)
    _fields(packet, ("schema", "source_sha256", "images", "free", "torsion", "budget"), "triage packet")
    if packet["schema"] != "portsearch-triage-v1" or packet["source_sha256"] != _fingerprint(graph.dump()):
        raise ValueError("The triage packet does not bind this exact source")
    images = [_image(graph, image) for image in _sequence(packet["images"], "Images")]
    signatures = set()
    if images:
        for word in _D:
            value = tuple(sum(letters[a] for a in word) % modulus for modulus, letters in images)
            signatures.symmetric_difference_update((value,))
    d_status = "NONZERO" if signatures else "UNKNOWN"
    group_status, free_report = "UNKNOWN", None
    if packet["free"] is not None:
        free_report = _free(graph, packet["free"])
        if d_status == "NONZERO" and free_report["D_status"] == "ZERO":
            raise ValueError("Inconsistent admitted D facts")
        d_status = free_report["D_status"]
        group_status = "TORSION_FREE"
    if packet["torsion"] is not None:
        torsion = packet["torsion"]
        _fields(torsion, ("root", "exponent", "fact", "occurrences", "separator"), "torsion packet")
        root = _word(torsion["root"], "Torsion root", nonempty=True)
        exponent = _integer(torsion["exponent"], "Torsion exponent", minimum=2)
        fact = verify_fact(torsion["fact"])
        if fact["assumptions"]:
            raise ValueError("An actual torsion proof needs an ordinary power identity")
        primitive = _canonical(root)
        actual = _canonical(fact["word"])
        if not primitive or len(actual) != len(primitive) * exponent or any(
            a != primitive[i % len(primitive)] for i, a in enumerate(actual)
        ):
            raise ValueError("The supplied fact does not prove the asserted root power")
        premises = torsion["fact"]["premises"]
        occurrences = _sequence(torsion["occurrences"], "Power-premise occurrences")
        if len(occurrences) != len(premises):
            raise ValueError("Every power premise needs a source trace")
        for word, vertices in zip(premises, occurrences):
            _walk(graph, word, vertices)
        separator = _integer(torsion["separator"], "Separating image", maximum=len(images) - 1)
        modulus, letters = images[separator]
        if sum(letters[a] for a in root) % modulus == 0:
            raise ValueError("The image does not separate the torsion root")
        if group_status == "TORSION_FREE":
            raise ValueError("Inconsistent admitted torsion facts")
        group_status = "HAS_TORSION"
    return {"source_sha256": packet["source_sha256"], "D_status": d_status,
            "group_status": group_status, "free_presentation": free_report,
            "checked_images": len(images), "transport": "fixed_source_presentation_only",
            "complete_odd_B_source": graph.complete and sum(graph.inventory[t] for t in (1, 3, 5)) % 2 == 1}
