"""Strict, producer-independent replay of ordinary common-word graph folds.

Only standard-library modules are imported. Checks remain active under -O.
No completion flag, archive audit flag, or graph hash is an identity proof.
"""

from dataclasses import dataclass
import hashlib
import json


_INVERSE = (4, 3, 5, 1, 0, 2, 7, 6)
_RECEIPT_FIELDS = (
    "schema", "source_sha256", "steps", "core", "original_vertex_map",
    "source_root_image", "canonical_key", "canonical_sha256", "producer",
)
_PRODUCER_FIELDS = (
    "status", "completed", "max_product_states", "max_merges",
    "product_states", "searches", "merges", "witness_letters", "vertices_removed",
)


def _fields(value, expected, name):
    if type(value) is not dict or set(value) != set(expected):
        raise ValueError(f"Invalid fields in {name}")


def _integer(value, name, minimum=0, maximum=None):
    if type(value) is not int or value < minimum:
        raise ValueError(f"{name} must be an integer >= {minimum}")
    if maximum is not None and value > maximum:
        raise ValueError(f"{name} is out of range")
    return value


def _input_graph(value):
    if not isinstance(value, (list, tuple)) or len(value) == 0:
        raise ValueError("An inverse graph must contain at least one vertex")
    size = len(value)
    result = []
    for row in value:
        if not isinstance(row, (list, tuple)) or len(row) != 8:
            raise ValueError("A transition row must have eight fixed-label entries")
        result.append(tuple(
            _integer(target, "Transition target", minimum=-1, maximum=size - 1)
            for target in row
        ))
    result = tuple(result)
    for source in range(size):
        for letter in range(8):
            destination = result[source][letter]
            if destination != -1 and result[destination][_INVERSE[letter]] != source:
                raise ValueError("The graph has an inconsistent inverse edge")
    unseen = set(range(1, size))
    frontier = [0]
    while frontier:
        source = frontier.pop()
        for destination in result[source]:
            if destination in unseen:
                unseen.remove(destination)
                frontier.append(destination)
    if unseen:
        raise ValueError("The graph is disconnected")
    return result


def _serialized(table):
    return json.dumps(table, ensure_ascii=True, separators=(",", ":"))


def _digest(text):
    return hashlib.sha256(text.encode("ascii")).hexdigest()


def _walk(table, vertex, word):
    for letter in word:
        vertex = table[vertex][letter]
        if vertex == -1:
            raise ValueError("The witness traverses an absent edge")
    return vertex


def _least_quotient(table, first, second):
    """Repeated signature unions; no producer union queue or producer imports."""
    size = len(table)
    classes = list(range(size))

    def identify(left, right):
        left, right = classes[left], classes[right]
        if left == right:
            return
        keep, remove = min(left, right), max(left, right)
        for vertex in range(size):
            if classes[vertex] == remove:
                classes[vertex] = keep

    identify(first, second)
    while True:
        destinations = {}
        obligations = []
        for source, row in enumerate(table):
            for letter, target in enumerate(row):
                if target == -1:
                    continue
                signature = (classes[source], letter)
                previous = destinations.setdefault(signature, target)
                if classes[previous] != classes[target]:
                    obligations.append((previous, target))
        if not obligations:
            break
        for left, right in obligations:
            identify(left, right)
    names = {}
    image = []
    for representative in classes:
        if representative not in names:
            names[representative] = len(names)
        image.append(names[representative])
    quotient = [[-1] * 8 for _ in names]
    for source, row in enumerate(table):
        for letter, target in enumerate(row):
            if target >= 0:
                previous = quotient[image[source]][letter]
                if previous not in (-1, image[target]):
                    raise ValueError("The reconstructed congruence is inconsistent")
                quotient[image[source]][letter] = image[target]
    return tuple(tuple(row) for row in quotient), image


def _canonical(table):
    """Independently enumerate every rooted ordered traversal and its table."""
    best_table, best_image = None, None
    for start in range(len(table)):
        names = {start: 0}
        pending = [start]
        rows = []
        cursor = 0
        while cursor < len(pending):
            row = []
            for target in table[pending[cursor]]:
                if target == -1:
                    row.append(-1)
                else:
                    if target not in names:
                        names[target] = len(pending)
                        pending.append(target)
                    row.append(names[target])
            rows.append(tuple(row))
            cursor += 1
        candidate = tuple(rows)
        if best_table is None or candidate < best_table:
            best_table = candidate
            best_image = tuple(names[vertex] for vertex in range(len(table)))
    return best_table, best_image


@dataclass(frozen=True, slots=True, init=False)
class CheckedCore:
    """Factory-only checker output, not an admission format for external JSON.

    In-process callers must retain the actual output of ``verify_fold``.
    ``to_dict`` is a report only; feed a source and receipt to ``verify_fold``
    again when crossing a persistence or trust boundary. This Python object
    boundary is an API contract, not a security sandbox against code running
    in the same interpreter.
    """

    transitions: tuple
    original_vertex_map: tuple
    source_root_image: int
    source_sha256: str
    canonical_key: str
    canonical_sha256: str
    verified_steps: int
    verified_witness_letters: int
    producer_status: str
    producer_completed_claim: bool

    def __new__(cls, *args, **kwargs):
        raise TypeError("CheckedCore is created only by verify_fold")

    @property
    def normal_closure_preserved(self):
        return True

    @property
    def saturation_verified(self):
        return False

    def to_dict(self):
        return {
            "schema": "portsearch-checked-core-v1",
            "core": {"transitions": [list(row) for row in self.transitions]},
            "original_vertex_map": list(self.original_vertex_map),
            "source_root_image": self.source_root_image,
            "source_sha256": self.source_sha256,
            "canonical_key": self.canonical_key,
            "canonical_sha256": self.canonical_sha256,
            "normal_closure_preserved": True,
            "saturation_verified": False,
            "verified_steps": self.verified_steps,
            "verified_witness_letters": self.verified_witness_letters,
            "producer_status": self.producer_status,
            "producer_completed_claim": self.producer_completed_claim,
        }


def _producer_claims(claim, steps, letters, original_size, final_size):
    _fields(claim, _PRODUCER_FIELDS, "producer counters")
    if claim["status"] not in ("stable", "product_state_budget", "merge_budget"):
        raise ValueError("Unknown producer status")
    if type(claim["completed"]) is not bool:
        raise ValueError("Producer completed must be a boolean")
    if claim["completed"] != (claim["status"] == "stable"):
        raise ValueError("Producer status and completion flag disagree")
    maximum = _integer(claim["max_product_states"], "Product-state budget")
    limit = claim["max_merges"]
    if limit is not None:
        _integer(limit, "Merge budget")
        if steps > limit:
            raise ValueError("The receipt exceeds its merge budget")
    states = _integer(claim["product_states"], "Visited product states", maximum=maximum)
    searches = _integer(claim["searches"], "Product searches")
    for field in ("merges", "witness_letters", "vertices_removed"):
        _integer(claim[field], field)
    if (claim["merges"], claim["witness_letters"], claim["vertices_removed"]) != (
        steps, letters, original_size - final_size
    ):
        raise ValueError("Producer step counters disagree with replay")
    if states < 2 * steps:
        raise ValueError("The producer state count is impossible")
    if claim["status"] == "merge_budget":
        if limit is None or steps != limit or searches != steps:
            raise ValueError("Inconsistent merge-budget report")
    elif searches != steps + 1:
        raise ValueError("Inconsistent product-search count")
    if claim["status"] == "product_state_budget" and states != maximum:
        raise ValueError("Inconsistent product-state-budget report")


def verify_fold(transitions, receipt):
    """Replay the exact least folds and every claimed output; never trust stability."""
    current = _input_graph(transitions)
    source_size = len(current)
    source_sha256 = _digest(_serialized(current))
    _fields(receipt, _RECEIPT_FIELDS, "fold receipt")
    if receipt["schema"] != "portsearch-core-fold-v1":
        raise ValueError("Unsupported core-fold schema")
    if receipt["source_sha256"] != source_sha256:
        raise ValueError("The fold receipt is bound to another source graph")
    if type(receipt["steps"]) is not list:
        raise ValueError("Fold steps must be a JSON list")
    original_image = tuple(range(source_size))
    letters = 0
    for step in receipt["steps"]:
        _fields(step, ("word", "closed_start", "open_start", "open_end"), "fold step")
        size = len(current)
        closed = _integer(step["closed_start"], "Closed-path start", maximum=size - 1)
        start = _integer(step["open_start"], "Open-path start", maximum=size - 1)
        end = _integer(step["open_end"], "Open-path end", maximum=size - 1)
        if start == end:
            raise ValueError("A fold witness must have different open endpoints")
        if type(step["word"]) is not list or not step["word"]:
            raise ValueError("A fold word must be a nonempty JSON list")
        word = tuple(_integer(letter, "Witness label", maximum=7) for letter in step["word"])
        if _walk(current, closed, word) != closed:
            raise ValueError("The alleged closed witness does not close")
        if _walk(current, start, word) != end:
            raise ValueError("The alleged open witness has a different endpoint")
        current, image = _least_quotient(current, start, end)
        original_image = tuple(image[vertex] for vertex in original_image)
        letters += len(word)
    canonical, canonical_image = _canonical(current)
    original_image = tuple(canonical_image[vertex] for vertex in original_image)
    _fields(receipt["core"], ("transitions",), "canonical core")
    claimed_core = _input_graph(receipt["core"]["transitions"])
    if claimed_core != canonical:
        raise ValueError("The claimed core is not the exact canonical replay result")
    claimed_map = receipt["original_vertex_map"]
    if type(claimed_map) is not list or len(claimed_map) != source_size:
        raise ValueError("The original-vertex map has the wrong shape")
    for vertex in claimed_map:
        _integer(vertex, "Original-vertex image", maximum=len(canonical) - 1)
    if tuple(claimed_map) != original_image:
        raise ValueError("The original-vertex map contains an unjustified identification")
    root_image = _integer(
        receipt["source_root_image"], "Source-root image", maximum=len(canonical) - 1
    )
    if root_image != original_image[0]:
        raise ValueError("The source-root image disagrees with the verified map")
    key = _serialized(canonical)
    fingerprint = _digest(key)
    if receipt["canonical_key"] != key or receipt["canonical_sha256"] != fingerprint:
        raise ValueError("The canonical key or hash disagrees with the exact core")
    _producer_claims(
        receipt["producer"], len(receipt["steps"]), letters, source_size, len(canonical)
    )
    checked = object.__new__(CheckedCore)
    for field, value in (
        ("transitions", canonical),
        ("original_vertex_map", original_image),
        ("source_root_image", root_image),
        ("source_sha256", source_sha256),
        ("canonical_key", key),
        ("canonical_sha256", fingerprint),
        ("verified_steps", len(receipt["steps"])),
        ("verified_witness_letters", letters),
        ("producer_status", receipt["producer"]["status"]),
        ("producer_completed_claim", receipt["producer"]["completed"]),
    ):
        object.__setattr__(checked, field, value)
    return checked


def compare_checked_cores(left, right):
    """Compare checker artifacts by exact tables, never by hashes or group inequality.

    This is an in-memory interface, not a way to admit serialized audit flags
    or a Python security sandbox. Retain the actual factory-only checker
    outputs; neither boolean claims nor hash equality authorize identity.
    Different canonical graphs may define the same generator-marked group.
    """
    if type(left) is not CheckedCore or type(right) is not CheckedCore:
        raise ValueError("Core comparison requires actual verify_fold results")
    same = left.transitions == right.transitions
    return {
        "result": "SAME_MARKED_NORMAL_CLOSURE" if same else "NOT_IDENTIFIED",
        "exact_core_match": same,
        "left_canonical_sha256": left.canonical_sha256,
        "right_canonical_sha256": right.canonical_sha256,
    }


def same_marked_core(initial_a, proof_a, initial_b, proof_b):
    """Independently admit both receipts before comparing their exact core forms."""
    return compare_checked_cores(
        verify_fold(initial_a, proof_a), verify_fold(initial_b, proof_b)
    )


_B_PORTS = (
    (2, 4, 6),
    (0, 1, 4, 5),
    (3, 4, 7),
    (0, 1, 2, 3),
    (2, 5, 7),
    (0, 1, 6, 7),
    (3, 5, 6),
)
_B_ROOT_CLASSES = ((2,), (6,), (0, 3), (0, 5, 3))


def _odd_B_inventory(table):
    counts = [0] * 7
    for row in table:
        present = tuple(label for label, target in enumerate(row) if target != -1)
        try:
            typ = _B_PORTS.index(present)
        except ValueError as exc:
            raise ValueError("The source is not a complete B-port graph") from exc
        counts[typ] += 1
    selected = counts[1] + counts[3] + counts[5]
    if selected % 2 != 1:
        raise ValueError("The selected-vertex count must be odd")
    return counts, selected


def _protected_B_root(value):
    if type(value) is not list or not value:
        raise ValueError("A core-power root must be a nonempty JSON list")
    root = tuple(_integer(letter, "Core-power root label", maximum=7) for letter in value)
    reduced = []
    for letter in root:
        if reduced and reduced[-1] == _INVERSE[letter]:
            reduced.pop()
        else:
            reduced.append(letter)
    begin, end = 0, len(reduced)
    while end - begin > 1 and reduced[begin] == _INVERSE[reduced[end - 1]]:
        begin += 1
        end -= 1
    cyclic = tuple(reduced[begin:end])
    for protected in _B_ROOT_CLASSES:
        if len(cyclic) != len(protected):
            continue
        inverse = tuple(_INVERSE[letter] for letter in reversed(protected))
        for offset in range(len(protected)):
            if cyclic in (
                protected[offset:] + protected[:offset],
                inverse[offset:] + inverse[:offset],
            ):
                return root, protected
    raise ValueError("The core power is not a protected B-root class")


def verify_B_exclusion(transitions, certificate):
    """Replay a core power and exclude only (torsion-free AND D != 0).

    Source row masks independently establish complete B types and an odd
    selected count; no uniform quota or archival support metadata is assumed.
    A protected root's ordinary power relation transfers through the checked
    folds. Under the additional TF assumption that root would be trivial,
    contradicting the odd-B success conjunction by the universal B theorem.
    This does not certify actual torsion, D nonzero, group order, or the actual
    support of U. The formal support bound is just the original selected count.
    Returned facts are a report, never an external proof-admission format.
    """
    _fields(
        certificate, ("kind", "fold", "root", "exponent", "vertices"),
        "core-power certificate",
    )
    if certificate["kind"] != "core_power":
        raise ValueError("Only ordinary core-power exclusions are supported")
    source = _input_graph(transitions)
    counts, selected = _odd_B_inventory(source)
    checked = verify_fold(source, certificate["fold"])
    root, protected = _protected_B_root(certificate["root"])
    exponent = _integer(certificate["exponent"], "Core-power exponent", minimum=1)
    vertices = certificate["vertices"]
    if type(vertices) is not list or len(vertices) != len(root) * exponent + 1:
        raise ValueError("The core-power trace length does not match the word power")
    size = len(checked.transitions)
    for vertex in vertices:
        _integer(vertex, "Core-power vertex", maximum=size - 1)
    if vertices[0] != vertices[-1]:
        raise ValueError("The core-power trace is not closed")
    for index in range(len(vertices) - 1):
        if checked.transitions[vertices[index]][root[index % len(root)]] != vertices[index + 1]:
            raise ValueError("A claimed core-power edge is absent")
    return {
        "kind": "checked_core_power_exclusion",
        "excludes_torsion_free_and_nonzero_D": True,
        "ordinary_power_relation_verified": True,
        "root": list(root),
        "protected_root_class": list(protected),
        "exponent": exponent,
        "source_vertices": len(source),
        "source_type_counts": counts,
        "selected_vertex_count": selected,
        "selected_augmentation_mod2": 1,
        "formal_U_support_upper_bound": selected,
        "core_vertices": size,
        "source_sha256": checked.source_sha256,
        "canonical_sha256": checked.canonical_sha256,
        "normal_closure_preserved": checked.normal_closure_preserved,
        "saturation_verified": checked.saturation_verified,
    }
