"""Independent admission of typed D-support and factorization exclusions.

No producer imports. Ordinary relators may be used for substitutions or equality
merges; their absence never proves an inequality. Reports describe precisely
which successful-goal hypotheses the checked terminal uses.
"""

from .verify import (
    _canonical, _derive, _eliminate, _fields, _fingerprint, _integer,
    _inverse, _premises, _reduce, _sequence, _word,
)

_D = ((), (1,), (2,), (6,), (0, 6), (1, 6), (0, 2),
      (6, 2), (0, 6, 2), (1, 6, 2))
_CONTEXT = "odd-B/F2/phase41-v1"


def _normalize(terms, reductions, derived, used):
    terms = list(terms)
    for step in _sequence(reductions, "Terminal reductions"):
        _fields(step, ("source", "letter"), "Terminal reduction")
        source = _integer(step["source"], "Reduction source", maximum=len(derived) - 1)
        letter = _integer(step["letter"], "Reduction letter", maximum=7)
        if letter not in (0, 1, 2, 6):
            raise ValueError("A reduction must eliminate a positive generator")
        terms = [_eliminate(derived[source], term, letter) for term in terms]
        used.add(source)
    return terms


def _odd_classes(terms, equalities, derived, used):
    classes = list(range(len(terms)))

    def merge(first, second):
        first, second = classes[first], classes[second]
        if first != second:
            for i, representative in enumerate(classes):
                if representative == second:
                    classes[i] = first

    identical = {}
    for i, term in enumerate(terms):
        merge(i, identical.setdefault(_reduce(term), i))
    for equality in _sequence(equalities, "Term equalities"):
        _fields(equality, ("first", "second", "source"), "Term equality")
        first = _integer(equality["first"], "First term", maximum=len(terms) - 1)
        second = _integer(equality["second"], "Second term", maximum=len(terms) - 1)
        source = _integer(equality["source"], "Equality source", maximum=len(derived) - 1)
        difference = _canonical(terms[first] + _inverse(terms[second]))
        if difference != _canonical(derived[source]):
            raise ValueError("A term equality is not proved by its relator")
        merge(first, second)
        used.add(source)
    odd = set()
    for representative in classes:
        odd.symmetric_difference_update((representative,))
    return len(odd)


def verify_fact(proof):
    """Check a group identity with dependency-derived ordinary/TF assumptions."""
    _fields(proof, ("schema", "premises", "derivation", "conclusion"), "group fact")
    if proof["schema"] != "portsearch-group-fact-v1":
        raise ValueError("Unsupported group-fact schema")
    premises = _premises(proof["premises"])
    conditional = []
    derived = _derive(premises, proof["derivation"], conditional=conditional)
    conclusion = proof["conclusion"]
    _fields(conclusion, ("word", "assumptions"), "group-fact conclusion")
    word = _word(conclusion["word"], "Fact word")
    assumptions = ["torsion_free"] if conditional[-1] else []
    if conclusion["assumptions"] != assumptions:
        raise ValueError("Fact assumptions do not match its proof dependencies")
    if _canonical(word) != _canonical(derived[-1]):
        raise ValueError("The final relation does not prove the asserted identity")
    return {"proof_sha256": _fingerprint(proof), "word": list(word),
            "assumptions": assumptions, "conclusion": "WORD_EQUALS_IDENTITY"}


def verify_exclusion(rule):
    """Return a typed goal exclusion, never a positive TF certificate.

    Odd-factor packets are limited to 4096 expanded monomials. This is a
    certificate-format resource bound, not a restriction on the graph scope.
    """
    _fields(rule, ("schema", "context", "premises", "derivation", "conclusion"), "v2 rule")
    if rule["schema"] != "portsearch-rule-v2" or rule["context"] != _CONTEXT:
        raise ValueError("Unsupported rule schema or mathematical context")
    premises = _premises(rule["premises"])
    conditional = []
    derived = _derive(premises, rule["derivation"], conditional=conditional)
    terminal = rule["conclusion"]
    if type(terminal) is not dict:
        raise ValueError("A terminal must be an object")
    kind = terminal.get("kind")
    used = set()
    hypotheses = ["D_nonzero"]
    if kind == "d_support":
        _fields(terminal, ("kind", "reductions", "equalities", "bound"), "D-support terminal")
        bound = _integer(terminal["bound"], "Support bound", maximum=2)
        if bound not in (0, 2):
            raise ValueError("Only support zero or at most two is an exclusion")
        terms = _normalize(_D, terminal["reductions"], derived, used)
        support_bound = _odd_classes(terms, terminal["equalities"], derived, used)
        if support_bound > bound:
            raise ValueError("The terminal does not establish its support bound")
        if support_bound:
            hypotheses += ["torsion_free", "U_times_D_zero", "augmentation_U_one"]
    elif kind == "protected_power":
        _fields(terminal, ("kind", "source", "root", "exponent"), "protected power")
        source = _integer(terminal["source"], "Power source", maximum=len(derived) - 1)
        root = _canonical(_word(terminal["root"], "Protected root", nonempty=True))
        exponent = _integer(terminal["exponent"], "Power exponent", minimum=1)
        if root not in ((2,), (6,), (0, 3), (0, 5, 3)):
            raise ValueError("The terminal root is not protected")
        final = _canonical(derived[source])
        if len(final) != len(root) * exponent or any(
            letter != root[i % len(root)] for i, letter in enumerate(final)
        ):
            raise ValueError("The derived relation does not prove the protected power")
        used.add(source)
        support_bound = None
        hypotheses += ["torsion_free", "U_times_D_zero", "augmentation_U_one"]
    elif kind == "odd_factor":
        _fields(terminal, ("kind", "left", "factors", "reductions", "equalities"),
                "odd-factor terminal")
        left = [_word(word, "Left-factor term")
                for word in _sequence(terminal["left"], "Left factor")]
        factors = [_word(word, "Binomial word")
                   for word in _sequence(terminal["factors"], "Binomial factors")]
        if not len(left) % 2 or not factors:
            raise ValueError("Odd augmentation and at least one binomial are required")
        if len(factors) > 12 or len(left) * (1 << len(factors)) > 4096:
            raise ValueError("Odd-factor packet exceeds 4096 expanded terms")
        product = left
        for word in factors:
            product = product + [_reduce(term + word) for term in product]
        terms = _normalize(list(_D) + product, terminal["reductions"], derived, used)
        if _odd_classes(terms, terminal["equalities"], derived, used):
            raise ValueError("The supplied product does not equal D")
        support_bound = None
        hypotheses += ["torsion_free", "U_times_D_zero", "augmentation_U_one"]
    else:
        raise ValueError("Unsupported terminal kind")
    if any(conditional[source] for source in used) and "torsion_free" not in hypotheses:
        hypotheses.append("torsion_free")
    return {
        "proof_sha256": _fingerprint(rule),
        "conclusion": "EXCLUDED_TF_AND_D_NONZERO",
        "context": _CONTEXT,
        "hypotheses": hypotheses,
        "stable_under_added_relations": True,
        "D_support_upper_bound": support_bound,
    }
