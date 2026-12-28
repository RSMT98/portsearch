"""Exact size exclusions for a declared girth constraint, not for all groups."""

from functools import lru_cache
from math import isqrt


_ODD_PROFILE_SCHEMA = "portsearch-odd-profile-range-v3"
_LEGACY_SCOPE = "connected uniform B graphs with the declared minimum girth"
_ODD_SCOPE = "connected uniform odd B(k) graphs with the declared minimum girth"


def minimum_vertices(girth: int) -> int:
    """Necessary order for complete uniform odd B graphs at the declared girth."""
    if type(girth) is not int or girth < 1:
        raise ValueError("girth must be a positive integer")
    if girth > 4096:
        raise ValueError("girth exceeds the supported arithmetic input limit (4096)")
    return _minimum_vertices(girth)


@lru_cache(maxsize=128)
def _minimum_vertices(girth: int) -> int:
    if girth < 3:
        return 1 if girth == 1 else 3
    count = max(_typed_minimum_vertices(girth), _profile_minimum_vertices(girth))
    if girth % 2:
        return count
    # Odd B graphs are nonbipartite, so every even-girth edge ball misses a vertex.
    return max(count, _degree4_path_minimum_vertices(girth)) + 1


def _degree4_path_minimum_vertices(girth: int) -> int:
    """Edge ball with two degree-4 roots and a degree-4 child, for even g>=4."""
    return 13 * (1 << (girth // 2 - 2)) - 5


def _typed_minimum_vertices(girth: int) -> int:
    # Keep model imports out of the independent certificate replay path.
    from .model import INV, TYPES

    states = tuple((t, a) for t, ports in enumerate(TYPES) for a in ports)
    targets = tuple(
        tuple((t, INV[label]) for t, ports in enumerate(TYPES) if INV[label] in ports)
        for label in range(8)
    )
    trees = {state: 1 for state in states}
    for _ in range(girth // 2 - 1):
        branches = tuple(min(trees[state] for state in choices) for choices in targets)
        next_trees = {}
        for t, ports in enumerate(TYPES):
            total = 1 + sum(branches[label] for label in ports)
            for incoming in ports:
                next_trees[t, incoming] = total - branches[incoming]
        trees = next_trees
    branches = tuple(min(trees[state] for state in choices) for choices in targets)
    if girth % 2:
        return max(1 + sum(branches[label] for label in ports) for ports in TYPES)
    return max(trees[t, label] + branches[label] for t, label in states)


def _profile_minimum_vertices(girth: int) -> int:
    """AHL Note 3 gives n_0(1+sqrt(6), g) for four degree-3 types and three degree-4 types."""
    total_a, total_b = 0, 0
    power_a, power_b = 1, 0
    for _ in range(girth // 2):
        total_a += power_a
        total_b += power_b
        power_a, power_b = 6 * power_b, power_a
    if girth % 2:
        a, b = 1 + total_a + 6 * total_b, total_a + total_b
    else:
        a, b = 2 * total_a, 2 * total_b
    # b*sqrt(6) is irrational unless b=0; no floating-point rounding is involved.
    return a + isqrt(6 * b * b) + (1 if b else 0)


def _checked_moore_minimum_vertices(girth: int) -> int:
    """Frozen v1 tree count, independent of the current bound producer."""
    radius = girth // 2
    total, level = 0, 1
    for _ in range(radius):
        total += level
        level *= 2
    if girth % 2:
        return 1 + 3 * total
    return 2 * total


def _checked_typed_minimum_vertices(girth: int) -> int:
    """Replay v2 with eight label minima, not the producer's 24-state trees."""
    inverse = (4, 3, 5, 1, 0, 2, 7, 6)
    types = (
        (2, 4, 6),
        (0, 1, 4, 5),
        (3, 4, 7),
        (0, 1, 2, 3),
        (2, 5, 7),
        (0, 1, 6, 7),
        (3, 5, 6),
    )
    previous = labels = (1,) * 8
    for _ in range(1, girth // 2):
        previous, labels = labels, tuple(
            1 + min(
                sum(labels[q] for q in ports if q != inverse[label])
                for ports in types if inverse[label] in ports
            )
            for label in range(8)
        )
    if girth % 2:
        return max(1 + sum(labels[q] for q in ports) for ports in types)
    return max(
        1 + sum(previous[q] for q in ports if q != label) + labels[label]
        for ports in types for label in ports
    )


def _checked_profile_minimum_vertices(girth: int) -> int:
    """Reconstruct v2's radical coefficients with a closed geometric sum."""
    pairs, tail = divmod(girth // 2, 2)
    power = 6 ** pairs
    geometric = (power - 1) // 5
    extra = power if tail else 0
    if girth % 2:
        a, b = 1 + 7 * geometric + extra, 2 * geometric + extra
    else:
        a, b = 2 * (geometric + extra), 2 * geometric
    radicand = 6 * b * b
    return a + isqrt(radicand - 1) + 1 if radicand else a


def _checked_degree4_path_minimum_vertices(girth: int) -> int:
    """Replay the forced path's ball count by growing its depth, for even g>=4."""
    count = 8
    for _ in range(2, girth // 2):
        count = 2 * count + 5
    return count


def excluded_range(girth: int, max_k: int | None = None) -> dict:
    if max_k is not None and (type(max_k) is not int or max_k < 1):
        raise ValueError("max_k must be positive, or None for an unbounded interval")
    bound = minimum_vertices(girth)
    upper = (bound - 1) // 7
    if max_k is not None:
        upper = min(upper, max_k)
    if upper % 2 == 0:
        upper -= 1
    return {
        "schema": _ODD_PROFILE_SCHEMA,
        "girth": girth,
        "minimum_vertices": bound,
        "odd_k_from": 1,
        "odd_k_through": max(-1, upper),
        "scope": _ODD_SCOPE,
    }


def verify_range(certificate: dict) -> dict:
    """Replay the certificate's frozen method without calling its producer."""
    keys = {
        "schema", "girth", "minimum_vertices", "odd_k_from",
        "odd_k_through", "scope",
    }
    if not isinstance(certificate, dict) or set(certificate) != keys:
        raise ValueError("invalid size range certificate fields")
    schema = certificate["schema"]
    if schema not in (
        "portsearch-moore-range-v1",
        "portsearch-degree-profile-range-v2",
        "portsearch-odd-profile-range-v3",
    ):
        raise ValueError("unsupported size range certificate")
    g = certificate["girth"]
    if type(g) is not int or not 1 <= g <= 4096:
        raise ValueError("invalid size-bound girth")
    odd_scope = schema == "portsearch-odd-profile-range-v3"
    if certificate["scope"] != (_ODD_SCOPE if odd_scope else _LEGACY_SCOPE):
        raise ValueError("a girth exclusion cannot be promoted to an unrestricted exclusion")
    if type(certificate["minimum_vertices"]) is not int:
        raise ValueError("invalid minimum vertex count")
    upper = certificate["odd_k_through"]
    if type(upper) is not int or upper % 2 != 1 or upper < -1:
        raise ValueError("invalid odd-size interval")
    if type(certificate["odd_k_from"]) is not int or certificate["odd_k_from"] != 1:
        raise ValueError("invalid interval origin")
    if schema == "portsearch-moore-range-v1":
        count = _checked_moore_minimum_vertices(g)
    elif g < 3:
        count = 3 if odd_scope and g == 2 else g
    else:
        count = max(_checked_typed_minimum_vertices(g), _checked_profile_minimum_vertices(g))
        if odd_scope and g % 2 == 0:
            count = max(count, _checked_degree4_path_minimum_vertices(g)) + 1
    if certificate["minimum_vertices"] != count:
        raise ValueError("incorrect minimum vertex count for the certificate schema")
    if upper >= 1 and 7 * upper >= count:
        raise ValueError("the interval includes a size not excluded by the bound")
    return {"status": "CHECKED_GIRTH_RANGE_EXCLUSION", **certificate}
