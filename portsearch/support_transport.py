"""Bounded symmetry proposals; every transport is checked in matching_verify."""

import random


def transports(types, dependencies, *, limit, seed):
    """Yield identity then at most limit type-preserving renamings.

    This is clause discovery, not symmetry breaking of the matching universe.
    Missing permutations leave work open. Fixed edges need not be preserved:
    the caller discards any transported guard incompatible with its scope.
    """
    identity = list(range(len(types)))
    yield identity, sorted(dependencies)
    cells = [[v for v, t in enumerate(types) if t == kind] for kind in range(7)]
    rng = random.Random(seed)
    seen = {tuple(sorted(dependencies))}
    for _ in range(limit):
        image = identity.copy()
        for cell in cells:
            targets = cell.copy()
            rng.shuffle(targets)
            for source, target in zip(cell, targets):
                image[source] = target
        guard = tuple(sorted((q, image[u], image[v]) for q, u, v in dependencies))
        if guard not in seen:
            seen.add(guard)
            yield image, list(guard)
