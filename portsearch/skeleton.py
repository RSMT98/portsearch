"""Selected x/y skeletons for unrestricted uniform B(1) and B(3).

Vertex t*k+i is copy i of type t. No connectivity or cycle tests apply here;
all w/z matchings, including all names of type 4, remain free.
"""

from collections.abc import Iterator
from itertools import combinations, permutations, product

_Sources = tuple[int, ...]
_SELECTED_TYPES = (1, 3, 5)


def _selected(k: int) -> _Sources:
    if type(k) is not int or k not in (1, 3):
        raise ValueError("Skeletons require uniform k=1 or k=3")
    return tuple(t * k + i for t in _SELECTED_TYPES for i in range(k))


def charts(k: int) -> Iterator[tuple[_Sources, _Sources, int]]:
    """Yield lexicographically least internal patterns and their named counts.

    Tuple entries are sources in increasing target order (type 1 for x,
    type 3 for y). First minimize x, then minimize y under the stabilizer of
    that x. Every distinct x image has the same number of paired y images.
    """
    injections = tuple(permutations(_selected(k), k))
    group = []
    for orders in product(permutations(range(k)), repeat=3):
        # Each order gives the old target indices in new order. Sources move
        # in the opposite direction, by the same permutation within each type.
        rename = {t * k + old: t * k + new
                  for t, order in zip(_SELECTED_TYPES, orders)
                  for new, old in enumerate(order)}
        group.append((rename, orders[0], orders[1]))

    seen_x = set()
    for x in injections:
        if x in seen_x:
            continue
        stabilizer = []
        for rename, x_order, y_order in group:
            image = tuple(rename[x[i]] for i in x_order)
            seen_x.add(image)
            if image == x:
                stabilizer.append((rename, y_order))
        x_weight = len(group) // len(stabilizer)
        seen_y = set()
        for y in injections:
            if y in seen_y:
                continue
            orbit = {tuple(rename[y[i]] for i in order) for rename, order in stabilizer}
            seen_y.update(orbit)
            yield x, y, x_weight * len(orbit)


def attachments(k: int, x_sources: _Sources, y_sources: _Sources
                ) -> Iterator[tuple[_Sources, _Sources]]:
    """Yield all type-2 source pairs, naming the targets by increasing x source.

    The unused x and y sources in sorted order name types 0 and 6 respectively.
    Do not quotient by any remaining internal automorphisms: distinct pairings
    in the same chart must still be covered, even if they are isomorphic.
    """
    selected = _selected(k)

    def unused(sources: _Sources) -> _Sources:
        if (len(sources) != k or any(type(v) is not int or v not in selected for v in sources)
                or len(set(sources)) != k):
            raise ValueError("Internal sources must be k distinct selected vertices per label")
        return tuple(v for v in selected if v not in sources)

    yield from product(combinations(unused(x_sources), k), permutations(unused(y_sources), k))
