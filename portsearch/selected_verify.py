"""Check selected charts from their local incoming x and y parent tuples.

Targets 0..a-1 receive x, targets a..2a-1 receive y, and the last c vertices
are roots. The incoming label determines a nonroot's type, so the two ordered
child slots suffice to encode a tree. A cycle needs its forward labels and the
other child at each source, up to rotation but not reflection.
"""

from math import factorial
from sys import intern


def _ports(parents, n):
    # '.' means vacant, None means occupied but not yet peeled.
    slots = ['.'] * n
    for p in parents:
        if type(p) is not int or not 0 <= p < n or slots[p] is None:
            raise ValueError("Expected distinct local source IDs for each label")
        slots[p] = None
    return slots


def _cycle(backwards):
    word = tuple(reversed(backwards))
    least = word
    for shift in range(1, len(word)):
        rotation = word[shift:] + word[:shift]
        if rotation == word:
            # The first return is the period. Every later rotation repeats one
            # already seen; multiples of this shift are exactly the stabilizer.
            return least, len(word) // shift
        if rotation < least:
            least = rotation
    return least, 1


def _decompose(a, c, x, y):
    if (type(a) is not int or type(c) is not int or a < 0 or c < 0 or a + c == 0):
        raise ValueError("Expected nonnegative counts and a nonempty selected inventory")
    if type(x) is not tuple or type(y) is not tuple or len(x) != a or len(y) != a:
        raise ValueError("Expected one parent tuple of length a per label")
    n = 2 * a + c
    left = _ports(x, n)
    right = _ports(y, n)

    # Peel leaves toward their parents. Each vertex becomes ready exactly when
    # its last occupied slot acquires a code. Keep only the live subtree codes.
    ready = [v for v in range(n) if left[v] is not None and right[v] is not None]
    roots = []
    for v in ready:
        code = f"({left[v]}{right[v]})"
        left[v] = right[v] = '.'
        if v < a:
            p = x[v]
            left[p] = code
            if right[p] is not None:
                ready.append(p)
        elif v < 2 * a:
            p = y[v - a]
            right[p] = code
            if left[p] is not None:
                ready.append(p)
        else:
            # Many keys in the caller's coverage set share component strings.
            roots.append(intern(code))

    # Residual vertices have outdegree >= 1 and indegree <= 1, hence both
    # equal one. Follow parents, marking each used source port as consumed.
    cycles = []
    rotations = 1
    for start in range(2 * a):
        if left[start] is not None and right[start] is not None:
            continue
        backwards = []
        v = start
        while True:
            if v < a:
                v = x[v]
                backwards.append((0, intern(right[v])))
                left[v] = '.'
            else:
                v = y[v - a]
                backwards.append((1, intern(left[v])))
                right[v] = '.'
            if v == start:
                break
        cycle, order = _cycle(backwards)
        cycles.append(cycle)
        rotations *= order
    roots.sort()
    cycles.sort()
    return (tuple(roots), tuple(cycles)), rotations


def chart_key(a, c, x, y):
    """Return the sorted (rooted trees, decorated directed cycles) orbit key."""
    return _decompose(a, c, x, y)[0]


def _component_order(codes):
    # Equal components permute freely. Each run of length m contributes m!.
    order = run = 1
    for i in range(1, len(codes)):
        if codes[i] == codes[i - 1]:
            run += 1
            order *= run
        else:
            run = 1
    return order


def check(a, c, x, y, weight):
    """Verify one named orbit size and return its key, not a census claim."""
    if type(weight) is not int or weight <= 0:
        raise ValueError("Expected a positive integer orbit weight")
    key, rotations = _decompose(a, c, x, y)
    # A fixed root or cycle vertex fixes its entire hanging tree by port order.
    stabilizer = rotations * _component_order(key[0]) * _component_order(key[1])
    if weight * stabilizer != factorial(a) ** 2 * factorial(c):
        raise ValueError("Incorrect selected chart orbit weight")
    return key
