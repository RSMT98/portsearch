"""Free-group word operations for the Phase 41--43 signed alphabet."""

import hashlib
import json


INV = (4, 3, 5, 1, 0, 2, 7, 6)


def _letters(word):
    try:
        letters = tuple(word)
    except TypeError as exc:
        raise ValueError("A word must be an iterable of signed-letter integers") from exc
    if any(type(letter) is not int or not 0 <= letter < 8 for letter in letters):
        raise ValueError("Letters must be integers in the Phase 41--43 alphabet 0..7")
    return letters


def reduce_word(word):
    """Freely reduce a word; neither strings nor booleans are letters."""
    stack = []
    for letter in _letters(word):
        if stack and stack[-1] == INV[letter]:
            stack.pop()
        else:
            stack.append(letter)
    return tuple(stack)


def inverse(word):
    """Invert a word without changing its spelling by free reduction."""
    return tuple(INV[letter] for letter in reversed(_letters(word)))


def cyclic_reduce(word):
    """Freely reduce, then remove inverse pairs at the two ends."""
    reduced = reduce_word(word)
    begin, end = 0, len(reduced)
    while end - begin > 1 and reduced[begin] == INV[reduced[end - 1]]:
        begin += 1
        end -= 1
    return reduced[begin:end]


def _least_rotation(word):
    """Booth's algorithm, with no doubled-word allocation."""
    size = len(word)
    if size < 2:
        return word
    left, right, matched = 0, 1, 0
    while left < size and right < size and matched < size:
        a = word[(left + matched) % size]
        b = word[(right + matched) % size]
        if a == b:
            matched += 1
            continue
        if a > b:
            left += matched + 1
            if left == right:
                left += 1
        else:
            right += matched + 1
            if left == right:
                right += 1
        matched = 0
    start = min(left, right)
    return word[start:] + word[:start]


def canonical_word(word):
    """Choose the least cyclic spelling, allowing inversion."""
    reduced = cyclic_reduce(word)
    if not reduced:
        return ()
    return min(_least_rotation(reduced), _least_rotation(inverse(reduced)))


def primitive_power(word):
    """Return a canonical primitive root and its positive power exponent."""
    reduced = cyclic_reduce(word)
    if not reduced:
        raise ValueError("The identity word has no positive primitive power")
    prefix = [0] * len(reduced)
    for index in range(1, len(reduced)):
        matched = prefix[index - 1]
        while matched and reduced[index] != reduced[matched]:
            matched = prefix[matched - 1]
        if reduced[index] == reduced[matched]:
            matched += 1
        prefix[index] = matched
    period = len(reduced) - prefix[-1]
    if len(reduced) % period:
        period = len(reduced)
    return canonical_word(reduced[:period]), len(reduced) // period


def canonical_json(obj):
    """Use one deterministic, finite-number-only JSON representation."""
    try:
        return json.dumps(
            obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False
        )
    except (TypeError, ValueError) as exc:
        raise ValueError("The object has no canonical JSON representation") from exc


def fingerprint(obj):
    return hashlib.sha256(canonical_json(obj).encode("utf-8")).hexdigest()
