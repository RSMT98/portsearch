"""Proof-producing universal clauses from actual graph relators.

Finding no rule is UNKNOWN.  No finite oracle budget proves search closure.
"""

from collections import deque
from math import gcd

from .verify import verify_rule
from .words import canonical_word, inverse, primitive_power, reduce_word


_INV = (4, 3, 5, 1, 0, 2, 7, 6)
_POS = (0, 1, 2, 6)
_ROOTS = frozenset(((2,), (6,), (0, 3), (0, 5, 3)))


def _digits(text):
    return tuple(int(letter) for letter in text)


def seed_rules():
    """Reconstruct and independently check four exact Phase43 implications."""
    specs = (
        ("00124323", "0012432322222", (2,), 5, "product"),
        ("002342", "0023423222221", (2,), 5, "product"),
        ("00630307243", "0064141417243", (0, 3), 5, "overlap"),
        ("0223", "0303053", (2,), 7, "eliminate"),
    )
    rules = []
    for first, second, root, exponent, operation in specs:
        left, right = canonical_word(_digits(first)), canonical_word(_digits(second))
        premises = sorted({left, right})
        a, b = premises.index(left), premises.index(right)
        derivation = [{"op": "premise", "index": index} for index in range(len(premises))]
        if operation == "product":
            derivation.append({"op": "inverse", "source": a})
            derivation.append({"op": "product", "left": len(derivation) - 1, "right": b})
        elif operation == "overlap":
            derivation.append(
                {
                    "op": "overlap",
                    "left": a,
                    "right": b,
                    "left_rotation": 7,
                    "right_rotation": 9,
                    "length": 7,
                }
            )
        else:
            derivation.append({"op": "eliminate", "relation": a, "target": b, "letter": 0})
        rule = {
            "schema": "portsearch-rule-v1",
            "premises": [list(word) for word in premises],
            "derivation": derivation,
            "conclusion": {"root": list(root), "exponent": exponent},
        }
        verify_rule(rule)
        rules.append(rule)
    return rules


def _physical(label, source, target):
    return (label, source, target) if label in _POS else (_INV[label], target, source)


def _library(graph, max_relators, budget):
    """Collect short fundamental cycles of a bounded BFS spanning forest.

    Each visited adjacency slot costs one step.  Free/cyclic normalization and
    rotation preserve a closed occurrence, possibly at another base vertex.
    """
    parent = {}
    parent_label = {}
    seen_edges = set()
    relators = set()
    used = 0

    def path(vertex):
        labels = []
        while parent[vertex] is not None:
            labels.append(parent_label[vertex])
            vertex = parent[vertex]
        labels.reverse()
        return tuple(labels)

    for start in range(len(graph.types)):
        if start in parent:
            continue
        parent[start] = None
        queue = deque([start])
        while queue:
            source = queue.popleft()
            for label, target in enumerate(graph.adj[source]):
                if used >= budget:
                    return sorted(relators, key=lambda word: (len(word), word)), used
                used += 1
                if target < 0:
                    continue
                edge = _physical(label, source, target)
                if edge in seen_edges:
                    continue
                seen_edges.add(edge)
                if target not in parent:
                    parent[target], parent_label[target] = source, label
                    queue.append(target)
                    continue
                word = canonical_word(path(source) + (label,) + inverse(path(target)))
                if word and len(word) <= 64:
                    relators.add(word)
                    if len(relators) > max_relators:
                        relators.remove(max(relators, key=lambda value: (len(value), value)))
    return sorted(relators, key=lambda word: (len(word), word)), used


def _consequence(premises, derivation, word):
    if not word:
        return None
    root, exponent = primitive_power(word)
    if root not in _ROOTS:
        return None
    rule = {
        "schema": "portsearch-rule-v1",
        "premises": [list(value) for value in premises],
        "derivation": derivation,
        "conclusion": {"root": list(root), "exponent": exponent},
    }
    verify_rule(rule)
    return rule


def _eliminate(relation, target, letter):
    occurrences = [index for index, value in enumerate(relation) if value in (letter, _INV[letter])]
    if len(occurrences) != 1:
        return None
    position = occurrences[0]
    before, after = relation[:position], relation[position + 1 :]
    replacement = (
        inverse(before) + inverse(after)
        if relation[position] == letter
        else after + before
    )
    replacement = reduce_word(replacement)
    opposite = inverse(replacement)
    output = []
    for value in target:
        output.extend(replacement if value == letter else opposite if value == _INV[letter] else (value,))
    return reduce_word(output)


def _pair_trials(left, right):
    """Yield elementary inference attempts fairly interleaved across pairs."""
    premises = sorted({left, right})
    a, b = premises.index(left), premises.index(right)
    base = [{"op": "premise", "index": index} for index in range(len(premises))]
    if left != right:
        for relation, target, relation_id, target_id in (
            (left, right, a, b),
            (right, left, b, a),
        ):
            for letter in _POS:
                result = _eliminate(relation, target, letter)
                node = {
                    "op": "eliminate",
                    "relation": relation_id,
                    "target": target_id,
                    "letter": letter,
                }
                yield premises, base + [node], result
    for invert_left in (False, True):
        for invert_right in (False, True):
            derivation = list(base)
            left_id, right_id = a, b
            first, second = left, right
            if invert_left:
                left_id = len(derivation)
                derivation.append({"op": "inverse", "source": a})
                first = inverse(left)
            if invert_right:
                right_id = len(derivation)
                derivation.append({"op": "inverse", "source": b})
                second = inverse(right)
            for rotation_left in range(len(first)):
                rotated_left = first[rotation_left:] + first[:rotation_left]
                for rotation_right in range(len(second)):
                    rotated_right = second[rotation_right:] + second[:rotation_right]
                    length = 0
                    for x, y in zip(rotated_left, rotated_right):
                        if x != y:
                            break
                        length += 1
                    node = {
                        "op": "overlap",
                        "left": left_id,
                        "right": right_id,
                        "left_rotation": rotation_left,
                        "right_rotation": rotation_right,
                        "length": length,
                    }
                    result = (
                        reduce_word(inverse(rotated_left[length:]) + rotated_right[length:])
                        if length
                        else None
                    )
                    yield premises, derivation + [node], result


class _ClosureLimit(Exception):
    pass


class _ClosureFound(Exception):
    def __init__(self, source, root, exponent):
        self.source = source
        self.root = root
        self.exponent = exponent


class _Closure:
    """Bounded unconditional consequences, with retained generator definitions."""

    _WORD_LIMIT = 128
    _REFERENCES = {
        "premise": (),
        "inverse": ("source",),
        "product": ("left", "right"),
        "conjugate": ("source",),
        "overlap": ("left", "right"),
        "eliminate": ("relation", "target"),
    }

    def __init__(self, relators, steps):
        self.premises = tuple(sorted(relators))
        self.remaining = steps
        self.nodes = []
        self.words = []
        self.known = {}
        self.active = set(self.premises)
        self.definitions = {}

    def _spend(self):
        if not self.remaining:
            raise _ClosureLimit
        self.remaining -= 1

    def _reduce(self, chunks):
        stack = []
        for chunk in chunks:
            for letter in chunk:
                if stack and stack[-1] == _INV[letter]:
                    stack.pop()
                else:
                    stack.append(letter)
                    if len(stack) > self._WORD_LIMIT:
                        raise _ClosureLimit
        return tuple(stack)

    def _emit(self, node, word):
        self._spend()
        if len(word) > self._WORD_LIMIT:
            raise _ClosureLimit
        index = len(self.nodes)
        self.nodes.append(node)
        self.words.append(word)
        if word:
            root, exponent = primitive_power(word)
            if root in _ROOTS:
                raise _ClosureFound(index, root, exponent)
        return index

    def _orient(self, index, desired):
        word = self.words[index]
        if word == desired:
            return index
        rotation = next(
            (offset for offset in range(len(word)) if word[offset:] + word[:offset] == desired),
            None,
        )
        if rotation is None:
            index = self._emit({"op": "inverse", "source": index}, inverse(word))
            word = self.words[index]
            rotation = next(
                offset for offset in range(len(word)) if word[offset:] + word[:offset] == desired
            )
        if rotation:
            by = word[:rotation]
            index = self._emit(
                {"op": "conjugate", "source": index, "by": list(by)},
                self._reduce((inverse(by), word, by)),
            )
        return index

    def _derive(self, node, word):
        if not word:
            return ()
        canonical = canonical_word(word)
        if canonical in self.known:
            return canonical
        index = self._emit(node, word)
        begin, end = 0, len(word)
        while end - begin > 1 and word[begin] == _INV[word[end - 1]]:
            begin += 1
            end -= 1
        if begin:
            by = word[:begin]
            index = self._emit(
                {"op": "conjugate", "source": index, "by": list(by)},
                self._reduce((inverse(by), word, by)),
            )
        self.known[canonical] = self._orient(index, canonical)
        return canonical

    def _substitute(self, word, letter, replacement):
        opposite = inverse(replacement)
        return self._reduce(
            replacement if value == letter else opposite if value == _INV[letter] else (value,)
            for value in word
        )

    def _elimination(self):
        best = None
        for relation in sorted(self.active):
            for letter in _POS:
                self._spend()
                offset = -1
                for position, value in enumerate(relation):
                    if value in (letter, _INV[letter]):
                        if offset >= 0:
                            offset = -1
                            break
                        offset = position
                if offset < 0:
                    continue
                before, after = relation[:offset], relation[offset + 1 :]
                replacement = (
                    self._reduce((inverse(before), inverse(after)))
                    if relation[offset] == letter
                    else self._reduce((after, before))
                )
                candidate = (len(replacement), letter, relation, replacement)
                if best is None or candidate < best:
                    best = candidate
        return best

    def _eliminate(self, letter, relation, replacement):
        source = self.known[relation]

        def replace(target):
            return self._derive(
                {"op": "eliminate", "relation": source, "target": self.known[target], "letter": letter},
                self._substitute(target, letter, replacement),
            )

        active = set()
        for target in sorted(self.active - {relation}):
            self._spend()
            result = replace(target)
            if result:
                active.add(result)
        for generator, target in self.definitions.items():
            self._spend()
            if any(value in (letter, _INV[letter]) for value in target):
                self.definitions[generator] = replace(target)
        self.definitions[letter] = relation
        self.active = active

    def _overlap_trials(self):
        # If both suffixes start with C, inverse(C P) C Q reduces to
        # inverse(P) Q. All eligible lengths through the LCP therefore give
        # the same consequence: index only floor(len(source)/2)+1.
        prefixes = {}
        periods = {}
        lengths = set()
        for source in sorted(self.active):
            self._spend()
            length = len(source) // 2 + 1
            period = len(primitive_power(source)[0])
            periods[source] = period
            lengths.add(length)
            for sign, word in ((1, source), (-1, inverse(source))):
                for rotation in range(period):
                    self._spend()
                    oriented = word[rotation:] + word[:rotation] if rotation else word
                    prefixes.setdefault(oriented[:length], []).append(
                        (source, sign, rotation, oriented)
                    )
        lengths = sorted(lengths)
        for target in sorted(self.active):
            for rotation in range(periods[target]):
                oriented = target[rotation:] + target[:rotation] if rotation else target
                for length in lengths:
                    if length > len(target):
                        break
                    self._spend()
                    for source, sign, source_rotation, word in prefixes.get(oriented[:length], ()):
                        # Self matches were already excluded as inferences;
                        # do not charge them as candidates or reduce them.
                        if source == target:
                            continue
                        self._spend()
                        common = length
                        while common < min(len(word), len(oriented)) and word[common] == oriented[common]:
                            common += 1
                        result = canonical_word(self._reduce((inverse(word[common:]), oriented[common:])))
                        if len(result) >= len(target):
                            continue
                        yield (
                            len(result) - len(target), len(result), result,
                            source, target, sign, source_rotation, rotation, common,
                        )

    def _overlap(self):
        return min(self._overlap_trials(), default=None)

    def _replace_overlap(self, choice):
        _, _, result, source, target, sign, a, b, length = choice
        index = self.known[source]
        first = source
        if sign == -1:
            first = inverse(source)
            index = self._emit({"op": "inverse", "source": index}, first)
        first, second = first[a:] + first[:a], target[b:] + target[:b]
        result = self._derive(
            {
                "op": "overlap", "left": index, "right": self.known[target],
                "left_rotation": a, "right_rotation": b, "length": length,
            },
            self._reduce((inverse(first[length:]), second[length:])),
        )
        self.active.remove(target)
        if result:
            self.active.add(result)

    def _as_word(self, index, desired):
        begin, end = 0, len(desired)
        while end - begin > 1 and desired[begin] == _INV[desired[end - 1]]:
            begin += 1
            end -= 1
        index = self._orient(index, desired[begin:end])
        if begin:
            prefix = desired[:begin]
            index = self._emit(
                {"op": "conjugate", "source": index, "by": list(inverse(prefix))},
                self._reduce((prefix, self.words[index], inverse(prefix))),
            )
        return index

    def _substitution_relation(self, substitutions):
        # For a_i=v_i, multiply conjugates of a_i v_i^-1 by the
        # preceding image prefixes: their product is r image(r)^-1.
        prefix = ()
        relation = None
        for letter, replacement, source in substitutions:
            if source is not None:
                delta = self._reduce(((letter,), inverse(replacement)))
                index = self._orient(source, delta)
                if prefix:
                    index = self._emit(
                        {"op": "conjugate", "source": index, "by": list(inverse(prefix))},
                        self._reduce((prefix, self.words[index], inverse(prefix))),
                    )
                if relation is not None:
                    index = self._emit(
                        {"op": "product", "left": relation, "right": index},
                        self._reduce((self.words[relation], self.words[index])),
                    )
                relation = index
            prefix = self._reduce((prefix, replacement))
        return relation

    def _transport_roots(self):
        if not self.definitions:
            return
        images = {}
        for generator, relation in self.definitions.items():
            self._spend()
            images[generator] = (
                _eliminate(relation, (generator,), generator), self.known[relation]
            )
        powers = {}
        for source in sorted(self.active):
            self._spend()
            primitive, exponent = primitive_power(source)
            powers.setdefault(primitive, []).append((source, exponent))
        for root in sorted(_ROOTS, key=lambda word: (len(word), word)):
            self._spend()
            substitutions = []
            changed = False
            for letter in root:
                generator = letter if letter in _POS else _INV[letter]
                if generator in images:
                    replacement, source = images[generator]
                    changed = True
                    if generator != letter:
                        replacement = inverse(replacement)
                else:
                    replacement, source = (letter,), None
                substitutions.append((letter, replacement, source))
            if not changed:
                continue
            image = self._reduce(value for _, value, _ in substitutions)
            if not image:
                index = self._substitution_relation(substitutions)
                raise _ClosureFound(index, root, 1)
            primitive, multiplicity = primitive_power(image)
            best = None
            for source, power in powers.get(primitive, ()):
                self._spend()
                divisor = gcd(power, multiplicity)
                exponent, repeats = power // divisor, multiplicity // divisor
                if max(
                    exponent * (len(root) + len(image)),
                    (2 * exponent - 1) * len(image) + len(root),
                ) > self._WORD_LIMIT:
                    continue
                candidate = (exponent, repeats, source)
                if best is None or candidate < best:
                    best = candidate
            if best is None:
                continue
            exponent, repeats, source = best
            defining = self._substitution_relation(substitutions)
            base = power = self.known[source]
            for _ in range(1, repeats):
                power = self._emit(
                    {"op": "product", "left": power, "right": base},
                    self._reduce((self.words[power], self.words[base])),
                )
            image_power = self._reduce(image for _ in range(exponent))
            power = self._as_word(power, image_power)
            telescope = defining
            prefix = image
            for _ in range(1, exponent):
                conjugate = self._emit(
                    {"op": "conjugate", "source": defining, "by": list(inverse(prefix))},
                    self._reduce((prefix, self.words[defining], inverse(prefix))),
                )
                telescope = self._emit(
                    {"op": "product", "left": telescope, "right": conjugate},
                    self._reduce((self.words[telescope], self.words[conjugate])),
                )
                prefix = self._reduce((prefix, image))
            self._emit(
                {"op": "product", "left": telescope, "right": power},
                self._reduce((self.words[telescope], self.words[power])),
            )

    def _finish(self, found):
        used = set()
        pending = [found.source]
        while pending:
            index = pending.pop()
            if index in used:
                continue
            used.add(index)
            node = self.nodes[index]
            pending.extend(node[field] for field in self._REFERENCES[node["op"]])
        ordered = sorted(used)
        remap = {old: new for new, old in enumerate(ordered)}
        premises = sorted({
            self.nodes[index]["index"] for index in ordered
            if self.nodes[index]["op"] == "premise"
        })
        premise_map = {old: new for new, old in enumerate(premises)}
        derivation = []
        for index in ordered:
            node = dict(self.nodes[index])
            for field in self._REFERENCES[node["op"]]:
                node[field] = remap[node[field]]
            if node["op"] == "premise":
                node["index"] = premise_map[node["index"]]
            derivation.append(node)
        rule = {
            "schema": "portsearch-rule-v1",
            "premises": [list(self.premises[index]) for index in premises],
            "derivation": derivation,
            "conclusion": {"root": list(found.root), "exponent": found.exponent},
        }
        verify_rule(rule)
        return [rule]

    def run(self):
        try:
            for index, word in enumerate(self.premises):
                self.known[word] = self._emit({"op": "premise", "index": index}, word)
            while True:
                self._transport_roots()
                if not self.active:
                    break
                choice = self._elimination()
                if choice is not None:
                    _, letter, relation, replacement = choice
                    self._eliminate(letter, relation, replacement)
                    continue
                choice = self._overlap()
                if choice is None:
                    break
                self._replace_overlap(choice)
        except _ClosureFound as found:
            return self._finish(found)
        except _ClosureLimit:
            pass
        return []


def discover(graph, max_relators=24, max_steps=1000, strategy="pairwise"):
    """Return checked rules only; bounded failure is not an exclusion.

    At most one third of the step budget scans graph adjacency.  Remaining
    steps examine seed matches, individual relators, and single overlap or
    one-occurrence elimination consequences.  The default pairwise strategy is
    unchanged. Closure reuses derived relations and retained generator
    definitions, returning at most one checked rule. Its remaining budget
    counts generator checks, substitution targets, overlap period scans,
    distinct oriented entries, prefix lookups and nonself candidates,
    root-transport indexing/candidates, and proof nodes. Periodic rotations
    do not repeat identical words; self matches are not inference candidates.
    Intermediate reduced words/stacks are capped at 128 letters. Exhausting
    either limit is UNKNOWN, including on partial graphs.
    """
    for name, value in (("max_relators", max_relators), ("max_steps", max_steps)):
        if type(value) is not int or value < 0:
            raise ValueError(f"{name} must be a nonnegative integer")
    if strategy not in ("pairwise", "closure", "goals", "factors"):
        raise ValueError("strategy must be pairwise, closure, goals, or factors")
    if not max_relators or not max_steps:
        return []
    if strategy in ("goals", "factors"):
        from .obstructions import even_z_obstruction
        found, probes = even_z_obstruction(graph, max_steps=max_steps // 3)
        if found is not None:
            return [found[0]]
        max_steps -= probes
    relators, used = _library(graph, max_relators, max(1, max_steps // 3))
    if not relators or used >= max_steps:
        return []
    if strategy == "factors":
        from .factor_synthesis import propose
        return propose(relators, max_steps=max_steps - used)
    if strategy == "goals":
        from .obstructions import GoalClosure
        return GoalClosure(relators, max_steps - used).run()
    if strategy == "closure":
        return _Closure(relators, max_steps - used).run()
    rules, ids = [], set()

    def admit(rule):
        if rule is not None:
            rule_id = verify_rule(rule)
            if rule_id not in ids:
                ids.add(rule_id)
                rules.append(rule)

    present = set(relators)
    for rule in seed_rules():
        if used >= max_steps:
            return rules
        used += 1
        if all(tuple(premise) in present for premise in rule["premises"]):
            admit(rule)
    for word in relators:
        if used >= max_steps:
            return rules
        used += 1
        admit(_consequence([word], [{"op": "premise", "index": 0}], word))
    pairs = deque(
        _pair_trials(left, right)
        for index, left in enumerate(relators)
        for right in relators[index:]
    )
    while pairs and used < max_steps:
        trials = pairs.popleft()
        try:
            premises, derivation, result = next(trials)
        except StopIteration:
            continue
        used += 1
        if result is not None:
            admit(_consequence(premises, derivation, result))
        pairs.append(trials)
    return rules
