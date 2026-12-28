"""Independent proof kernel and exhaustive canonical-tree coverage checker.

This module deliberately imports no search, graph, word, or rule producer.
Its conclusions exclude (torsion-free AND D != 0), not either conjunct alone.
"""

import hashlib
import json


_INV = (4, 3, 5, 1, 0, 2, 7, 6)
_POS = (0, 1, 2, 6)
_TYPES = (
    (2, 4, 6),
    (0, 1, 4, 5),
    (3, 4, 7),
    (0, 1, 2, 3),
    (2, 5, 7),
    (0, 1, 6, 7),
    (3, 5, 6),
)
_ROOTS = frozenset(((2,), (6,), (0, 3), (0, 5, 3)))


def _integer(value, name, minimum=0, maximum=None):
    if type(value) is not int or value < minimum:
        raise ValueError(f"{name} must be an integer >= {minimum}")
    if maximum is not None and value > maximum:
        raise ValueError(f"{name} is out of range")
    return value


def _fields(obj, fields, name):
    if type(obj) is not dict or set(obj) != set(fields):
        raise ValueError(f"Invalid fields in {name}")


def _sequence(value, name):
    if not isinstance(value, (list, tuple)):
        raise ValueError(f"{name} must be a sequence")
    return value


def _word(value, name="word", nonempty=False):
    value = _sequence(value, name)
    letters = tuple(_integer(letter, name, maximum=7) for letter in value)
    if nonempty and not letters:
        raise ValueError(f"{name} must be nonempty")
    return letters


def _reduce(word):
    stack = []
    for letter in word:
        if stack and stack[-1] == _INV[letter]:
            stack.pop()
        else:
            stack.append(letter)
    return tuple(stack)


def _inverse(word):
    return tuple(_INV[letter] for letter in reversed(word))


def _cyclic(word):
    word = _reduce(word)
    begin, end = 0, len(word)
    while end - begin > 1 and word[begin] == _INV[word[end - 1]]:
        begin += 1
        end -= 1
    return word[begin:end]


def _rotation(word):
    size = len(word)
    if size < 2:
        return word
    left, right, matched = 0, 1, 0
    while left < size and right < size and matched < size:
        a, b = word[(left + matched) % size], word[(right + matched) % size]
        if a == b:
            matched += 1
            continue
        if a > b:
            left += matched + 1
            if left == right:
                left += 1
        else:
            right += matched + 1
            if right == left:
                right += 1
        matched = 0
    start = min(left, right)
    return word[start:] + word[:start]


def _canonical(word):
    word = _cyclic(word)
    return min(_rotation(word), _rotation(_inverse(word))) if word else ()


def _fingerprint(obj):
    try:
        encoded = json.dumps(
            obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False
        ).encode("utf-8")
    except (TypeError, ValueError) as exc:
        raise ValueError("Invalid JSON proof data") from exc
    return hashlib.sha256(encoded).hexdigest()


def _reference(value, earlier):
    return _integer(value, "Derivation reference", maximum=earlier - 1)


def _eliminate(relation, target, letter):
    positions = [
        index for index, value in enumerate(relation) if value in (letter, _INV[letter])
    ]
    if len(positions) != 1:
        raise ValueError("Elimination needs exactly one occurrence of the generator")
    position = positions[0]
    before, after = relation[:position], relation[position + 1 :]
    # A s B = 1 gives s=A^-1 B^-1.  A s^-1 B = 1 gives s=B A.
    replacement = (
        _inverse(before) + _inverse(after)
        if relation[position] == letter
        else after + before
    )
    replacement = _reduce(replacement)
    opposite = _inverse(replacement)
    stack = []
    for value in target:
        chunk = replacement if value == letter else opposite if value == _INV[letter] else (value,)
        for item in chunk:
            if stack and stack[-1] == _INV[item]:
                stack.pop()
            else:
                stack.append(item)
    return tuple(stack)


def _premises(value):
    premises = tuple(
        _word(word, "Premise", nonempty=True)
        for word in _sequence(value, "Premises")
    )
    if not premises or premises != tuple(sorted(set(premises))):
        raise ValueError("Premises must be nonempty, distinct, and sorted")
    if any(_canonical(word) != word for word in premises):
        raise ValueError("Premises must be cyclically canonical")
    return premises


def _derive(premises, derivation, *, conditional=None):
    derivation = _sequence(derivation, "Derivation")
    if not derivation:
        raise ValueError("A derivation must be nonempty")
    derived = []
    flags = []

    def source_word(reference):
        nonlocal uses_tf
        source = _reference(reference, index)
        uses_tf = uses_tf or flags[source]
        return derived[source]

    for index, node in enumerate(derivation):
        uses_tf = False
        if type(node) is not dict or not isinstance(node.get("op"), str):
            raise ValueError("Invalid derivation node")
        op = node["op"]
        if op == "premise":
            _fields(node, ("op", "index"), "premise node")
            source = _integer(node["index"], "Premise index", maximum=len(premises) - 1)
            word = premises[source]
        elif op == "inverse":
            _fields(node, ("op", "source"), "inverse node")
            word = _inverse(source_word(node["source"]))
        elif op == "product":
            _fields(node, ("op", "left", "right"), "product node")
            left = source_word(node["left"])
            right = source_word(node["right"])
            word = _reduce(left + right)
        elif op == "conjugate":
            _fields(node, ("op", "source", "by"), "conjugate node")
            source = source_word(node["source"])
            by = _word(node["by"], "Conjugating word")
            # "Conjugate by b" means b^-1 r b.
            word = _reduce(_inverse(by) + source + by)
        elif op == "overlap":
            _fields(
                node,
                ("op", "left", "right", "left_rotation", "right_rotation", "length"),
                "overlap node",
            )
            left = _cyclic(source_word(node["left"]))
            right = _cyclic(source_word(node["right"]))
            if not left or not right:
                raise ValueError("Overlap sources must have nonempty cyclic reductions")
            a = _integer(node["left_rotation"], "Left rotation", maximum=len(left) - 1)
            b = _integer(node["right_rotation"], "Right rotation", maximum=len(right) - 1)
            length = _integer(node["length"], "Overlap length", maximum=min(len(left), len(right)))
            left, right = left[a:] + left[:a], right[b:] + right[:b]
            if left[:length] != right[:length]:
                raise ValueError("Overlap prefixes differ")
            word = _reduce(_inverse(left[length:]) + right[length:])
        elif op == "eliminate":
            _fields(node, ("op", "relation", "target", "letter"), "elimination node")
            relation = source_word(node["relation"])
            target = source_word(node["target"])
            letter = _integer(node["letter"], "Eliminated generator", maximum=7)
            if letter not in _POS:
                raise ValueError("Elimination must name a positive generator")
            word = _eliminate(relation, target, letter)
        elif op == "tf_root" and conditional is not None:
            _fields(node, ("op", "source", "root", "exponent"), "TF root node")
            source = _canonical(source_word(node["source"]))
            word = _word(node["root"], "TF root", nonempty=True)
            exponent = _integer(node["exponent"], "TF exponent", minimum=2)
            root = _canonical(word)
            if not root or len(source) != len(root) * exponent or any(
                letter != root[i % len(root)] for i, letter in enumerate(source)
            ):
                raise ValueError("The source does not prove the asserted root power")
            uses_tf = True
        else:
            raise ValueError("Unsupported derivation operation")
        derived.append(word)
        flags.append(uses_tf)
    if conditional is not None:
        conditional.extend(flags)
    return derived


def verify_rule(rule):
    """Replay a versioned exclusion; v1 retains its original four-root meaning."""
    if type(rule) is dict and rule.get("schema") == "portsearch-rule-v2":
        from .algebra_verify import verify_exclusion
        return verify_exclusion(rule)["proof_sha256"]
    _fields(rule, ("schema", "premises", "derivation", "conclusion"), "rule")
    if rule["schema"] != "portsearch-rule-v1":
        raise ValueError("Unsupported rule schema")
    premises = _premises(rule["premises"])
    derived = _derive(premises, rule["derivation"])
    conclusion = rule["conclusion"]
    _fields(conclusion, ("root", "exponent"), "conclusion")
    root = _canonical(_word(conclusion["root"], "Conclusion root", nonempty=True))
    exponent = _integer(conclusion["exponent"], "Conclusion exponent", minimum=1)
    if root not in _ROOTS:
        raise ValueError("The conclusion is not a universal B root class")
    final = _canonical(derived[-1])
    if len(final) != len(root) * exponent or any(
        letter != root[index % len(root)] for index, letter in enumerate(final)
    ):
        raise ValueError("The derived word does not prove the conclusion")
    return _fingerprint(rule)


def _physical(label, source, target):
    return (label, source, target) if label in _POS else (_INV[label], target, source)


class _Graph:
    """A checker-local port graph, also used to replay canonical growth."""

    def __init__(self, k, types, inventory=None):
        self.k = k
        self.inventory = (k,) * 7 if inventory is None else tuple(inventory)
        self.types = list(types)
        self.adj = [[-1] * 8 for _ in types]
        self.counts = [self.types.count(typ) for typ in range(7)]
        self.edges = []
        self.history = []

    def link(self, label, source, target):
        opposite = _INV[label]
        if label not in _TYPES[self.types[source]] or opposite not in _TYPES[self.types[target]]:
            raise ValueError("An edge uses a port absent from its vertex type")
        if self.adj[source][label] != -1 or self.adj[target][opposite] != -1:
            raise ValueError("An edge duplicates an occupied physical port")
        self.adj[source][label] = target
        self.adj[target][opposite] = source
        self.edges.append(_physical(label, source, target))

    def next_port(self):
        for vertex, typ in enumerate(self.types):
            for label in _TYPES[typ]:
                if self.adj[vertex][label] == -1:
                    return vertex, label
        return None

    def choices(self):
        port = self.next_port()
        if port is None:
            return []
        opposite = _INV[port[1]]
        existing = [
            vertex
            for vertex, typ in enumerate(self.types)
            if opposite in _TYPES[typ] and self.adj[vertex][opposite] == -1
        ]
        existing.extend(
            -(typ + 1)
            for typ in range(7)
            if self.counts[typ] < self.inventory[typ] and opposite in _TYPES[typ]
        )
        return existing

    def push(self, choice):
        source, label = self.next_port()
        fresh = choice < 0
        if fresh:
            typ = -choice - 1
            target = len(self.types)
            self.types.append(typ)
            self.adj.append([-1] * 8)
            self.counts[typ] += 1
        else:
            target = choice
        self.link(label, source, target)
        self.history.append(fresh)

    def pop(self):
        label, source, target = self.edges.pop()
        self.adj[source][label] = -1
        self.adj[target][_INV[label]] = -1
        if self.history.pop():
            self.counts[self.types.pop()] -= 1
            self.adj.pop()

    @property
    def complete(self):
        return len(self.types) == sum(self.inventory) and self.next_port() is None

    def dump(self):
        return {
            **({"k": self.k} if self.k is not None else
               {"schema": "portsearch-graph-v2", "inventory": list(self.inventory)}),
            "types": list(self.types),
            "edges": [list(edge) for edge in self.edges],
        }


def _scope(k, girth):
    _integer(k, "k", minimum=1)
    if k % 2 == 0:
        raise ValueError("k must be odd")
    _integer(girth, "Girth", minimum=1)


def verify_graph(graph_dump, complete=False):
    """Validate quotas and physical inverse ports; return a checker-local view."""
    if type(complete) is not bool:
        raise ValueError("complete must be a boolean")
    if type(graph_dump) is dict and graph_dump.get("schema") == "portsearch-graph-v2":
        _fields(graph_dump, ("schema", "inventory", "types", "edges"), "v2 graph")
        inventory = tuple(_integer(n, "Inventory count") for n in
                          _sequence(graph_dump["inventory"], "Inventory"))
        if len(inventory) != 7 or not any(inventory):
            raise ValueError("Inventory must have seven counts and be nonempty")
        for label in _POS:
            positive = sum(inventory[i] for i in range(7) if label in _TYPES[i])
            negative = sum(inventory[i] for i in range(7) if _INV[label] in _TYPES[i])
            if positive != negative:
                raise ValueError("The inventory has unbalanced signed ports")
        k = None
    else:
        _fields(graph_dump, ("k", "types", "edges"), "graph")
        k = graph_dump["k"]
        _scope(k, 1)
        inventory = (k,) * 7
    types = [
        _integer(typ, "Vertex type", maximum=6)
        for typ in _sequence(graph_dump["types"], "Vertex types")
    ]
    if len(types) > sum(inventory):
        raise ValueError("The graph has too many vertices")
    graph = _Graph(k, types, inventory)
    if any(count > quota for count, quota in zip(graph.counts, inventory)):
        raise ValueError("A vertex type exceeds its quota")
    for edge in _sequence(graph_dump["edges"], "Edges"):
        edge = _sequence(edge, "Edge")
        if len(edge) != 3:
            raise ValueError("An edge needs a label and two endpoints")
        label = _integer(edge[0], "Edge label", maximum=7)
        source = _integer(edge[1], "Edge source", maximum=len(types) - 1)
        target = _integer(edge[2], "Edge target", maximum=len(types) - 1)
        graph.link(label, source, target)
    if complete and not graph.complete:
        raise ValueError("The graph does not fill its complete inventory")
    return graph


def _rules(rules):
    try:
        iterator = iter(rules)
    except TypeError as exc:
        raise ValueError("Rules must be iterable") from exc
    checked = {}
    for rule in iterator:
        checked[verify_rule(rule)] = rule
    return checked


def _walk(graph, labels, vertices, exponent=1):
    vertices = _sequence(vertices, "Walk vertices")
    length = len(labels) * exponent
    if not length or len(vertices) != length + 1:
        raise ValueError("Walk length does not match its word")
    for vertex in vertices:
        _integer(vertex, "Walk vertex", maximum=len(graph.types) - 1)
    if vertices[0] != vertices[-1]:
        raise ValueError("A premise or rejection walk must be closed")
    dependencies = []
    for index in range(length):
        source, target = vertices[index], vertices[index + 1]
        label = labels[index % len(labels)]
        if graph.adj[source][label] != target:
            raise ValueError("A claimed walk edge is absent")
        dependencies.append(_physical(label, source, target))
    return dependencies


def _rejection(graph, certificate, girth, checked_rules):
    if type(certificate) is not dict or not isinstance(certificate.get("kind"), str):
        raise ValueError("Invalid rejection certificate")
    kind = certificate["kind"]
    if kind not in ("girth", "hall") and sum(graph.inventory[i] for i in (1, 3, 5)) % 2 != 1:
        raise ValueError("This goal exclusion requires an odd total selected inventory")
    if kind == "universal_power":
        _fields(certificate, ("kind", "root", "exponent", "vertices"), "power certificate")
        root = _word(certificate["root"], "Power root", nonempty=True)
        if _canonical(root) not in _ROOTS:
            raise ValueError("The power is not a universal B root")
        exponent = _integer(certificate["exponent"], "Power exponent", minimum=1)
        return _walk(graph, root, certificate["vertices"], exponent)
    if kind == "deduction_power":
        _fields(certificate, ("kind", "receipt"), "deduction power")
        from .deduction_verify import verify as verify_completion
        report = verify_completion(graph.adj, certificate["receipt"])
        if report["outcome"] != "VERIFIED_ORDINARY_ROOT_POWER":
            raise ValueError("An UNKNOWN completion receipt is not a rejection")
        # Original forest relations are globally shared; no component-root
        # identification is assumed. The conservative guard retains all edges.
        return graph.edges
    if kind == "core_power":
        if not graph.complete:
            raise ValueError("Core-power B exclusions require a complete source graph")
        from .core_verify import verify_B_exclusion

        verify_B_exclusion(graph.adj, certificate)
        # Folding preserves the marked normal closure, not geometric girth or
        # B vertex types. Keep the entire complete source as the dependency;
        # no core geometry or unsupported ancestor is used as a pruning proof.
        return graph.edges
    if kind == "potential_support_v1":
        from .support_verify import verify_support
        return verify_support(graph, certificate)
    if kind == "small_support_generator_power":
        from .component_verify import verify_small_support_power
        return verify_small_support_power(graph, certificate)
    if kind == "small_odd_component":
        from .component_verify import verify_small_odd_component
        return verify_small_odd_component(graph, certificate)
    if kind == "relator_clause":
        _fields(certificate, ("kind", "rule_id", "occurrences"), "clause certificate")
        rule_id = certificate["rule_id"]
        if not isinstance(rule_id, str) or rule_id not in checked_rules:
            raise ValueError("The clause does not name a checked rule")
        premises = checked_rules[rule_id]["premises"]
        occurrences = _sequence(certificate["occurrences"], "Premise occurrences")
        if len(occurrences) != len(premises):
            raise ValueError("Every conjunct needs a closed-path occurrence")
        dependencies = []
        for index, occurrence in enumerate(occurrences):
            _fields(occurrence, ("premise", "vertices"), "premise occurrence")
            if _integer(occurrence["premise"], "Premise index") != index:
                raise ValueError("Premise occurrences must be in complete index order")
            dependencies.extend(_walk(graph, premises[index], occurrence["vertices"]))
        return dependencies
    if kind == "hall":
        _fields(certificate, ("kind", "label", "sources", "neighbors"), "Hall certificate")
        if girth < 2 or len(graph.types) != sum(graph.inventory):
            raise ValueError("Hall certificates require girth >= 2 and all vertices")
        label = _integer(certificate["label"], "Hall label", maximum=7)
        if label not in _POS:
            raise ValueError("A Hall label must be positive")
        sources = tuple(
            _integer(vertex, "Hall source", maximum=len(graph.types) - 1)
            for vertex in _sequence(certificate["sources"], "Hall sources")
        )
        neighbors = tuple(
            _integer(vertex, "Hall neighbor", maximum=len(graph.types) - 1)
            for vertex in _sequence(certificate["neighbors"], "Hall neighbors")
        )
        if not sources or sources != tuple(sorted(set(sources))):
            raise ValueError("Hall sources must be nonempty, sorted, and distinct")
        if neighbors != tuple(sorted(set(neighbors))):
            raise ValueError("Hall neighbors must be sorted and distinct")
        for source in sources:
            if (
                label not in _TYPES[graph.types[source]]
                or graph.adj[source][label] != -1
            ):
                raise ValueError("A Hall source port is absent or occupied")
        targets = [
            vertex
            for vertex, typ in enumerate(graph.types)
            if _INV[label] in _TYPES[typ] and graph.adj[vertex][_INV[label]] == -1
        ]
        actual_neighbors = set()
        for source in sources:
            # Checker-local BFS deliberately shares no producer distance cache,
            # bitset domains, or matching/alternating-tree implementation.
            distances = {source: 0}
            queue = [source]
            for current in queue:
                if distances[current] >= girth - 2:
                    continue
                for target in graph.adj[current]:
                    if target >= 0 and target not in distances:
                        distances[target] = distances[current] + 1
                        queue.append(target)
            actual_neighbors.update(target for target in targets if target not in distances)
        if neighbors != tuple(sorted(actual_neighbors)):
            raise ValueError("Hall neighbors are not the exact allowable neighborhood")
        if len(neighbors) >= len(sources):
            raise ValueError("The claimed Hall set is not deficient")
        # Occupied target ports and the complete vertex inventory also matter.
        # Path edges alone are not a sound backjump dependency core.
        return graph.edges
    if kind == "girth":
        _fields(certificate, ("kind", "labels", "vertices"), "girth certificate")
        labels = _word(certificate["labels"], "Cycle labels", nonempty=True)
        if len(labels) >= girth:
            raise ValueError("The cycle does not violate the declared girth")
        dependencies = _walk(graph, labels, certificate["vertices"])
        vertices = certificate["vertices"]
        if len(set(vertices[:-1])) != len(labels) or len(set(dependencies)) != len(labels):
            raise ValueError("A girth certificate must be a simple undirected cycle")
        return dependencies
    raise ValueError("Unsupported rejection kind")


def verify_rejection(graph_dump, certificate, girth=1, rules=()):
    """Return the physical-edge dependency core of a verified exclusion."""
    _integer(girth, "Girth", minimum=1)
    graph = verify_graph(graph_dump)
    return sorted(set(_rejection(graph, certificate, girth, _rules(rules))))


def _address(value):
    return tuple(
        _integer(index, "Choice index")
        for index in _sequence(value, "Canonical address")
    )


def _trie_node():
    return {"children": {}, "kind": None, "certificate": None}


def _verify_coverage(graph, girth, terminals, frontier, rules):
    terminals = _sequence(terminals, "Terminals")
    frontier = _sequence(frontier, "Frontier")
    checked_rules = _rules(rules)
    root = _trie_node()

    def insert(address, kind, certificate=None):
        node = root
        for index in _address(address):
            if node["kind"] is not None:
                raise ValueError("Coverage addresses overlap by prefix")
            children = node["children"]
            if index not in children:
                children[index] = _trie_node()
            node = children[index]
        if node["kind"] is not None or node["children"]:
            raise ValueError("Coverage addresses are duplicated or overlap")
        node["kind"], node["certificate"] = kind, certificate

    for terminal in terminals:
        _fields(terminal, ("address", "certificate"), "terminal")
        insert(terminal["address"], "terminal", terminal["certificate"])
    for address in frontier:
        insert(address, "frontier")

    work = [("visit", root)]
    nodes = unresolved = rejections = deadends = 0
    while work:
        action, item = work.pop()
        if action == "pop":
            graph.pop()
            continue
        if action == "branch":
            choice, child = item
            graph.push(choice)
            work.append(("pop", None))
            work.append(("visit", child))
            continue
        node = item
        nodes += 1
        if node["kind"] == "frontier":
            continue
        if node["kind"] == "terminal":
            certificate = node["certificate"]
            if type(certificate) is not dict:
                raise ValueError("Invalid terminal certificate")
            kind = certificate.get("kind")
            if kind == "deadend":
                _fields(certificate, ("kind",), "deadend certificate")
                if graph.complete or graph.choices():
                    raise ValueError("The claimed deadend has an admissible continuation")
                deadends += 1
            elif kind == "unresolved":
                _fields(certificate, ("kind", "graph_sha256"), "unresolved certificate")
                if not graph.complete or certificate["graph_sha256"] != _fingerprint(graph.dump()):
                    raise ValueError("Unresolved terminals need an exact complete graph hash")
                unresolved += 1
            else:
                _rejection(graph, certificate, girth, checked_rules)
                rejections += 1
            continue
        choices = graph.choices()
        children = node["children"]
        if not choices or set(children) != set(range(len(choices))):
            raise ValueError("Coverage has a missing, extra, or unterminated subtree")
        for index in range(len(choices) - 1, -1, -1):
            work.append(("branch", (choices[index], children[index])))
    status = (
        "CHECKED_PARTIAL"
        if frontier
        else "CHECKED_EXHAUSTED_WITH_UNRESOLVED"
        if unresolved
        else "CHECKED_EXCLUDED_IN_SCOPE"
    )
    return {
        "status": status,
        "k": graph.k,
        "girth": girth,
        "terminals": len(terminals),
        "frontier": len(frontier),
        "unresolved": unresolved,
        "rejections": rejections,
        "deadends": deadends,
        "checked_nodes": nodes,
    }


def verify_coverage(k, girth, terminals, frontier, rules=()):
    """Replay a prefix-free exhaustive partition, without trusting search flags.

    A frontier entry covers an entirely unexplored subtree. Every internal trie
    node must contain exactly all children of the independent canonical growth.
    """
    _scope(k, girth)
    return _verify_coverage(_Graph(k, [0]), girth, terminals, frontier, rules)


def verify_repair_coverage(initial_graph_dump, girth, terminals, frontier, rules=(), *,
                           connectivity="connected"):
    """Check all remaining matchings of one connected fixed partial graph.

    The returned scope is limited to completions preserving the supplied named
    vertices and physical edges. Its fingerprint uses normalized physical edges
    in the supplied insertion order, not a canonical single-root tree address.
    """
    _integer(girth, "Girth", minimum=1)
    graph = verify_graph(initial_graph_dump)
    if len(graph.types) != sum(graph.inventory):
        raise ValueError("Repair coverage requires the complete vertex inventory")
    if connectivity not in ("connected", "any"):
        raise ValueError("Connectivity must be connected or any")
    if sum(graph.inventory[i] for i in (1, 3, 5)) % 2 != 1:
        raise ValueError("The search goal requires odd total selected inventory")
    seen = {0}
    queue = [0]
    for source in queue:
        for target in graph.adj[source]:
            if target >= 0 and target not in seen:
                seen.add(target)
                queue.append(target)
    if connectivity == "connected" and len(seen) != len(graph.types):
        raise ValueError("Repair coverage requires a connected initial graph")
    initial_fingerprint = _fingerprint(graph.dump())
    result = _verify_coverage(graph, girth, terminals, frontier, rules)
    result["scope"] = ("fixed_partial_completions" if connectivity == "connected"
                       else "all_component_fixed_partial_completions")
    if connectivity == "any" or graph.k is None:
        result["connectivity"] = connectivity
        result["inventory"] = list(graph.inventory)
    result["initial_graph_sha256"] = initial_fingerprint
    return result
