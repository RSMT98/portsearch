"""Small deterministic mechanism benchmarks, not evidence of graph success."""

from itertools import permutations, product
from random import Random
from time import perf_counter

from .constraints import ConstraintState, check_full
from .engine import SearchEngine
from .model import Graph, INV, POS, ROOTS, TYPES
from .rules import seed_rules
from .verify import verify_graph, verify_rejection, verify_rule
from .words import canonical_word, fingerprint

_COUNTERS = ("steps", "word_walk_steps", "dirty_starts", "full_scans", "clause_hits")
_MICRO_SIZES = (3, 9, 33, 101)
_SEED = 430043
_ARCHIVED_PAIR = (
    tuple(map(int, "00124323")),
    tuple(map(int, "0012432322222")),
)


def rooted_canonical_key(graph: Graph, root: int = 0) -> tuple:
    """Relabel a connected graph by signed-label BFS from its type-zero root.

    Vertex types and all eight signed ports are retained. The key compares
    rooted, label-preserving isomorphism, not an unrooted graph quotient.
    """
    if type(root) is not int or not 0 <= root < len(graph.types):
        raise ValueError("the canonical root must be a graph vertex")
    if graph.types[root] != 0:
        raise ValueError("the canonical root must have type zero")
    order = [root]
    renamed = {root: 0}
    for vertex in order:
        for neighbor in graph.adj[vertex]:
            if neighbor >= 0 and neighbor not in renamed:
                renamed[neighbor] = len(order)
                order.append(neighbor)
    if len(order) != len(graph.types):
        raise ValueError("a rooted canonical key requires a connected graph")
    return (
        tuple(graph.types[vertex] for vertex in order),
        tuple(
            tuple(-1 if neighbor < 0 else renamed[neighbor] for neighbor in graph.adj[vertex])
            for vertex in order
        ),
    )


def _connected(graph: Graph, work: dict) -> bool:
    seen = {0}
    pending = [0]
    for vertex in pending:
        work["connectivity_vertices"] += 1
        for neighbor in graph.adj[vertex]:
            work["connectivity_ports"] += 1
            if neighbor >= 0 and neighbor not in seen:
                seen.add(neighbor)
                pending.append(neighbor)
    return len(seen) == len(graph.types)


def _set_receipt(keys: set, accepted: int) -> dict:
    return {
        "remaining_rooted_graphs": len(keys),
        "accepted_leaves": accepted,
        "duplicate_rooted_keys": accepted - len(keys),
        "rooted_set_sha256": fingerprint(sorted(keys)),
    }


def _naive_k1(girth: int) -> tuple[dict, set]:
    sources = {
        label: tuple(vertex for vertex, ports in enumerate(TYPES) if label in ports)
        for label in POS
    }
    matchings = tuple(
        tuple(
            permutations(
                vertex for vertex, ports in enumerate(TYPES) if INV[label] in ports
            )
        )
        for label in POS
    )
    work = {
        "four_permutation_assignments": 0,
        "edge_assignments": 0,
        "connectivity_vertices": 0,
        "connectivity_ports": 0,
        "connected_graphs": 0,
        "full_filter_calls": 0,
    }
    keys = set()
    accepted = 0
    started = perf_counter()
    for matching in product(*matchings):
        graph = Graph(1, types=range(7))
        work["four_permutation_assignments"] += 1
        for label, targets in zip(POS, matching):
            for source, target in zip(sources[label], targets):
                graph.add_edge(label, source, target)
                work["edge_assignments"] += 1
        if not graph.complete:
            raise ValueError("the four-permutation baseline left an unmatched port")
        if not _connected(graph, work):
            continue
        work["connected_graphs"] += 1
        work["full_filter_calls"] += 1
        if check_full(graph, girth=girth, rules=()) is None:
            accepted += 1
            keys.add(rooted_canonical_key(graph))
    seconds = perf_counter() - started
    if work["four_permutation_assignments"] != 6**4:
        raise ValueError("the k=1 baseline did not exhaust all four permutations")
    return {
        "wall_seconds": seconds,
        "algorithmic_work": work,
        **_set_receipt(keys, accepted),
    }, keys


def _canonical_k1(girth: int, mode: str) -> tuple[dict, set]:
    started = perf_counter()
    engine = SearchEngine(1, girth=girth, rules=(), mode=mode, oracle=False)
    keys = set()
    accepted = 0
    while True:
        events = engine.advance(100_000)
        if events["learned_rules"]:
            raise ValueError("the fixed-filter benchmark unexpectedly learned a rule")
        for candidate in events["candidates"]:
            dump = candidate["graph"]
            graph = Graph(dump["k"], types=dump["types"])
            for label, source, target in dump["edges"]:
                graph.add_edge(label, source, target)
            accepted += 1
            keys.add(rooted_canonical_key(graph))
        if events["exhausted"]:
            break
        if events["counters"]["work"] > 1_000_000:
            raise ValueError("the cheap k=1 benchmark exceeded its work limit")
    seconds = perf_counter() - started
    if engine.frontier():
        raise ValueError("an exhausted canonical benchmark retained a frontier")
    if accepted != events["counters"]["unresolved"]:
        raise ValueError("canonical unresolved leaves and emitted candidates differ")
    return {
        "wall_seconds": seconds,
        "algorithmic_work": dict(events["counters"]),
        **_set_receipt(keys, accepted),
    }, keys


def _exhaustive_comparison(girths: tuple[int, ...]) -> dict:
    cases = []
    for girth in girths:
        naive, naive_keys = _naive_k1(girth)
        leaf, leaf_keys = _canonical_k1(girth, "leaf")
        incremental, incremental_keys = _canonical_k1(girth, "incremental")
        if naive_keys != leaf_keys or naive_keys != incremental_keys:
            raise ValueError(
                f"fixed-filter rooted graph sets differ at girth {girth}: "
                f"leaf missing/extra={len(naive_keys - leaf_keys)}/"
                f"{len(leaf_keys - naive_keys)}, incremental missing/extra="
                f"{len(naive_keys - incremental_keys)}/"
                f"{len(incremental_keys - naive_keys)}"
            )
        if naive["algorithmic_work"]["connected_graphs"] != leaf["algorithmic_work"][
            "complete_graphs"
        ]:
            raise ValueError("canonical leaf enumeration missed a connected k=1 graph")
        cases.append(
            {
                "k": 1,
                "girth": girth,
                "exact_rooted_sets_equal": True,
                "naive_four_permutations": naive,
                "canonical_leaf": leaf,
                "canonical_incremental": incremental,
            }
        )
    return {
        "scope": "Exhaustive connected k=1 port graphs with fixed filters.",
        "fixed_filters": {
            "universal_roots": [list(root) for root in ROOTS],
            "rule_ids": [],
            "dynamic_oracle": False,
        },
        "canonicalization": "Type-zero root, signed-label BFS, discovery relabeling.",
        "comparison": "Exact sets are compared in memory; hashes summarize those sets.",
        "cases": cases,
    }


def _full_inventory(k: int) -> tuple[int, ...]:
    return tuple(vertex_type for vertex_type in range(7) for _ in range(k))


def _free_pools(graph: Graph) -> tuple[dict, dict]:
    sources = {label: [] for label in POS}
    targets = {label: [] for label in POS}
    for vertex, vertex_type in enumerate(graph.types):
        for label in POS:
            if label in TYPES[vertex_type] and graph.adj[vertex][label] < 0:
                sources[label].append(vertex)
            if INV[label] in TYPES[vertex_type] and graph.adj[vertex][INV[label]] < 0:
                targets[label].append(vertex)
    return sources, targets


def _proposal_fixture(k: int, proposals: int, seed: int) -> tuple[Graph, tuple]:
    """Make a forest and an unconditional, detector-independent probe stream."""
    graph = Graph(k, types=_full_inventory(k))
    rng = Random(seed + k)
    parent = list(range(7 * k))

    def component(vertex: int) -> int:
        while parent[vertex] != vertex:
            vertex = parent[vertex]
        return vertex

    def add_forest_edge(label: int, source: int, target: int) -> None:
        graph.add_edge(label, source, target)
        parent[component(source)] = component(target)

    z0, z1, z2 = (4 * k + index for index in range(3))
    w0, w1, w2 = (5 * k + index for index in range(3))
    for label, source, target in (
        (2, z0, z1),
        (2, z1, z2),
        (6, w0, w1),
        (6, w1, w2),
    ):
        add_forest_edge(label, source, target)
    sources, targets = _free_pools(graph)
    # Keep the z^3 and w^3 closing probes available while growing the forest.
    sources[2].remove(z2)
    targets[2].remove(z0)
    sources[6].remove(w2)
    targets[6].remove(w0)
    goal = min(2 * k + 4, 96, 7 * k - 1)
    for _ in range(goal * 32):
        if len(graph.edges) >= goal:
            break
        label = POS[rng.randrange(len(POS))]
        if not sources[label] or not targets[label]:
            continue
        source_index = rng.randrange(len(sources[label]))
        target_index = rng.randrange(len(targets[label]))
        source = sources[label][source_index]
        target = targets[label][target_index]
        if component(source) == component(target):
            continue
        add_forest_edge(label, source, target)
        sources[label][source_index] = sources[label][-1]
        sources[label].pop()
        targets[label][target_index] = targets[label][-1]
        targets[label].pop()
    sources, targets = _free_pools(graph)
    safe = next(
        (
            (label, source, target)
            for label in POS
            for source in sources[label]
            for target in targets[label]
            if component(source) != component(target)
        ),
        None,
    )
    if safe is None:
        raise ValueError("the microbenchmark forest has no safe joining probe")
    active_labels = tuple(label for label in POS if sources[label] and targets[label])
    stream = []
    for index in range(proposals):
        slot = index % 8
        if slot == 0:
            edge = (2, z2, z0)
        elif slot == 1:
            edge = (6, w2, w0)
        elif slot == 2:
            edge = safe
        else:
            label = active_labels[rng.randrange(len(active_labels))]
            edge = (
                label,
                sources[label][rng.randrange(len(sources[label]))],
                targets[label][rng.randrange(len(targets[label]))],
            )
        stream.append(edge)
    return graph, tuple(stream)


def _counter_delta(state: ConstraintState, before: dict) -> dict:
    delta = {}
    for name in _COUNTERS:
        value = state.counters.get(name)
        if type(value) is not int or value < before[name]:
            raise ValueError(f"constraint counter {name} is not cumulative")
        delta[name] = value - before[name]
    return delta


def _partial_update_case(k: int, proposals: int, seed: int) -> dict:
    started = perf_counter()
    graph, stream = _proposal_fixture(k, proposals, seed)
    initial_dump = graph.dump()
    verify_graph(initial_dump)
    full = ConstraintState(graph, girth=1, rules=(), incremental=False)
    dirty = ConstraintState(graph, girth=1, rules=(), incremental=True)
    if full.initial_violation is not None or dirty.initial_violation is not None:
        raise ValueError("a microbenchmark forest unexpectedly violates a fixed filter")
    before_full = dict(full.counters)
    before_dirty = dict(dirty.counters)
    full_seconds = dirty_seconds = 0.0
    decisions = []
    for proposal in stream:
        edge = graph.add_edge(*proposal)
        tick = perf_counter()
        full_rejection = full.push(edge)
        full_seconds += perf_counter() - tick
        tick = perf_counter()
        dirty_rejection = dirty.push(edge)
        dirty_seconds += perf_counter() - tick
        full_rejected = full_rejection is not None
        dirty_rejected = dirty_rejection is not None
        if full_rejected != dirty_rejected:
            raise ValueError(
                f"full and dirty-start decisions differ at k={k}, probe {len(decisions)}"
            )
        decisions.append(full_rejected)
        tick = perf_counter()
        full.pop()
        full_seconds += perf_counter() - tick
        tick = perf_counter()
        dirty.pop()
        dirty_seconds += perf_counter() - tick
        graph.pop()
    if graph.dump() != initial_dump:
        raise ValueError("the proposal stream did not restore its starting graph")
    if not any(decisions) or all(decisions):
        raise ValueError("the microbenchmark missed its rejecting or safe control")
    full_work = _counter_delta(full, before_full)
    dirty_work = _counter_delta(dirty, before_dirty)
    return {
        "k": k,
        "vertices": len(graph.types),
        "base_forest_edges": len(graph.edges),
        "proposals": len(stream),
        "rollbacks": len(stream),
        "rejected": sum(decisions),
        "decisions_equal": True,
        "rollback_restored_graph": True,
        "fixture_sha256": fingerprint(initial_dump),
        "stream_sha256": fingerprint(stream),
        "decision_sha256": fingerprint(decisions),
        "word_walk_steps_saved": (
            full_work["word_walk_steps"] - dirty_work["word_walk_steps"]
        ),
        "full_rescan": {
            "wall_seconds": full_seconds,
            "algorithmic_work": full_work,
        },
        "dirty_start_dsu": {
            "wall_seconds": dirty_seconds,
            "algorithmic_work": dirty_work,
        },
        "wall_seconds": perf_counter() - started,
    }


def _partial_updates(proposals: int, seed: int) -> dict:
    return {
        "scope": "Disconnected full-type-inventory partial fixtures, not search results.",
        "seed": seed,
        "stream": (
            "Deterministic forest plus one proposed edge, rolled back after every probe; "
            "z^3 and w^3 closures and a forest-joining control recur every eight probes. "
            "Proposal generation never consults either detector."
        ),
        "counter_scope": (
            "Measured push/pop counter deltas, excluding initial tracker construction; "
            "word_walk_steps counts actual attempted signed-letter traversals, while "
            "steps also includes other tracker work such as DSU parent links."
        ),
        "timing_scope": (
            "Per-arm wall time covers tracker push/pop calls only; case wall time also "
            "includes fixture generation, validation, graph mutation, and comparison."
        ),
        "cases": [_partial_update_case(k, proposals, seed) for k in _MICRO_SIZES],
    }


def _seed_clause() -> tuple[dict, str]:
    expected = tuple(sorted(canonical_word(word) for word in _ARCHIVED_PAIR))
    for rule in seed_rules():
        rule_id = verify_rule(rule)
        if tuple(tuple(word) for word in rule["premises"]) == expected:
            return rule, rule_id
    raise ValueError("the verified archived two-premise seed clause is unavailable")


def _plant_relators(
    k: int, premises: tuple, offset: int, active: tuple[int, ...]
) -> tuple[Graph, tuple]:
    graph = Graph(k, types=_full_inventory(k))
    used = [0] * len(TYPES)
    paths = []
    for word in premises:
        vertices = []
        for position, label in enumerate(word):
            incoming = INV[word[position - 1]]
            vertex_type = next(
                (
                    vertex_type
                    for vertex_type, ports in enumerate(TYPES)
                    if label in ports and incoming in ports
                ),
                None,
            )
            if vertex_type is None or label == incoming:
                raise ValueError("a seed premise cannot be planted as a literal cycle")
            if used[vertex_type] >= k:
                raise ValueError("the planted seed loops exceed a vertex-type quota")
            vertex = vertex_type * k + (offset + used[vertex_type]) % k
            used[vertex_type] += 1
            vertices.append(vertex)
        paths.append(tuple(vertices + vertices[:1]))
    for premise in active:
        path = paths[premise]
        for label, source, target in zip(premises[premise], path, path[1:]):
            graph.add_edge(label, source, target)
    return graph, tuple(paths)


def _present_premises(graph: Graph, premises: tuple) -> list[int]:
    present = []
    for index, word in enumerate(premises):
        for start in range(len(graph.types)):
            vertex = start
            for label in word:
                vertex = graph.adj[vertex][label]
                if vertex < 0:
                    break
            else:
                if vertex == start:
                    present.append(index)
                    break
    return present


def _proof_transfer() -> dict:
    started = perf_counter()
    rule, rule_id = _seed_clause()
    premises = tuple(tuple(word) for word in rule["premises"])
    cases = []
    for k, offset in ((9, 0), (33, 7), (101, 29)):
        controls = []
        for active in ((0,), (1,), (0, 1)):
            graph, paths = _plant_relators(k, premises, offset, active)
            dump = graph.dump()
            verify_graph(dump)
            present = _present_premises(graph, premises)
            if present != list(active):
                raise ValueError("a planted control contains the wrong premise set")
            tracker = ConstraintState(graph, girth=1, rules=(), incremental=True)
            if tracker.initial_violation is not None:
                raise ValueError("a planted control already violates a universal filter")
            certificate = tracker.refresh_rules((rule,))
            baseline = check_full(graph, girth=1, rules=(rule,))
            expected_rejection = len(active) == len(premises)
            if (certificate is not None) != expected_rejection:
                raise ValueError("a transferred clause banned an individual premise")
            if (baseline is not None) != expected_rejection:
                raise ValueError("full rescan disagrees on the transferred conjunction")
            core_size = 0
            if certificate is not None:
                if (
                    certificate["kind"] != "relator_clause"
                    or certificate["rule_id"] != rule_id
                ):
                    raise ValueError("the planted pair was not cut by its verified clause")
                core = verify_rejection(dump, certificate, girth=1, rules=(rule,))
                verify_rejection(dump, baseline, girth=1, rules=(rule,))
                core_size = len(core)
            vertices = [set(paths[index][:-1]) for index in active]
            if len(vertices) == 2 and vertices[0] & vertices[1]:
                raise ValueError("the two relators were not planted at distinct vertices")
            controls.append(
                {
                    "present_premises": present,
                    "planted_paths": [list(paths[index]) for index in active],
                    "before_rule_transfer_rejected": False,
                    "after_rule_transfer_rejected": certificate is not None,
                    "full_rescan_agrees": True,
                    "verified_dependency_edges": core_size,
                    "graph_sha256": fingerprint(dump),
                }
            )
        cases.append(
            {
                "k": k,
                "copy_offset": offset,
                "rule_id": rule_id,
                "partial_graphs_validated": True,
                "controls": controls,
            }
        )
    return {
        "scope": (
            "Verified archived seed-clause transfer into valid disconnected partial "
            "graphs. This synthetic control measures no real discovery gain."
        ),
        "proof_scope": (
            "Universal forbidden conjunction for every positive odd uniform k under "
            "the joint hypothesis that G is torsion-free and D is nonzero."
        ),
        "rule_id": rule_id,
        "premises": [list(word) for word in premises],
        "conclusion": rule["conclusion"],
        "individual_premises_are_not_banned": True,
        "relators_use_disjoint_vertex_sets": True,
        "cases": cases,
        "wall_seconds": perf_counter() - started,
    }


def run_benchmarks(
    *, seed: int = _SEED, micro_proposals: int = 128, girths: tuple[int, ...] = (1, 5)
) -> dict:
    """Return a JSON-serializable receipt for three cheap mechanism controls.

    Only wall-clock fields vary between identical runs. No dynamic oracle,
    positive torsion-free claim, or synthetic discovery-speedup claim is made.
    """
    if type(seed) is not int:
        raise ValueError("the benchmark seed must be an integer")
    if type(micro_proposals) is not int or micro_proposals < 3:
        raise ValueError("at least three microbenchmark proposals are required")
    try:
        girths = tuple(girths)
    except TypeError as error:
        raise ValueError("benchmark girths must be a nonempty iterable") from error
    if (
        not girths
        or any(type(girth) is not int or girth < 1 for girth in girths)
        or len(set(girths)) != len(girths)
    ):
        raise ValueError("benchmark girths must be distinct positive integers")
    started = perf_counter()
    return {
        "schema": "portsearch-benchmarks-v1",
        "seed": seed,
        "alphabet": {
            "signed_labels": ["x", "y", "z", "y^-1", "x^-1", "z^-1", "w", "w^-1"],
            "inverse": list(INV),
            "types": [list(ports) for ports in TYPES],
        },
        "fixed_filter_exhaustive": _exhaustive_comparison(girths),
        "partial_update_microbenchmarks": _partial_updates(micro_proposals, seed),
        "cross_size_proof_transfer": _proof_transfer(),
        "wall_seconds": perf_counter() - started,
    }
