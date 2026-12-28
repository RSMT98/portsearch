"""Resumable, scoped lazy SAT over named port matchings.

The snapshot is a checked cover plus its explicit complement, not opaque solver
state. Restart may change branching or oracle budgets without losing cases.
"""

from contextlib import ExitStack
from copy import deepcopy
from dataclasses import dataclass
from itertools import combinations
import json
from time import perf_counter

from .constraints import CompiledFilter
from .deduction import propose_exclusion
from .matching_verify import verify_problem, verify_run
from .model import Graph, INV, POS, TYPES
from .obstructions import seed_obstruction_rules
from .rules import discover, seed_rules
from .verify import verify_graph, verify_rejection, verify_rule
from .words import canonical_json, fingerprint


@dataclass(frozen=True, slots=True)
class MatchingProblem:
    """Immutable serialized mathematical scope; policy is deliberately separate."""

    encoded: str

    def __post_init__(self):
        verify_problem(json.loads(self.encoded))

    def dump(self):
        return json.loads(self.encoded)

    @classmethod
    def from_initial(cls, initial, *, girth=1, connectivity="any"):
        payload = {"schema": "portsearch-matching-problem-v1", "initial": deepcopy(initial),
                   "girth": girth, "connectivity": connectivity, "goal": "TF_and_D_nonzero",
                   "field": "F2", "marking": "phase41"}
        payload["initial"] = verify_problem(payload).dump()
        return cls(canonical_json(payload))

    @classmethod
    def uniform(cls, k, *, girth=1, connectivity="any"):
        graph = Graph(k)
        graph = Graph(k, types=[t for t in range(7) for _ in range(k)])
        return cls.from_initial(graph.dump(), girth=girth, connectivity=connectivity)

    @classmethod
    def from_inventory(cls, inventory, *, girth=1, connectivity="any"):
        graph = Graph(None, inventory=inventory)
        graph = Graph(None, inventory=inventory,
                      types=[t for t, n in enumerate(inventory) for _ in range(n)])
        return cls.from_initial(graph.dump(), girth=girth, connectivity=connectivity)


def _graph(dump):
    graph = Graph(dump.get("k"), types=dump["types"], inventory=dump.get("inventory"))
    for edge in dump["edges"]:
        graph.add_edge(*edge)
    return graph


def _connected(graph):
    pending, seen = [0], {0}
    for vertex in pending:
        for target in graph.adj[vertex]:
            if target >= 0 and target not in seen:
                seen.add(target)
                pending.append(target)
    return len(seen) == len(graph.types)


def _encode(initial):
    graph = _graph(initial)
    edges, clauses = [], []
    for label in POS:
        sources = [v for v, t in enumerate(graph.types) if label in TYPES[t] and graph.adj[v][label] < 0]
        targets = [v for v, t in enumerate(graph.types) if INV[label] in TYPES[t] and graph.adj[v][INV[label]] < 0]
        matrix = []
        for source in sources:
            row = []
            for target in targets:
                edges.append((label, source, target))
                row.append(len(edges))
            matrix.append(row)
        for group in matrix + [list(column) for column in zip(*matrix)]:
            clauses.append(group)
            clauses.extend([-a, -b] for a, b in combinations(group, 2))
    return edges, clauses


def run(problem, *, max_models=1000, solver="cadical300", oracle="off",
        oracle_steps=4000, completion_work=0, seeds=False, max_conflicts=10000,
        resume=None, drat_trim=None, audit_timeout=60, initial_girth_probes=0, word_clauses=None, component_bound=False, admitted_rules=(), support_bounds=False, support_work=0, support_orbits=0,
        initial_support_work=0, initial_support_anchor=0, rectangle_work=0):
    """Return an independently audited finite cover and explicit remaining scope.

    `max_models` bounds successful model visits in this invocation. Each solver
    call also has a conflict budget. A limited/failed search leaves the complement
    frontier open. Final Boolean proof construction has the same conflict budget.
    Runtime budgets change neither the goal nor the validity of retained cuts.
    Positive rectangle_work probes the fixed scope and then each surviving
    SAT model. Requested legacy support probes remain available on misses.
    """
    began = perf_counter()
    for name, value in (("max_models", max_models), ("oracle_steps", oracle_steps),
                        ("completion_work", completion_work), ("max_conflicts", max_conflicts),
                        ("initial_girth_probes", initial_girth_probes), ("support_work", support_work), ("support_orbits", support_orbits),
                        ("initial_support_work", initial_support_work), ("rectangle_work", rectangle_work)):
        if type(value) is not int or value < (1 if name == "max_conflicts" else 0):
            raise ValueError(f"{name} has an invalid integer budget")
    if any(type(flag) is not bool for flag in (seeds, component_bound, support_bounds)):
        raise ValueError("seeds, component_bound, and support_bounds must be booleans")
    if rectangle_work:
        from .rectangle import MAX_WORK, RectangleWorker
        if rectangle_work > MAX_WORK:
            raise ValueError(f"Rectangle work must be at most {MAX_WORK}")
    if resume is not None and type(resume) is not dict:
        raise ValueError("Invalid matching checkpoint")
    if solver not in ("cadical300", "cadical195", "glucose42", "minisat22", "maplesat", "maplechrono"):
        raise ValueError("Use a supported incremental solver; Kissat is not incremental in this binding")
    if oracle not in ("off", "pairwise", "closure", "goals", "factors"):
        raise ValueError("Invalid algebra oracle")
    retained_theory = resume is not None and resume.get("theory") is not None
    retained_rectangles = resume is not None and resume.get("schema") == "portsearch-matching-run-v5"
    retained_bank = resume is not None and (resume.get("schema") == "portsearch-matching-run-v4" or
                                           (retained_rectangles and bool(resume.get("support_proofs"))))
    if word_clauses is None:
        word_clauses = retained_theory
    if type(word_clauses) is not bool:
        raise ValueError("word_clauses must be a boolean")
    if retained_theory and not word_clauses:
        raise ValueError("A word-theory checkpoint cannot discard its admitted global coverage")
    payload = problem.dump()
    checked_initial = verify_problem(payload)
    if type(initial_support_anchor) is not int or not 0 <= initial_support_anchor < len(payload["initial"]["types"]):
        raise ValueError("Invalid initial support anchor")
    if initial_support_anchor and not (initial_support_work or rectangle_work):
        raise ValueError("A support anchor requires initial support work")
    if resume is not None:
        audit = verify_run(resume, drat_trim=drat_trim, timeout=audit_timeout)
        if fingerprint(resume["problem"]) != fingerprint(payload):
            raise ValueError("The resumed mathematical scope differs")
        result = deepcopy(resume)
        if not result["frontier"]:
            result["audit"] = audit
            return result
        if result["schema"] in ("portsearch-matching-initial-v1", "portsearch-matching-initial-v2"):
            # A failed initial proof covered nothing and retained no blockers.
            resume = None
    if resume is None:
        result = {"schema": "portsearch-matching-run-v1", "problem": payload,
                  "rules": [], "cuts": [], "candidates": [], "frontier": True,
                  "proof": None, "stats": {}, "policy": {}, "audit": None}
    rules = {verify_rule(rule): rule for rule in result["rules"]}
    for rule in admitted_rules:
        rules[verify_rule(rule)] = deepcopy(rule)
    if seeds:
        for rule in seed_rules() + seed_obstruction_rules():
            rules[verify_rule(rule)] = rule
    if word_clauses:
        from .word_theory import WordTheory, protected_rules
        for rule in protected_rules():
            rules[verify_rule(rule)] = rule
    policy = {"solver": solver, "oracle": oracle, "oracle_steps": oracle_steps,
              "completion_work": completion_work, "seeds": seeds,
              "max_models": max_models, "max_conflicts": max_conflicts,
              "initial_girth_probes": initial_girth_probes, "word_clauses": word_clauses,
              "component_bound": component_bound, "support_bounds": support_bounds,
              "support_work": support_work, "support_orbits": support_orbits}
    if rectangle_work or retained_rectangles:
        policy["rectangle_work"] = rectangle_work
    if initial_support_work or rectangle_work:
        policy.update(initial_support_work=initial_support_work, initial_support_anchor=initial_support_anchor)
        root = None
        initial_support_calls = 0
        if rectangle_work:
            with RectangleWorker() as worker:
                root, _ = worker._propose_on_verified(checked_initial, rectangle_work, initial_support_anchor)
                rectangle_stats = worker.stats
        if root is None and initial_support_work:
            from .support import SupportWorker
            with SupportWorker() as worker:
                root, _ = worker._propose_on_verified(checked_initial, initial_support_work, initial_support_anchor)
                initial_support_calls = 1
        # A successful proof supersedes the entire cover. A plain zero-model
        # request can also save a completely open scope, without a Boolean
        # encoding. Never discard an earlier partial ledger on a failed probe.
        if root is not None or (not max_models and resume is None and not rules
                                and not initial_girth_probes and not support_bounds):
            schema = "portsearch-matching-initial-v2" if rectangle_work else "portsearch-matching-initial-v1"
            proposal = {"schema": schema, "problem": payload,
                        "proof": root, "frontier": root is None, "audit": None,
                        "policy": policy if rectangle_work else {"initial_support_work": initial_support_work,
                                                                 "initial_support_anchor": initial_support_anchor},
                        "stats": {"models": 0, "support_calls": initial_support_calls,
                                  "invocation_search_and_proof_seconds": perf_counter() - began}}
            if rectangle_work:
                proposal["stats"].update(rectangle_stats, initial_rectangle_calls=1, rectangle_calls=0,
                                         initial_support_calls=initial_support_calls)
            started = perf_counter()
            proposal["audit"] = verify_run(proposal)
            proposal["stats"]["final_audit_seconds"] = perf_counter() - started
            return proposal
    del checked_initial
    try:
        from pysat.solvers import Solver
    except ImportError as exc:
        raise ValueError("Install the optional SAT dependencies: pip install -e '.[sat]'") from exc
    predicate = CompiledFilter(payload["girth"], rules.values())
    edges, clauses = _encode(payload["initial"])
    ids = {edge: index + 1 for index, edge in enumerate(edges)}
    fixed = set(map(tuple, payload["initial"]["edges"]))
    theory = WordTheory(_graph(payload["initial"]), ids) if word_clauses else None
    if theory is not None:
        for rule in rules.values():
            theory.add_rule(rule)
        clauses.extend(theory.clauses)

    def model_of(dump):
        if isinstance(dump, list):
            return frozenset(dump)
        return frozenset(ids[tuple(edge)] for edge in dump["edges"] if tuple(edge) not in fixed)

    def clause_for(guard):
        return [-ids[tuple(edge)] for edge in guard]

    result["candidates"] = [sorted(model_of(candidate)) for candidate in result["candidates"]]
    result["schema"] = "portsearch-matching-run-v3" if word_clauses else "portsearch-matching-run-v2"
    shared_support = support_orbits > 0 or retained_bank
    if shared_support or rectangle_work or retained_rectangles:
        result["schema"] = ("portsearch-matching-run-v5" if rectangle_work or retained_rectangles
                            else "portsearch-matching-run-v4")
        result.setdefault("support_proofs", {})
        result["theory"] = None
    if word_clauses:
        result["theory"] = "closed-walk-implications-v1"
    for cut in result["cuts"]:
        clauses.append(clause_for(cut["guard"]))
    for candidate in result["candidates"]:
        clauses.append(sorted(-v for v in model_of(candidate)))
    initial_probes = 0
    if initial_girth_probes or support_bounds:
        proposed = []
        if initial_girth_probes:
            from .matching_filters import girth_guards
            proposed, initial_probes = girth_guards(_graph(payload["initial"]), payload["girth"], max_probes=initial_girth_probes)
        if support_bounds:
            from .components import generator_power_guards
            proposed.extend(generator_power_guards(_graph(payload["initial"])))
        seen_guards = {tuple(map(tuple, cut["guard"])) for cut in result["cuts"]}
        for cut in proposed:
            key = tuple(map(tuple, cut["guard"]))
            if key in seen_guards:
                continue
            witness = _graph(payload["initial"])
            for edge in cut["guard"]:
                witness.add_edge(*edge)
            verify_rejection(witness.dump(), cut["certificate"], payload["girth"])
            result["cuts"].append(cut)
            clauses.append(clause_for(cut["guard"]))
            covered = {ids[edge] for edge in key}
            result["candidates"] = [g for g in result["candidates"] if not covered <= model_of(g)]
            seen_guards.add(key)
    models = oracle_calls = completion_calls = support_calls = rectangle_calls = 0
    unsat = False
    seen_cuts = {tuple(map(tuple, cut["guard"])) for cut in result["cuts"]}
    with ExitStack() as resources:
        backend = resources.enter_context(Solver(name=solver, bootstrap_with=clauses))
        support_backend = None
        if support_work:
            from .support import SupportWorker
            support_backend = resources.enter_context(SupportWorker())
        rectangle_backend = resources.enter_context(RectangleWorker()) if rectangle_work and max_models else None
        for _ in range(max_models):
            backend.conf_budget(max_conflicts)
            answer = backend.solve_limited()
            if answer is None:
                break
            if answer is False:
                unsat = True
                break
            assignment = {lit for lit in backend.get_model() if 0 < lit <= len(edges)}
            graph = _graph(payload["initial"])
            for variable in sorted(assignment):
                graph.add_edge(*edges[variable - 1])
            if not graph.complete:
                raise RuntimeError("The SAT encoding emitted an incomplete port matching")
            models += 1
            dependencies = None
            certificate = predicate.check(graph)
            if certificate is None and component_bound:
                from .components import small_odd_component
                certificate = small_odd_component(graph)
            if certificate is None and payload["connectivity"] == "connected" and not _connected(graph):
                certificate = {"kind": "outside_connectivity"}
            if certificate is None and (rectangle_backend is not None or support_backend is not None):
                host = verify_graph(graph.dump(), complete=True)
                if rectangle_backend is not None:
                    rectangle_calls += 1
                    certificate, dependencies = rectangle_backend._propose_on_verified(host, rectangle_work)
                if certificate is None and support_backend is not None:
                    support_calls += 1
                    certificate, dependencies = support_backend._propose_on_verified(host, support_work)
            if certificate is None and oracle != "off":
                oracle_calls += 1
                learned = discover(graph, strategy=oracle, max_steps=oracle_steps)
                if learned:
                    for rule in learned:
                        rules[verify_rule(rule)] = rule
                        if theory is not None:
                            backend.append_formula(theory.add_rule(rule))
                    predicate.replace_rules(rules.values())
                    certificate = predicate.check(graph)
            if certificate is None and completion_work:
                completion_calls += 1
                certificate = propose_exclusion(graph.adj, max_work=completion_work)
            if certificate is None:
                result["candidates"].append(sorted(assignment))
                backend.add_clause(sorted(-variable for variable in assignment))
            else:
                if certificate["kind"] == "outside_connectivity":
                    dependencies = graph.edges
                elif dependencies is None:
                    needed = (rules[certificate["rule_id"]],) if certificate["kind"] == "relator_clause" else ()
                    dependencies = verify_rejection(graph.dump(), certificate, payload["girth"], needed)
                if shared_support and certificate["kind"] in ("potential_support_v1", "rectangle_support_v1"):
                    from .support_transport import transports
                    identifier = fingerprint(certificate)
                    if identifier in result["support_proofs"] and result["support_proofs"][identifier] != certificate:
                        raise ValueError("Conflicting contents for a shared support proof")
                    result["support_proofs"][identifier] = certificate
                    proposals = ((renamed, {"kind": "support_transport_v1",
                                           "proof_id": identifier, "permutation": image})
                                 for image, renamed in transports(graph.types, dependencies,
                                     limit=support_orbits, seed=identifier))
                else:
                    proposals = ((dependencies, certificate),)
                for dependencies, proof in proposals:
                    guard = tuple(sorted(set(map(tuple, dependencies)) - fixed))
                    # Each edge must be a residual variable. A bijection already
                    # preserves compatibility among the transported proof edges.
                    if guard in seen_cuts or any(edge not in ids for edge in guard):
                        continue
                    result["cuts"].append({"guard": [list(edge) for edge in guard], "certificate": proof})
                    seen_cuts.add(guard)
                    backend.add_clause(clause_for(guard))
                    covered = {ids[edge] for edge in guard}
                    result["candidates"] = [g for g in result["candidates"] if not covered <= model_of(g)]
        statistics = backend.accum_stats()
    if theory is not None and result["candidates"]:
        retained = []
        for candidate in result["candidates"]:
            graph = _graph(payload["initial"])
            for identifier in candidate:
                graph.add_edge(*edges[identifier - 1])
            found = predicate.check(graph)
            if found is None or found["kind"] != "relator_clause":
                retained.append(candidate)
        result["candidates"] = retained
    result["rules"] = list(rules.values())
    result["proof"] = None
    if unsat:
        # Rebuild from precisely the retained ledger. The old solver may contain
        # superseded UNKNOWN blockers; they must not be trusted by final audit.
        _, final_cnf = _encode(payload["initial"])
        if theory is not None:
            final_theory = WordTheory(_graph(payload["initial"]), ids)
            for rule in rules.values():
                final_theory.add_rule(rule)
            final_cnf.extend(final_theory.clauses)
        final_cnf += [clause_for(cut["guard"]) for cut in result["cuts"]]
        final_cnf += [sorted(-v for v in model_of(g)) for g in result["candidates"]]
        with Solver(name="cadical300", bootstrap_with=final_cnf, with_proof=True) as prover:
            prover.conf_budget(max_conflicts)
            proof_answer = prover.solve_limited()
            if proof_answer is False:
                result["proof"] = {"format": "drat", "lines": prover.get_proof()}
                result["frontier"] = False
            elif proof_answer is True:
                raise RuntimeError("The retained ledger does not cover the claimed exhausted scope")
    result["policy"] = policy
    result["stats"] = {"models": models, "oracle_calls": oracle_calls,
                       "completion_calls": completion_calls, "support_calls": support_calls, "initial_girth_probes": initial_probes, "solver": statistics,
                       "invocation_search_and_proof_seconds": perf_counter() - began,
                       "word_theory_variables": 0 if theory is None else theory.top - len(ids),
                       "word_theory_clauses": 0 if theory is None else len(theory.clauses)}
    if initial_support_work:
        result["stats"]["initial_support_calls"] = initial_support_calls
    if rectangle_work:
        if rectangle_backend is not None:
            for name, value in rectangle_backend.stats.items():
                rectangle_stats[name] += value
        result["stats"].update(rectangle_stats, initial_rectangle_calls=1, rectangle_calls=rectangle_calls)
    started = perf_counter()
    result["audit"] = verify_run(result, drat_trim=drat_trim, timeout=audit_timeout)
    result["stats"]["final_audit_seconds"] = perf_counter() - started
    return result


def candidate_graphs(receipt):
    """Expand compact UNKNOWN records for triage/export, outside the hot ledger."""
    verify_problem(receipt["problem"])
    if receipt["schema"] in ("portsearch-matching-initial-v1", "portsearch-matching-initial-v2"):
        verify_run(receipt)
        return
    if receipt["schema"] == "portsearch-matching-run-v1":
        for dump in receipt["candidates"]:
            yield deepcopy(dump)
        return
    if receipt["schema"] not in ("portsearch-matching-run-v2", "portsearch-matching-run-v3",
                                 "portsearch-matching-run-v4", "portsearch-matching-run-v5"):
        raise ValueError("Unsupported matching receipt")
    edges, _ = _encode(receipt["problem"]["initial"])
    for candidate in receipt["candidates"]:
        graph = _graph(receipt["problem"]["initial"])
        if not isinstance(candidate, list) or any(type(v) is not int or not 1 <= v <= len(edges) for v in candidate):
            raise ValueError("Invalid compact candidate variables")
        if candidate != sorted(set(candidate)):
            raise ValueError("Compact candidates must be sorted and distinct")
        for variable in candidate:
            graph.add_edge(*edges[variable - 1])
        if not graph.complete:
            raise ValueError("Incomplete compact candidate")
        yield graph.dump()
