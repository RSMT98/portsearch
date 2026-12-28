"""Independent matching-scope and Boolean-cover admission.

This module imports no matching producer or SAT solver. It rebuilds the exact
port-bijection CNF, verifies every physical guard and explicit UNKNOWN model,
and checks UNSAT with a separate DRAT verifier (or elementary unit propagation).
"""

from itertools import combinations
import hashlib
import math
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from .verify import (
    _POS, _TYPES, _INV, _Graph, _fields, _integer, _sequence, _fingerprint,
    _rejection, _rules, verify_graph,
)


def connected(graph):
    seen, pending = {0}, [0]
    for vertex in pending:
        for target in graph.adj[vertex]:
            if target >= 0 and target not in seen:
                seen.add(target)
                pending.append(target)
    return len(seen) == len(graph.types)


def verify_problem(problem):
    _fields(problem, ("schema", "initial", "girth", "connectivity", "goal", "field", "marking"), "matching problem")
    if (problem["schema"], problem["goal"], problem["field"], problem["marking"]) != (
        "portsearch-matching-problem-v1", "TF_and_D_nonzero", "F2", "phase41"
    ):
        raise ValueError("Unsupported matching goal, field, or marking")
    _integer(problem["girth"], "Girth", minimum=1)
    if problem["connectivity"] not in ("any", "connected"):
        raise ValueError("Connectivity must be any or connected")
    graph = verify_graph(problem["initial"])
    if len(graph.types) != sum(graph.inventory):
        raise ValueError("Matching requires the entire named vertex inventory")
    if sum(graph.inventory[t] for t in (1, 3, 5)) % 2 != 1:
        raise ValueError("The matching goal requires odd total selected inventory")
    return graph


def _encoding(problem):
    graph = verify_problem(problem)
    variables, clauses, raw_count = {}, [], 1
    for label in _POS:
        sources = [v for v, t in enumerate(graph.types) if label in _TYPES[t] and graph.adj[v][label] < 0]
        targets = [v for v, t in enumerate(graph.types) if _INV[label] in _TYPES[t] and graph.adj[v][_INV[label]] < 0]
        if len(sources) != len(targets):
            raise ValueError("Unbalanced residual matching")
        raw_count *= math.factorial(len(sources))
        for source in sources:
            for target in targets:
                variables[label, source, target] = len(variables) + 1
        groups = [[variables[label, a, b] for b in targets] for a in sources]
        groups += [[variables[label, a, b] for a in sources] for b in targets]
        for group in groups:
            clauses.append(group)
            clauses.extend([-a, -b] for a, b in combinations(group, 2))
    return graph, variables, clauses, raw_count


def _candidate(problem, dump, initial, variables):
    graph = verify_graph(dump, complete=True)
    if graph.inventory != initial.inventory or graph.types != initial.types:
        raise ValueError("A candidate changes the named inventory")
    fixed, present = set(initial.edges), set(graph.edges)
    if not fixed <= present or not present - fixed <= variables.keys():
        raise ValueError("A candidate does not extend the fixed scope")
    if problem["connectivity"] == "connected" and not connected(graph):
        raise ValueError("A candidate violates connected scope")
    _candidate_structure(problem, graph)
    return frozenset(variables[edge] for edge in present - fixed)


def _candidate_structure(problem, graph):
    if problem["connectivity"] == "connected" and not connected(graph):
        raise ValueError("A candidate violates connected scope")
    # Build the edge-ID adjacency once. Removing a physical edge for a BFS
    # means skipping its ID, not allocating a whole new adjacency per edge.
    if problem["girth"] > 1:
        adjacency = [[] for _ in graph.types]
        for index, (_, u, v) in enumerate(graph.edges):
            adjacency[u].append((v, index))
            adjacency[v].append((u, index))
        for removed, (_, a, b) in enumerate(graph.edges):
            distance, pending = {a: 0}, [a]
            for source in pending:
                if distance[source] >= problem["girth"] - 2:
                    continue
                for target, edge_id in adjacency[source]:
                    if edge_id != removed and target not in distance:
                        distance[target] = distance[source] + 1
                        pending.append(target)
            if b in distance:
                raise ValueError("A candidate violates the declared girth")


def _unit_unsat(clauses):
    assigned = set()
    while True:
        units = set()
        for clause in clauses:
            if any(lit in assigned for lit in clause):
                continue
            remaining = [lit for lit in clause if -lit not in assigned]
            if not remaining:
                return True
            if len(remaining) == 1:
                units.add(remaining[0])
        if any(-lit in assigned or -lit in units for lit in units):
            return True
        units -= assigned
        if not units:
            return False
        assigned.update(units)


def verify_boolean_cover(variables, clauses, proof, *, drat_trim=None, timeout=60):
    """Check the reconstructed final CNF, not a producer-supplied CNF/hash."""
    if _unit_unsat(clauses):
        return {"method": "independent_unit_propagation"}
    if proof is None:
        raise ValueError("An exhaustive cover needs a Boolean proof")
    _fields(proof, ("format", "lines"), "Boolean proof")
    if proof["format"] != "drat":
        raise ValueError("Unsupported Boolean proof format")
    lines = _sequence(proof["lines"], "DRAT lines")
    for line in lines:
        if type(line) is not str or '\n' in line or '\r' in line:
            raise ValueError("Each DRAT line must be one textual record")
        tokens = line.split()
        if tokens and tokens[0] == "d":
            tokens = tokens[1:]
        if not tokens or tokens[-1] != "0":
            raise ValueError("Invalid DRAT terminator")
        try:
            values = [int(token) for token in tokens]
        except ValueError as exc:
            raise ValueError("Invalid DRAT literal") from exc
        if any(value == 0 for value in values[:-1]):
            raise ValueError("Invalid internal DRAT terminator")
    binary = drat_trim or os.environ.get("PORTSEARCH_DRAT_TRIM") or shutil.which("drat-trim")
    if binary is None:
        raise ValueError("Install drat-trim or set PORTSEARCH_DRAT_TRIM to audit this cover")
    with tempfile.TemporaryDirectory(prefix="portsearch-cover-") as temporary:
        cnf, drat = Path(temporary) / "scope.cnf", Path(temporary) / "cover.drat"
        with cnf.open("w") as stream:
            stream.write(f"p cnf {variables} {len(clauses)}\n")
            for clause in clauses:
                stream.write(" ".join(map(str, clause)) + " 0\n")
        drat.write_text("\n".join(lines) + "\n")
        try:
            checked = subprocess.run([str(binary), str(cnf), str(drat)],
                                     capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired as exc:
            raise ValueError("Boolean proof audit timed out; no checked exhaustion") from exc
        if checked.returncode != 0 or "s VERIFIED" not in checked.stdout.splitlines():
            raise ValueError("Independent DRAT verification rejected the cover")
    return {"method": "drat-trim", "binary_sha256": hashlib.sha256(Path(binary).read_bytes()).hexdigest()}


def _support_bank(run, initial):
    bank = run["support_proofs"]
    if type(bank) is not dict:
        raise ValueError("The support proof bank must be an object")
    checked = {}
    for identifier, certificate in bank.items():
        if type(identifier) is not str or identifier != _fingerprint(certificate):
            raise ValueError("A shared support proof has the wrong content hash")
        rectangle = (run["schema"] == "portsearch-matching-run-v5" and type(certificate) is dict and
                     certificate.get("kind") == "rectangle_support_v1")
        if not rectangle and (type(certificate) is not dict or certificate.get("kind") != "potential_support_v1"):
            raise ValueError("Unsupported shared proof kind")
        # A bank proof proves a statement on its own partial graph. It does not
        # acquire the fixed edges of this matching scope as implicit premises.
        graph = _Graph(initial.k, initial.types, initial.inventory)
        for item in _sequence(certificate.get("edges"), "Shared proof edges"):
            if not rectangle:
                _fields(item, ("id", "edge"), "Indexed proof edge")
                item = item["edge"]
            edge = tuple(_integer(v, "Proof edge entry") for v in _sequence(item, "Proof edge"))
            if (len(edge) != 3 or edge[0] not in _POS or
                    edge[1] >= len(initial.types) or edge[2] >= len(initial.types)):
                raise ValueError("Invalid shared proof edge")
            graph.link(*edge)
        if rectangle:
            from .rectangle_verify import verify_rectangle
            checked[identifier] = verify_rectangle(graph, certificate)
        else:
            from .support_verify import verify_support
            checked[identifier] = verify_support(graph, certificate)
    return checked


def _transport(certificate, bank, graph):
    _fields(certificate, ("kind", "proof_id", "permutation"), "Support transport")
    identifier = certificate["proof_id"]
    if type(identifier) is not str or identifier not in bank:
        raise ValueError("A transport references an unadmitted support proof")
    image = [_integer(v, "Permutation vertex", maximum=len(graph.types)-1)
             for v in _sequence(certificate["permutation"], "Type permutation")]
    if sorted(image) != list(range(len(graph.types))):
        raise ValueError("A support transport must be a bijection")
    if any(graph.types[v] != graph.types[w] for v, w in enumerate(image)):
        raise ValueError("A support transport must preserve every vertex type")
    dependencies = [(q, image[u], image[v]) for q, u, v in bank[identifier]]
    if any(graph.adj[u][q] != v for q, u, v in dependencies):
        raise ValueError("A transported proof is missing a required edge")
    return dependencies


def _initial_cover(run):
    """A fixed graph proof applies to every bijective completion of that graph."""
    _fields(run, ("schema", "problem", "frontier", "proof", "policy", "stats", "audit"),
            "initial support run")
    graph = verify_problem(run["problem"])
    open_scope = run["proof"] is None
    if run["frontier"] is not open_scope:
        raise ValueError("Initial support frontier does not agree with its proof")
    v2 = run["schema"] == "portsearch-matching-initial-v2"
    if v2:
        policy = run["policy"]
        if type(policy) is not dict:
            raise ValueError("Invalid rectangle preflight policy")
        _integer(policy.get("rectangle_work"), "Rectangle work", minimum=1, maximum=8_000_000)
        _integer(policy.get("initial_support_work"), "Initial support work")
        anchor = _integer(policy.get("initial_support_anchor"), "D anchor", maximum=len(graph.types)-1)
        if not open_scope:
            proof = run["proof"]
            if type(proof) is not dict or proof.get("anchor") != anchor:
                raise ValueError("Fixed support anchor does not match the invocation")
            if proof.get("kind") == "rectangle_support_v1":
                from .rectangle_verify import verify_rectangle
                verify_rectangle(graph, proof)
            elif policy["initial_support_work"]:
                from .support_verify import verify_support
                verify_support(graph, proof)
            else:
                raise ValueError("Unsupported fixed rectangle proof")
    elif not open_scope:
        from .support_verify import verify_support
        verify_support(graph, run["proof"])
    pools = []
    for label in _POS:
        sources = sum(label in _TYPES[t] and graph.adj[i][label] < 0 for i, t in enumerate(graph.types))
        targets = sum(_INV[label] in _TYPES[t] and graph.adj[i][_INV[label]] < 0
                      for i, t in enumerate(graph.types))
        if sources != targets:
            raise ValueError("Unbalanced residual matching")
        pools.append(sources)
    audit = {"status": "CHECKED_PARTIAL" if open_scope else "CHECKED_EXCLUDED_IN_SCOPE",
             "problem_sha256": _fingerprint(run["problem"]), "residual_factorials": pools,
             "cuts": int(not open_scope), "unresolved": 0,
             "frontier": "all_completions" if open_scope else None,
             "boolean_audit": None, "method": "fixed_support_probe_v2" if v2 else "fixed_potential_support_v1"}
    # The factorials specify the entire exact count even beyond Python's
    # decimal conversion limit. Never change that process-wide limit.
    if max(pools) <= 310:
        count = math.prod(math.factorial(n) for n in pools)
        if count < 10**640:
            audit["unfiltered_matchings"] = count
    return audit


def verify_run(run, *, drat_trim=None, timeout=60):
    if type(run) is dict and run.get("schema") in ("portsearch-matching-initial-v1", "portsearch-matching-initial-v2"):
        return _initial_cover(run)
    v5 = type(run) is dict and run.get("schema") == "portsearch-matching-run-v5"
    if v5:
        if type(run.get("policy")) is not dict:
            raise ValueError("Invalid rectangle matching policy")
        _integer(run["policy"].get("rectangle_work"), "Rectangle work", maximum=8_000_000)
    has_bank = v5 or (type(run) is dict and run.get("schema") == "portsearch-matching-run-v4")
    v3 = type(run) is dict and run.get("schema") == "portsearch-matching-run-v3"
    _fields(run, ("schema", "problem", "rules", "cuts", "candidates", "frontier",
                  "proof", "stats", "policy", "audit") + (("theory",) if v3 or has_bank else ())
                  + (("support_proofs",) if has_bank else ()), "matching run")
    legacy = run["schema"] in ("portsearch-matching-run-v1", "portsearch-matching-run-v2")
    if not (legacy or has_bank or v3) or type(run["frontier"]) is not bool:
        raise ValueError("Invalid matching run schema or frontier")
    initial, variables, clauses, count = _encoding(run["problem"])
    bank = _support_bank(run, initial) if has_bank else {}
    if has_bank and run["theory"] not in (None, "closed-walk-implications-v1"):
        raise ValueError("Unsupported word-theory encoding")
    v3 = v3 or (has_bank and run["theory"] is not None)
    checked_rules = _rules(run["rules"])
    total_variables = len(variables)
    theory_clauses = []
    if v3:
        if run["theory"] != "closed-walk-implications-v1":
            raise ValueError("Unsupported word-theory encoding")
        from .word_verify import word_encoding
        total_variables, theory_clauses = word_encoding(initial, variables, run["rules"])
        clauses.extend(theory_clauses)

    fixed = set(initial.edges)
    guards = []
    # The scope has already been checked. Reuse its fixed adjacency and roll
    # back only this cut's residual edges, instead of reparsing every fixed edge.
    graph = _Graph(initial.k, initial.types, initial.inventory)
    for edge in initial.edges:
        graph.link(*edge)
    for cut in _sequence(run["cuts"], "Physical cuts"):
        _fields(cut, ("guard", "certificate"), "Physical cut")
        edges = []
        for edge in _sequence(cut["guard"], "Guard"):
            edge = tuple(_integer(v, "Guard entry") for v in _sequence(edge, "Guard edge"))
            if len(edge) != 3 or edge not in variables:
                raise ValueError("A guard edge is not a residual variable")
            edges.append(edge)
        if edges != sorted(set(edges)):
            raise ValueError("Guard edges must be sorted and distinct")
        for edge in edges:
            graph.link(*edge)
        certificate = cut["certificate"]
        if type(certificate) is dict and certificate.get("kind") == "support_transport_v1":
            dependencies = _transport(certificate, bank, graph)
        elif v5 and type(certificate) is dict and certificate.get("kind") == "rectangle_support_v1":
            from .rectangle_verify import verify_rectangle
            dependencies = verify_rectangle(graph, certificate)
        elif type(certificate) is dict and certificate.get("kind") == "outside_connectivity":
            _fields(certificate, ("kind",), "Connectivity cut")
            if run["problem"]["connectivity"] != "connected" or not graph.complete or connected(graph):
                raise ValueError("This connectivity cut does not exclude an out-of-scope completion")
            dependencies = graph.edges
        else:
            dependencies = _rejection(graph, certificate, run["problem"]["girth"], checked_rules)
        if not set(dependencies) <= fixed | set(edges):
            raise ValueError("A guard omitted a mathematical dependency")
        guard = frozenset(variables[edge] for edge in edges)
        guards.append(guard)
        clauses.append(sorted(-variable for variable in guard))
        for label, source, target in edges:
            graph.adj[source][label] = -1
            graph.adj[target][_INV[label]] = -1
        del graph.edges[len(initial.edges):]
    guard_index = {}
    for guard in guards:
        if guard:
            guard_index.setdefault(min(guard), []).append(guard)
    empty_guard = frozenset() in guards
    models = set()
    variable_edges = list(variables)
    for dump in _sequence(run["candidates"], "Candidates"):
        if run["schema"] == "portsearch-matching-run-v1":
            model = _candidate(run["problem"], dump, initial, variables)
        else:
            identifiers = tuple(_integer(v, "Candidate variable", minimum=1, maximum=len(variables))
                                for v in _sequence(dump, "Compact candidate"))
            if identifiers != tuple(sorted(set(identifiers))):
                raise ValueError("Candidate variables must be sorted and distinct")
            graph = _Graph(initial.k, initial.types, initial.inventory)
            for edge in initial.edges:
                graph.link(*edge)
            for identifier in identifiers:
                graph.link(*variable_edges[identifier - 1])
            if not graph.complete:
                raise ValueError("A compact candidate is not a complete matching")
            _candidate_structure(run["problem"], graph)
            model = frozenset(identifiers)
        covered = any(guard <= model for variable in model for guard in guard_index.get(variable, ()))
        if model in models or empty_guard or covered:
            raise ValueError("A candidate is duplicated or covered by an admitted cut")
        models.add(model)
        clauses.append(sorted(-variable for variable in model))
    boolean = None
    if not run["frontier"]:
        boolean = verify_boolean_cover(total_variables, clauses, run["proof"], drat_trim=drat_trim, timeout=timeout)
    status = ("CHECKED_PARTIAL" if run["frontier"] else
              "CHECKED_EXHAUSTED_WITH_UNRESOLVED" if models else "CHECKED_EXCLUDED_IN_SCOPE")
    return {"status": status, "problem_sha256": _fingerprint(run["problem"]),
            "unfiltered_matchings": count, "cuts": len(guards), "unresolved": len(models),
            "frontier": (("complement_of_word_theory_cuts_and_candidates" if v3 else
                          "complement_of_checked_cuts_and_candidates") if run["frontier"] else None),
            "boolean_audit": boolean,
            **({"theory": {"kind": run["theory"], "rules": len(checked_rules),
                           "auxiliary_variables": total_variables - len(variables),
                           "clauses": len(theory_clauses)}} if v3 else {})}
