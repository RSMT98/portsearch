"""Machine-readable command line interface; no background process or network."""

import argparse
import json
from contextlib import contextmanager
import os
from pathlib import Path
import sqlite3
import sys

from .persistence import Store, configuration


def _emit(data, output):
    text = json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + "\n"
    if output:
        path = Path(output)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
    else:
        sys.stdout.write(text)


def _girths(text):
    try:
        values = [int(value) for value in text.split(",")]
    except ValueError as exc:
        raise argparse.ArgumentTypeError("girths must be comma-separated positive integers") from exc
    if not values or any(value < 1 for value in values):
        raise argparse.ArgumentTypeError("girths must be positive")
    return values


def parser():
    root = argparse.ArgumentParser(
        description="Proof-carrying combinatorial search; survivors are not torsion-free certificates."
    )
    commands = root.add_subparsers(dest="command", required=True)
    search = commands.add_parser("search", help="start or resume a bounded amount of a fair size search")
    search.add_argument("--db", required=True)
    search.add_argument("--steps", type=int, default=10000)
    search.add_argument("--seconds", type=float, help="soft wall limit, checked between committed quanta")
    search.add_argument("--max-k", type=int, help="largest k; 0 means unbounded dovetailing; new-session default 9")
    search.add_argument("--girths", type=_girths, help="explicit search constraints; new-session default 6")
    search.add_argument("--quantum", type=int, help="work per dimension per round; new-session default 128")
    search.add_argument("--mode", choices=("incremental", "leaf"))
    search.add_argument(
        "--no-oracle", action="store_true", default=None,
        help="disable algebra discovery; an explicitly enabled core fallback remains enabled",
    )
    search.add_argument(
        "--oracle-strategy", choices=("pairwise", "closure", "goals", "factors"),
        help="algebra discovery strategy; new-session default closure",
    )
    search.add_argument(
        "--oracle-schedule", choices=("leaf", "cycles"),
        help="when to run algebra discovery; new-session default leaf",
    )
    search.add_argument(
        "--lookahead", choices=("off", "empty", "hall"),
        help="partial-graph matching checks; new-session default off",
    )
    search.add_argument(
        "--lookahead-limit", type=int,
        help="lookahead residual-size limit; new-session default 64",
    )
    search.add_argument(
        "--core-fallback", action=argparse.BooleanOptionalAction, default=None,
        help="check core powers at complete leaves, independently of algebra discovery; default off",
    )
    search.add_argument(
        "--core-product-limit", type=int,
        help="core-power product budget; new-session default 200000",
    )
    search.add_argument("--empty-library", action="store_true", default=None)
    search.add_argument("--output")
    for name in ("status", "audit", "export-rules", "export-candidates"):
        command = commands.add_parser(name)
        command.add_argument("--db", required=True)
        command.add_argument("--output")
    load = commands.add_parser("import-rules", help="verify and import transferable algebra proofs")
    load.add_argument("--db", required=True)
    load.add_argument("--input", required=True)
    load.add_argument("--output")
    forest = commands.add_parser("forest", help="check a z/w forest and optionally export a fixed matching scope")
    forest.add_argument("--input", required=True, help="full inventory graph with only z and w matched")
    forest.add_argument("--copies", type=int, help="export this many copies, with global x and y pools")
    forest.add_argument("--initial-output", help="new graph file for match --initial (requires --copies)")
    forest.add_argument("--output", help="exact excursion certificate, not a finite group verdict")
    law = commands.add_parser("turn-law", help="verify a Phase41 neighbor law and construct optional matching pools")
    law.add_argument("--input", type=Path, required=True, help="exact neighbor-law certificate")
    law.add_argument("--selected", type=int, help="odd formal selected count for a rounded nonuniform layout")
    law.add_argument("--layout-output", type=Path, help="write the finite pool layout to a new file")
    law.add_argument("--graph-output", type=Path, help="write a single unconditioned sample to a new file")
    law.add_argument("--seed", type=int, help="integer sample seed (default 0)")
    law.add_argument("--output", type=Path, help="write the arithmetic audit")
    match = commands.add_parser("match", help="start/resume an all-component checked matching search")
    match.add_argument("--state", required=True, help="atomic JSON cover/checkpoint file")
    scope = match.add_mutually_exclusive_group()
    scope.add_argument("--k", type=int)
    scope.add_argument("--inventory", help="seven comma-separated balanced type counts")
    scope.add_argument("--initial", help="JSON full-inventory partial graph")
    match.add_argument("--girth", type=int)
    match.add_argument("--connectivity", choices=("any", "connected"))
    match.add_argument("--models", type=int, default=1000)
    match.add_argument("--solver", choices=("cadical300", "cadical195", "glucose42", "minisat22", "maplesat", "maplechrono"))
    match.add_argument("--oracle", choices=("off", "pairwise", "closure", "goals", "factors"))
    match.add_argument("--oracle-steps", type=int)
    match.add_argument("--support-orbits", type=int, help="additional type-permutation proposals per support proof; default zero")
    match.add_argument("--support-work", type=int, help="native TF-conditional support work per candidate; default off")
    rectangle_help = ("matching: two-sided TF support work (1..8000000) on fixed edges and per "
                      "surviving model; uses bounded windows and leaves misses open; 0 disables")
    match.add_argument("--rectangle-work", type=int, help=rectangle_help)
    match.add_argument("--initial-support-work", type=int,
                       help="probe fixed edges before SAT encoding; combine with --models 0 for a standalone check")
    match.add_argument("--initial-support-anchor", type=int,
                       help="vertex ID for the initial D probe (default 0)")
    match.add_argument("--completion-work", type=int)
    match.add_argument("--max-conflicts", type=int)
    match.add_argument("--initial-girth-probes", type=int, help="optional upfront fixed-path girth budget; default off")
    match.add_argument("--support-bounds", action=argparse.BooleanOptionalAction, default=None,
                       help="add scoped x/y power exclusions from the support-sum theorem")
    match.add_argument("--component-bound", action=argparse.BooleanOptionalAction, default=None,
                       help="use the published support bound for sealed odd components")
    match.add_argument("--word-clauses", action=argparse.BooleanOptionalAction, default=None,
                       help="compile checked word rules across all closed-walk occurrences")
    match.add_argument("--rule-library", help="JSON list of checked rules, or an object containing rules")
    match.add_argument("--seeds", action=argparse.BooleanOptionalAction, default=None)
    match.add_argument("--output", help="write summary; full evidence is always in --state")
    audit_match = commands.add_parser("match-audit", help="independently replay a matching cover")
    audit_match.add_argument("--state", required=True)
    audit_match.add_argument("--output")
    export_match = commands.add_parser("match-export-candidates", help="expand checked UNKNOWN matchings for inspection")
    export_match.add_argument("--state", required=True)
    export_match.add_argument("--output")
    k3 = commands.add_parser("k3", help="full k3: certify disconnected exclusion and search the connected remainder")
    k3.add_argument("--state", required=True)
    k3.add_argument("--models", type=int, default=1000)
    k3.add_argument("--oracle", choices=("off", "pairwise", "closure", "goals", "factors"))
    k3.add_argument("--oracle-steps", type=int)
    k3.add_argument("--support-orbits", type=int, help="additional type-permutation proposals per support proof; default zero")
    k3.add_argument("--support-work", type=int, help="native TF-conditional support work per candidate; default off")
    k3.add_argument("--completion-work", type=int)
    k3.add_argument("--max-conflicts", type=int)
    k3.add_argument("--support-bounds", action=argparse.BooleanOptionalAction, default=None)
    k3.add_argument("--word-clauses", action=argparse.BooleanOptionalAction, default=None)
    k3.add_argument("--rule-library", help="import reusable word proofs before continuing")
    k3.add_argument("--output")
    k3_audit = commands.add_parser("k3-audit", help="independently replay both parts of the full k3 scope")
    k3_audit.add_argument("--state", required=True)
    k3_audit.add_argument("--output")
    k3_export = commands.add_parser("k3-export-candidates", help="export UNKNOWN graphs, not counterexamples")
    k3_export.add_argument("--state", required=True)
    k3_export.add_argument("--output")
    for name in ("k3-skeleton", "k3-skeleton-audit"):
        command = commands.add_parser(name, help="search or independently replay the uniform k3 x/y and w partition")
        command.add_argument("--state", required=True, help="directory of atomic proof shards")
        command.add_argument("--workers", type=int, default=1)
        command.add_argument("--output")
        if name == "k3-skeleton":
            command.add_argument("--depth", type=int, choices=range(7), default=0,
                                 help="maximum number of w attachments per x/y graph")
            command.add_argument("--shards", type=int, help="maximum new or deepened shards to publish")
    for name in ("k3-z", "k3-z-audit"):
        command = commands.add_parser(name, help="cover all z permutations for one fixed k3 x/y/w graph")
        command.add_argument("--initial", required=True, help="type-ordered graph with exactly x/y/w fixed")
        command.add_argument("--state", required=True, help="binary gzip proof file")
        command.add_argument("--output")
    solve = commands.add_parser("solve", help="start, resume or audit one unrestricted uniform size")
    solve.add_argument("--k", required=True, type=int, help="positive odd multiplicity of each vertex type")
    solve.add_argument("--state", help="campaign directory (default: portsearch-results/solve-kN)")
    solve.add_argument("--workers", type=int,
                       help="worker limit (default: up to 10 available CPUs; matching uses one)")
    solve.add_argument("--backend", choices=("selected", "matching"),
                       help="override automatic backend selection for a new campaign")
    solve.add_argument("--charts", dest="chart_budget", type=int, help="new selected x/y orbits (manual default 10000)")
    solve.add_argument("--attachments", type=int, help="new type-2 ranks (manual default 1000)")
    solve.add_argument("--refine", type=int, help="revisit this many prior open regions in FIFO order")
    solve.add_argument("--splits", type=int, help="w/z splits per selected input (manual default 0)")
    solve.add_argument("--effort", type=int, help="selected overlap budget per node (0..40, manual default 5)")
    solve.add_argument("--table-rows", type=int, help="selected Cayley definitions per fallback (0..65535)")
    solve.add_argument("--block-edges", type=int, help="enable checked mixed-cycle blocks up to this many edges per block")
    solve.add_argument("--joint-relators", action="store_true", default=None,
                       help="combine short mixed relations using checked partial Cayley tables")
    solve.add_argument("--z-cycles", action="store_true", default=None,
                       help="apply the checked z-cycle refinement to a new or v4 mixed census")
    solve.add_argument("--dual-z", action="store_true", default=None,
                       help="apply v6 deep joint/central blocks, dual forward+reverse z chains, and profile-v2")
    solve.add_argument("--models", type=int, help="request a matching search with this many models per launch")
    solve.add_argument("--rectangle-work", type=int, help=rectangle_help)
    solve.add_argument("--initial-support-work", type=int,
                       help="matching backend budget for one initial support proof")
    solve.epilog = ("Automatic selected searches admit one catalogue batch and at most four new "
                    "stages. Checkpoints over 256 MiB of stage proofs require explicit replay "
                    "or a manual budget. Explicit options schedule one manual round.")
    solve.add_argument("--audit-only", action="store_true", help="replay the saved proofs without searching")
    solve.add_argument("--output", help="write the detailed result instead of printing the audit summary")
    for name in ("k3-queue", "k3-extend", "k3-extend-audit"):
        command = commands.add_parser(name, help="materialize, advance or replay checked k3 extension trees")
        command.add_argument("--state", required=True, help="extension directory (separate from skeleton proofs)")
        command.add_argument("--workers", type=int, default=1)
        command.add_argument("--output")
        if name != "k3-extend":
            command.add_argument("--base", required=True, help="depth-six skeleton directory with v3 refinements")
        else:
            command.add_argument("--depth", type=int, required=True, help="maximum assigned targets: 6 w then 9 z")
            command.add_argument("--effort", type=int, default=5, help="overlap steps per node (0..40)")
            command.add_argument("--order", type=int, default=0, help="shortest first (0) or rotated target order (1..9)")
            command.add_argument("--work", type=int, default=100000, help="split limit per tree")
            command.add_argument("--table-rows", type=int, default=0, help="additional Cayley rows per fallback (0..65535)")
            command.add_argument("--start", type=int, default=0, help="first included shard start")
            command.add_argument("--stop", type=int, default=785, help="exclusive shard start limit")
    for name in ("reduce-cycles", "reduce-cycles-audit"):
        command = commands.add_parser(name, help="simplify or check one fixed presentation; not a TF test")
        command.add_argument("--input", required=True, type=Path, help="original JSON port graph")
        if name == "reduce-cycles":
            from .cycle_reduction import DEFAULT_MAX_STEPS, DEFAULT_PAIR_BUDGET
            command.add_argument("--max-steps", type=int, default=DEFAULT_MAX_STEPS)
            command.add_argument("--pair-budget", type=int, default=DEFAULT_PAIR_BUDGET)
        else:
            command.add_argument("--proof", required=True, type=Path, help="saved reduce-cycles output")
        command.add_argument("--output", type=Path)
    triage = commands.add_parser("triage", help="bounded source-bound D/torsion/free-group facts; not pruning")
    triage.add_argument("--input", required=True, help="JSON port graph")
    triage.add_argument("--max-images", type=int, default=64)
    triage.add_argument("--output")
    benchmark = commands.add_parser("benchmark", help="run deterministic, small correctness-controlled comparisons")
    benchmark.add_argument("--output")
    return root


def _write_checkpoint(path, result):
    import tempfile
    from .words import canonical_json

    # The old checkpoint remains readable until a complete new record is
    # flushed and atomically renamed. A directory fsync makes rename durable.
    descriptor, temporary = tempfile.mkstemp(prefix=path.name + ".", dir=path.parent)
    try:
        with os.fdopen(descriptor, "w") as stream:
            stream.write(canonical_json(result) + "\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
        directory = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(directory)
        finally:
            os.close(directory)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)


@contextmanager
def _matching_state(path):
    import fcntl

    path.parent.mkdir(parents=True, exist_ok=True)
    with path.with_name(path.name + ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        previous = None
        if path.exists():
            previous = json.loads(path.read_text())
            if (type(previous) is not dict or type(previous.get("problem")) is not dict or
                    type(previous.get("policy")) is not dict):
                raise ValueError("Malformed matching checkpoint")
        yield previous


def _law_command(arguments):
    from .neighbor_law import NeighborLaw

    n = arguments.selected
    files = [p for p in (arguments.layout_output, arguments.graph_output) if p]
    if files and n is None:
        raise ValueError("Specify --selected to generate a layout or sample")
    if arguments.seed is not None and not arguments.graph_output:
        raise ValueError("--seed requires --graph-output")
    paths = [arguments.input, *files]
    if arguments.output:
        paths.append(arguments.output)
    if len(set(p.resolve() for p in paths)) != len(paths):
        raise ValueError("Use separate paths for the law, layout, sample and audit")
    if arguments.output and arguments.output.exists() and arguments.input.samefile(arguments.output):
        raise ValueError("Keep the original certificate separate from the audit")
    if any(p.exists() or p.is_symlink() for p in files):
        raise ValueError("Choose new files for the layout and sample")
    law = NeighborLaw(json.loads(arguments.input.read_bytes()))
    result = law.summary.copy()
    if n is not None:
        layout = law.layout(n)
        result["rounded"] = {"formal_selected": n, "inventory": layout["inventory"],
                             "refined_types": len(layout["refined"]), "finite_matching_status": "UNKNOWN"}
        exports = []
        if arguments.layout_output:
            exports.append((arguments.layout_output, layout))
        if arguments.graph_output:
            seed = arguments.seed or 0
            result["rounded"]["unconditioned_seed"] = seed
            exports.append((arguments.graph_output, law.sample(n, seed)))
        for path, data in exports:
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("x", encoding="utf-8") as stream:
                json.dump(data, stream, separators=(",", ":"), allow_nan=False)
                stream.write("\n")
    return result


def _matching_command(arguments):
    from .matching import MatchingProblem, run

    path = Path(arguments.state)
    with _matching_state(path) as previous:
        old_scope = previous["problem"] if previous else {}
        girth = arguments.girth if arguments.girth is not None else old_scope.get("girth", 1)
        connectivity = arguments.connectivity or old_scope.get("connectivity", "any")
        if arguments.initial:
            problem = MatchingProblem.from_initial(json.loads(Path(arguments.initial).read_text()), girth=girth, connectivity=connectivity)
        elif arguments.inventory:
            inventory = [int(value) for value in arguments.inventory.split(",")]
            problem = MatchingProblem.from_inventory(inventory, girth=girth, connectivity=connectivity)
        elif arguments.k is not None or previous is None:
            problem = MatchingProblem.uniform(arguments.k if arguments.k is not None else 1, girth=girth, connectivity=connectivity)
        else:
            problem = MatchingProblem.from_initial(old_scope["initial"], girth=girth, connectivity=connectivity)
        options = {"oracle": "closure"}
        if previous:
            options.update({key: value for key, value in previous["policy"].items() if key != "max_models"})
        fields = ("solver", "oracle", "oracle_steps", "completion_work", "max_conflicts", "seeds",
                  "initial_girth_probes", "word_clauses", "component_bound", "support_bounds",
                  "support_work", "support_orbits", "initial_support_work", "initial_support_anchor",
                  "rectangle_work")
        if options.keys() - set(fields):
            raise ValueError("Unknown saved matching policy option")
        for field in fields:
            value = getattr(arguments, field)
            if value is not None:
                options[field] = value
        if ((arguments.initial_support_work == 0 or arguments.rectangle_work == 0)
                and not options.get("initial_support_work") and not options.get("rectangle_work")
                and arguments.initial_support_anchor is None):
            options.pop("initial_support_anchor", None)
        if arguments.rule_library:
            options["admitted_rules"] = _rule_library(arguments.rule_library)
        result = run(problem, resume=previous, max_models=arguments.models, **options)
        _write_checkpoint(path, result)
    return {"state": str(path), "audit": result["audit"], "stats": result["stats"],
            "policy": result["policy"]}


def _solve_workers():
    try:
        available = len(os.sched_getaffinity(0))
    except (AttributeError, OSError):
        available = os.cpu_count() or 1
    return min(10, available)


def _solve_command(arguments):
    from .selected_regions import Profile
    from .skeleton_campaign import _lock

    k = arguments.k
    if k < 1 or k % 2 == 0:
        raise ValueError("Uniform search requires a positive odd k")
    if arguments.workers is not None and arguments.workers < 1:
        raise ValueError("Worker limit must be positive")
    state = Path(arguments.state or f"portsearch-results/solve-k{k}")
    profile = Profile(k, k, k)
    backend = arguments.backend
    if backend is None:
        if (state / "selected.json").exists():
            backend = "selected"
        elif (state / "matching.json").exists() or (state / "matching.json.lock").exists():
            backend = "matching"
        elif (arguments.initial_support_work is not None or arguments.rectangle_work is not None) and not (state / "base").is_dir():
            backend = "matching"
        elif k == 3:
            backend = "skeleton"
        elif arguments.models is not None:
            backend = "matching"
        else:
            try:
                profile.native_header()
            except ValueError:
                backend = "matching"
            else:
                backend = "selected"
    workers = 1 if backend == "matching" else arguments.workers or _solve_workers()
    selected_options = {name: getattr(arguments, name)
                        for name in ("chart_budget", "attachments", "refine", "splits", "effort",
                                     "table_rows", "block_edges", "joint_relators", "z_cycles", "dual_z")
                        if getattr(arguments, name) is not None}
    if selected_options and (backend != "selected" or arguments.audit_only):
        raise ValueError("Selected search options require an active selected search")
    if arguments.initial_support_work is not None:
        if backend != "matching" or arguments.audit_only:
            raise ValueError("--initial-support-work requires an active matching search")
        if arguments.initial_support_work < 0:
            raise ValueError("Initial support work must be nonnegative")
    if arguments.rectangle_work is not None:
        if backend != "matching" or arguments.audit_only:
            raise ValueError("--rectangle-work requires an active matching search")
        from .rectangle import MAX_WORK
        if not 0 <= arguments.rectangle_work <= MAX_WORK:
            raise ValueError(f"Rectangle work must be in 0..{MAX_WORK}")
    if arguments.models is not None:
        if arguments.audit_only or backend != "matching":
            raise ValueError("--models applies only to a matching search")
        if arguments.models < 0:
            raise ValueError("Model budget must be nonnegative")

    base, checkpoint = state / "base", state / "matching.json"
    if arguments.output and Path(arguments.output).resolve().is_relative_to(state.resolve()):
        raise ValueError("Write --output outside the campaign directory to protect saved proofs")
    if backend == "selected":
        from .selected_campaign import campaign
        if not arguments.audit_only and not selected_options:
            selected_options["automatic"] = True
        report = campaign(state, profile, audit=arguments.audit_only,
                          workers=workers, **selected_options)
        info = {"k": k, "state": str(state), "backend": backend, "workers": workers}
        return {**info, "audit": report} if arguments.output else {**info, **report}
    if not arguments.audit_only:
        state.mkdir(parents=True, exist_ok=True)

    # Reserve the layout before releasing the directory lock to the k=3
    # scheduler. Its original directories remain directly resumable.
    with _lock(state, arguments.audit_only):
        if backend == "skeleton":
            if checkpoint.exists() or (not base.is_dir() and any(state.iterdir())):
                raise ValueError("Expected an empty directory or a uniform k=3 campaign")
            if not arguments.audit_only:
                base.mkdir(exist_ok=True)
        else:
            from .matching import MatchingProblem, run
            from .matching_verify import verify_run

            if base.exists() or (not checkpoint.exists() and
                                 any(p.name != 'matching.json.lock' for p in state.iterdir())):
                raise ValueError("Expected an empty directory or a uniform matching campaign")
            problem = MatchingProblem.uniform(k)
            if arguments.audit_only:
                saved = json.loads(checkpoint.read_bytes())
                audit = verify_run(saved)
                if saved["problem"] != problem.dump():
                    raise ValueError("Saved matching scope differs from the requested uniform k")
                result = {"audit": audit}
            else:
                with _matching_state(checkpoint) as previous:
                    budget = 1000 if arguments.models is None else arguments.models
                    rectangles = arguments.rectangle_work
                    initial_work = arguments.initial_support_work
                    if previous and previous.get("schema") in ("portsearch-matching-initial-v2",
                                                                "portsearch-matching-run-v5"):
                        if rectangles is None:
                            rectangles = previous["policy"].get("rectangle_work")
                        if initial_work is None:
                            initial_work = previous["policy"].get("initial_support_work")
                    saved = run(problem, resume=previous, max_models=budget, oracle="closure",
                                initial_support_work=initial_work or 0,
                                rectangle_work=rectangles or 0)
                    _write_checkpoint(checkpoint, saved)
                result = {key: saved[key] for key in ("audit", "policy", "stats")}

    if backend == "skeleton":
        from .extension_campaign import audit, solve
        if arguments.audit_only:
            result = {"audit": audit(state, base=base, workers=workers)}
        else:
            result = solve(state, workers=workers)
    info = {"k": k, "state": str(state), "backend": backend, "workers": workers}
    if arguments.output:
        return {**result, **info}
    return {**{key: value for key, value in result["audit"].items() if key != "shards"}, **info}


def _rule_library(path):
    from .verify import verify_rule
    value = json.loads(Path(path).read_text())
    rules = value.get("rules") if type(value) is dict else value
    if type(rules) is not list:
        raise ValueError("A rule library must be a list or an object containing a rules list")
    for rule in rules:
        verify_rule(rule)
    return rules


def _k3_command(arguments):
    import fcntl
    from .k3 import run

    path = Path(arguments.state)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.with_name(path.name + ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        previous = json.loads(path.read_text()) if path.exists() else None
        options = {}
        if previous:
            options.update({key: value for key, value in previous["connected"]["policy"].items()
                            if key != "max_models"})
        for field in ("oracle", "oracle_steps", "completion_work", "max_conflicts", "word_clauses", "support_bounds", "support_work", "support_orbits"):
            value = getattr(arguments, field)
            if value is not None:
                options[field] = value
        if arguments.rule_library:
            options["admitted_rules"] = _rule_library(arguments.rule_library)
        result = run(resume=previous, max_models=arguments.models, **options)
        _write_checkpoint(path, result)
    return {"state": str(path), "audit": result["audit"],
            "stats": result["connected"]["stats"], "policy": result["connected"]["policy"]}


def main(argv=None):
    arguments = parser().parse_args(argv)
    try:
        if arguments.command == "k3":
            result = _k3_command(arguments)
        elif arguments.command in ("k3-skeleton", "k3-skeleton-audit"):
            from .skeleton_campaign import campaign
            result = campaign(Path(arguments.state), workers=arguments.workers,
                              depth=getattr(arguments, "depth", None),
                              limit=getattr(arguments, "shards", None))
        elif arguments.command in ("k3-z", "k3-z-audit"):
            from .skeleton_campaign import z_tail
            result = z_tail(json.loads(Path(arguments.initial).read_text()), arguments.state,
                            audit=arguments.command == "k3-z-audit")
        elif arguments.command == "solve":
            result = _solve_command(arguments)
        elif arguments.command == "k3-queue":
            from .xyw_frontier import generate
            state = Path(arguments.state)
            state.mkdir(parents=True, exist_ok=True)
            from .skeleton_campaign import _lock
            with _lock(state, False):
                if (state / "stages").exists() or (state / "queue.json").exists():
                    raise ValueError("Choose a fresh extension directory")
                result = generate(Path(arguments.base), state / "queue", arguments.workers)
                _write_checkpoint(state / "queue.json", result)
        elif arguments.command in ("k3-extend", "k3-extend-audit"):
            from .extension_campaign import audit, run
            if arguments.command == "k3-extend":
                result = run(Path(arguments.state), workers=arguments.workers, depth=arguments.depth,
                             effort=arguments.effort, order=arguments.order, work=arguments.work,
                             table_rows=arguments.table_rows, start=arguments.start, stop=arguments.stop)
            else:
                result = audit(Path(arguments.state), base=Path(arguments.base), workers=arguments.workers)
        elif arguments.command in ("k3-audit", "k3-export-candidates"):
            from .component_verify import verify_k3_campaign
            saved = json.loads(Path(arguments.state).read_text())
            result = verify_k3_campaign(saved)
            if arguments.command == "k3-export-candidates":
                from .matching import candidate_graphs
                result = {"schema": "portsearch-k3-candidates-v1", "audit": result,
                          "candidates": list(candidate_graphs(saved["connected"]))}
        elif arguments.command == "turn-law":
            result = _law_command(arguments)
        elif arguments.command == "forest":
            from .forest import check_forest, repeat_forest
            if (arguments.copies is None) != (arguments.initial_output is None):
                raise ValueError("Specify --copies and --initial-output together")
            source = Path(arguments.input)
            targets = [source.resolve()]
            targets.extend(Path(p).resolve() for p in (arguments.output, arguments.initial_output) if p)
            if len(set(targets)) != len(targets):
                raise ValueError("Use separate paths for the template, matching input and certificate")
            template = json.loads(source.read_text())
            result = check_forest(template)
            if arguments.initial_output:
                scope = repeat_forest(template, arguments.copies)
                target = Path(arguments.initial_output)
                target.parent.mkdir(parents=True, exist_ok=True)
                with target.open("x", encoding="utf-8") as out:
                    json.dump(scope, out)
                    out.write("\n")
        elif arguments.command == "match":
            result = _matching_command(arguments)
        elif arguments.command == "match-audit":
            from .matching_verify import verify_run
            result = verify_run(json.loads(Path(arguments.state).read_text()))
        elif arguments.command == "match-export-candidates":
            from .matching import candidate_graphs
            from .matching_verify import verify_run
            saved = json.loads(Path(arguments.state).read_text())
            audit = verify_run(saved)
            result = {"schema": "portsearch-matching-candidates-v1", "audit": audit,
                      "candidates": list(candidate_graphs(saved))}
        elif arguments.command in ("reduce-cycles", "reduce-cycles-audit"):
            from .cycle_verify import verify_cycle_reduction
            source = arguments.input
            target = arguments.output
            proof = getattr(arguments, "proof", None)
            if target and target.exists() and (target.samefile(source) or (proof and target.samefile(proof))):
                raise ValueError("Keep the original graph and proof separate from the output")
            graph = json.loads(source.read_bytes())
            if proof:
                result = verify_cycle_reduction(graph, json.loads(proof.read_bytes()))
            else:
                from .cycle_reduction import reduce_cycles
                result = reduce_cycles(graph, max_steps=arguments.max_steps, pair_budget=arguments.pair_budget)
                verify_cycle_reduction(graph, result)
        elif arguments.command == "triage":
            from .triage import triage
            from .triage_verify import verify_triage
            graph = json.loads(Path(arguments.input).read_text())
            packet = triage(graph, max_images=arguments.max_images)
            result = {"proof": packet, "audit": verify_triage(graph, packet)}
        elif arguments.command == "benchmark":
            from .benchmark import run_benchmarks
            result = run_benchmarks()
        elif arguments.command == "search":
            options = {}
            if arguments.max_k is not None:
                options["max_k"] = None if arguments.max_k == 0 else arguments.max_k
            for field in (
                "girths", "quantum", "mode", "oracle_strategy", "oracle_schedule",
                "lookahead", "lookahead_limit", "core_fallback", "core_product_limit",
            ):
                value = getattr(arguments, field)
                if value is not None:
                    options[field] = value
            if arguments.no_oracle:
                options["oracle"] = False
            if arguments.empty_library:
                options["seeds"] = False
            if Path(arguments.db).is_file():
                with Store(arguments.db, readonly=True) as existing:
                    existing.validate_resume_options(options)
                    config = dict(existing.config)
            else:
                config = configuration(**options)
            with Store(arguments.db, config) as store:
                result = store.run(arguments.steps, seconds=arguments.seconds)
        elif arguments.command == "import-rules":
            bundle = json.loads(Path(arguments.input).read_text(encoding="utf-8"))
            if not isinstance(bundle, dict) or bundle.get("schema") != "portsearch-rule-library-v1":
                raise ValueError("invalid rule library schema")
            if not isinstance(bundle.get("rules"), list):
                raise ValueError("rule library must contain a rules array")
            with Store(arguments.db) as store:
                result = store.import_rules(bundle["rules"])
        else:
            method = {
                "status": "status", "audit": "audit", "export-rules": "export_rules",
                "export-candidates": "export_candidates",
            }[arguments.command]
            with Store(arguments.db, readonly=True) as store:
                result = getattr(store, method)()
        _emit(result, arguments.output)
        return 0
    except KeyboardInterrupt:
        sys.stderr.write("Interrupted; only fully committed search quanta are saved.\n")
        return 130
    except (ValueError, OSError, sqlite3.Error) as exc:
        sys.stderr.write(json.dumps({"error": str(exc)}, sort_keys=True) + "\n")
        return 2
