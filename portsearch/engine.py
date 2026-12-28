"""Deterministic, resumable growth of connected rooted port graphs.

The root has type zero.  At the first unmatched port, existing vertices are
tried in vertex order, followed by one fresh vertex of each admissible type.
This covers the connected uniform graphs in scope without vertex permutations;
it does not give a unique representative of an unrooted isomorphism class.

One work unit is an edge trial (including its checks and rejection rollback)
or an exhausted DFS-frame exit.  Rule admission is an explicit operation
between quanta.  Independently verified physical proof dependencies permit
backjumping to a rejecting ancestor.  Its superseded prefixes are reported so
the caller can replace earlier descendant terminals and invalidate candidates.
"""

from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass
from typing import Any, Iterable

from .constraints import ConstraintState, check_full
from .core_oracle import propose_exclusion
from .hall import find_obstruction
from .model import Graph
from .rules import discover
from .verify import verify_rejection, verify_rule
from .words import fingerprint


_SCHEMA = "portsearch-engine-v3"
_COUNTERS = (
    "work",
    "edge_trials",
    "prunes",
    "complete_graphs",
    "unresolved",
    "backtracks",
    "learned_rules",
    "oracle_calls",
    "core_calls",
    "core_cuts",
    "lookahead_calls",
    "lookahead_labels",
    "lookahead_pairs",
    "lookahead_cuts",
)


@dataclass(slots=True)
class _Frame:
    choices: list[int]
    next_choice: int = 0


def _integer(value: Any, name: str, minimum: int = 0) -> int:
    if type(value) is not int or value < minimum:
        raise ValueError(f"{name} must be an integer >= {minimum}")
    return value


def validate_search_policy(
    *, mode, oracle, lookahead, lookahead_limit, oracle_strategy,
    oracle_schedule, core_fallback, core_product_limit,
) -> None:
    """Validate strategy choices separately from graph or session state."""
    if mode not in ("incremental", "leaf"):
        raise ValueError("mode must be 'incremental' or 'leaf'")
    if type(oracle) is not bool:
        raise ValueError("oracle must be a boolean")
    if lookahead not in ("off", "empty", "hall"):
        raise ValueError("lookahead must be 'off', 'empty', or 'hall'")
    _integer(lookahead_limit, "lookahead_limit", 1)
    if oracle_strategy not in ("pairwise", "closure", "goals", "factors"):
        raise ValueError("oracle_strategy must be 'pairwise', 'closure', 'goals', or 'factors'")
    if oracle_schedule not in ("leaf", "cycles"):
        raise ValueError("oracle_schedule must be 'leaf' or 'cycles'")
    if mode == "leaf" and (lookahead != "off" or oracle_schedule != "leaf"):
        raise ValueError("leaf mode cannot enable partial-graph lookahead or oracle calls")
    if type(core_fallback) is not bool:
        raise ValueError("core_fallback must be a boolean")
    _integer(core_product_limit, "core_product_limit")


def _checked_rules(rules: Iterable[dict[str, Any]]) -> dict[str, dict[str, Any]]:
    try:
        iterator = iter(rules)
    except TypeError as exc:
        raise ValueError("rules must be an iterable of proof objects") from exc
    checked: dict[str, dict[str, Any]] = {}
    for rule in iterator:
        frozen = deepcopy(rule)
        rule_id = verify_rule(frozen)
        checked[rule_id] = frozen
    return checked


class SearchEngine:
    """Search one odd ``k`` and explicit girth constraint.

    ``incremental`` checks after each edge; ``leaf`` evaluates the same fixed
    predicates only at complete graphs.  Proof-checked clauses admitted later
    can prune pending subtrees in either mode. Fixed-predicate leaf rejections
    do not backjump, so this mode remains a leaf-only baseline.

    Optional ordinary-core folding runs only on complete leaves surviving the
    cheaper checks. Its product-state limit is not a wall-time bound. A bounded
    UNKNOWN result never rejects a leaf; each successful proposal is replayed.

    Snapshots contain the admitted rules, counters, and frame indices. Resume with
    ``rules=()`` to use those embedded rules, then call :meth:`add_rules` for
    newer global clauses.  A nonempty supplied rule set must match the saved
    set exactly.
    """

    def __init__(
        self,
        k: int,
        girth: int = 1,
        rules: Iterable[dict[str, Any]] = (),
        mode: str = "incremental",
        snapshot: dict[str, Any] | None = None,
        oracle: bool = False,
        lookahead: str = "off",
        lookahead_limit: int = 64,
        oracle_strategy: str = "pairwise",
        oracle_schedule: str = "leaf",
        core_fallback: bool = False,
        core_product_limit: int = 200000,
    ) -> None:
        _integer(k, "k", 1)
        if k % 2 == 0:
            raise ValueError("k must be odd")
        _integer(girth, "girth", 1)
        validate_search_policy(
            mode=mode, oracle=oracle, lookahead=lookahead,
            lookahead_limit=lookahead_limit, oracle_strategy=oracle_strategy,
            oracle_schedule=oracle_schedule, core_fallback=core_fallback,
            core_product_limit=core_product_limit,
        )
        self.k = k
        self.girth = girth
        self.mode = mode
        self.oracle = oracle
        self.lookahead = lookahead
        self.lookahead_limit = lookahead_limit
        self.oracle_strategy = oracle_strategy
        self.oracle_schedule = oracle_schedule
        self.core_fallback = core_fallback
        self.core_product_limit = core_product_limit
        self._config = {
            "k": k, "girth": girth, "mode": mode, "oracle": oracle,
            "lookahead": lookahead, "lookahead_limit": lookahead_limit,
            "oracle_strategy": oracle_strategy, "oracle_schedule": oracle_schedule,
            "core_fallback": core_fallback, "core_product_limit": core_product_limit,
        }
        self._counters = dict.fromkeys(_COUNTERS, 0)
        supplied = _checked_rules(rules)
        if snapshot is None:
            admitted = supplied
        else:
            self._validate_snapshot_header(snapshot)
            saved_rules = snapshot["rules"]
            if not isinstance(saved_rules, list):
                raise ValueError("snapshot rules must be a list")
            admitted = _checked_rules(saved_rules)
            if len(admitted) != len(saved_rules):
                raise ValueError("snapshot rules must be distinct")
            if supplied and supplied.keys() != admitted.keys():
                raise ValueError("supplied rules do not match snapshot rules")
        self._rule_map = admitted
        self.rules = [admitted[rule_id] for rule_id in sorted(admitted)]
        self.graph = Graph(k)
        self._state = (
            ConstraintState(self.graph, girth=girth, rules=self.rules, incremental=True)
            if mode == "incremental"
            else None
        )
        self._stack = [_Frame(self.graph.choices())]
        if not self._stack[0].choices or self.graph.complete:
            raise ValueError("the canonical root must be a nonterminal graph")
        if self._state is not None and self._state.initial_violation is not None:
            raise ValueError("the canonical root unexpectedly violates a constraint")
        if snapshot is not None:
            self._restore(snapshot)

    @property
    def exhausted(self) -> bool:
        """Whether every frame, including its final exit, has been processed."""
        return not self._stack

    def _validate_snapshot_header(self, snapshot: dict[str, Any]) -> None:
        if not isinstance(snapshot, dict) or set(snapshot) != {
            "schema",
            "config",
            "config_sha256",
            "rules",
            "stack",
            "counters",
            "exhausted",
        }:
            raise ValueError("invalid engine snapshot fields")
        if snapshot["schema"] != _SCHEMA:
            raise ValueError("unsupported engine snapshot schema")
        if (
            not isinstance(snapshot["config"], dict)
            or fingerprint(snapshot["config"]) != fingerprint(self._config)
        ):
            raise ValueError("snapshot configuration does not match the engine")
        if snapshot["config_sha256"] != fingerprint(self._config):
            raise ValueError("invalid snapshot configuration fingerprint")
        if type(snapshot["exhausted"]) is not bool:
            raise ValueError("snapshot exhausted must be a boolean")

    def _restore(self, snapshot: dict[str, Any]) -> None:
        counters = snapshot["counters"]
        if not isinstance(counters, dict) or set(counters) != set(_COUNTERS):
            raise ValueError("invalid snapshot counters")
        for key in _COUNTERS:
            _integer(counters[key], f"snapshot counter {key}")
        if counters["work"] != counters["edge_trials"] + counters["backtracks"]:
            raise ValueError("snapshot work counters are inconsistent")
        if counters["unresolved"] > counters["complete_graphs"]:
            raise ValueError("snapshot unresolved counter exceeds complete graphs")
        if counters["complete_graphs"] > counters["edge_trials"]:
            raise ValueError("snapshot complete graph counter exceeds edge trials")
        if counters["core_cuts"] > counters["core_calls"]:
            raise ValueError("snapshot core cut counter exceeds core calls")
        if counters["core_calls"] > counters["complete_graphs"]:
            raise ValueError("snapshot core call counter exceeds complete graphs")
        frames = snapshot["stack"]
        if not isinstance(frames, list):
            raise ValueError("snapshot stack must be a list")
        if snapshot["exhausted"] != (not frames):
            raise ValueError("snapshot exhausted flag does not match the stack")
        self._stack = []
        for depth, saved in enumerate(frames):
            if not isinstance(saved, dict) or set(saved) != {"next_choice"}:
                raise ValueError("invalid snapshot frame")
            next_choice = _integer(saved["next_choice"], "snapshot next choice")
            if depth:
                parent = self._stack[-1]
                if parent.next_choice == 0:
                    raise ValueError("snapshot child has no selected parent choice")
                edge = self.graph.push(parent.choices[parent.next_choice - 1])
                if self._state is not None:
                    # Reconstruction is not search. Rules may have been learned
                    # after a historical edge was originally inserted.
                    self._state.push(edge)
                if self.graph.complete:
                    raise ValueError("a complete graph cannot have an active frame")
            choices = self.graph.choices()
            if not choices or next_choice > len(choices):
                raise ValueError("snapshot frame has an inadmissible next choice")
            self._stack.append(_Frame(choices, next_choice))
        self._counters = counters.copy()

    def _events(self) -> dict[str, Any]:
        return {
            "terminals": [],
            "candidates": [],
            "learned_rules": [],
            "superseded_prefixes": [],
        }

    def _finish_events(self, events: dict[str, Any]) -> dict[str, Any]:
        events["counters"] = self._counters.copy()
        events["exhausted"] = self.exhausted
        return events

    def _address(self) -> list[int]:
        return [frame.next_choice - 1 for frame in self._stack[:-1]]

    def _admit_certificate(self, certificate: dict[str, Any]) -> tuple[dict[str, Any], int]:
        frozen = deepcopy(certificate)
        # A local cut depends on at most one algebraic rule. Replaying the
        # entire learned library here makes each elementary cut grow with
        # unrelated proofs. The referenced proof is still checked from scratch.
        dependencies = ()
        if type(frozen) is dict and frozen.get("kind") == "relator_clause":
            rule_id = frozen.get("rule_id")
            if isinstance(rule_id, str) and rule_id in self._rule_map:
                dependencies = (self._rule_map[rule_id],)
        core = verify_rejection(
            self.graph.dump(), frozen, girth=self.girth, rules=dependencies
        )
        if not core:
            raise ValueError("a rejection must depend on at least one physical edge")
        try:
            depth = max(self.graph.edge_depth[tuple(edge)] for edge in core)
        except (KeyError, TypeError) as exc:
            raise ValueError("rejection core contains a nonexistent physical edge") from exc
        return frozen, depth

    def _undo_edge(self) -> None:
        if self._state is not None:
            self._state.pop()
        self.graph.pop()

    def _unwind_edge(self) -> None:
        depth = len(self.graph.edges)
        if len(self._stack) == depth + 1:
            self._stack.pop()
        elif len(self._stack) != depth:
            raise ValueError("inconsistent DFS stack during rejection rollback")
        self._undo_edge()

    def _record_rejection(
        self,
        address: list[int],
        certificate: dict[str, Any],
        events: dict[str, Any],
        *,
        backjump: bool = True,
    ) -> None:
        frozen, depth = self._admit_certificate(certificate)
        if len(address) != len(self.graph.edges) or depth > len(address):
            raise ValueError("rejection address does not match the active graph")
        original_depth = len(address)
        active_frame = len(self._stack) == original_depth + 1
        if not backjump:
            depth = original_depth
        prefix = address[:depth]
        while len(self.graph.edges) > depth:
            self._unwind_edge()
        if depth < original_depth:
            # Recheck at the actual cut prefix, not merely at its descendant.
            frozen, _ = self._admit_certificate(frozen)

        def covered(other: list[int]) -> bool:
            return len(other) >= depth and other[:depth] == prefix

        if depth < original_depth or active_frame:
            # In DFS order the descendants of the active prefix are a suffix.
            # Removing that suffix is linear in removed records, not in every
            # terminal already emitted by this quantum.
            while events["terminals"] and covered(events["terminals"][-1]["address"]):
                events["terminals"].pop()
            while events["candidates"] and covered(events["candidates"][-1]["address"]):
                events["candidates"].pop()
            while events["superseded_prefixes"] and covered(
                events["superseded_prefixes"][-1]
            ):
                events["superseded_prefixes"].pop()
            events["superseded_prefixes"].append(prefix.copy())
        events["terminals"].append({"address": prefix, "certificate": frozen})
        self._counters["prunes"] += 1
        self._unwind_edge()

    def _clause_certificate(
        self, rules: Iterable[dict[str, Any]]
    ) -> dict[str, Any] | None:
        """Find concrete occurrences; implication alone never cuts a graph."""
        for rule in rules:
            occurrences = []
            for premise, word in enumerate(rule["premises"]):
                for start in range(len(self.graph.types)):
                    vertices = self.graph.walk(start, word)
                    if vertices is not None and vertices[0] == vertices[-1]:
                        occurrences.append({"premise": premise, "vertices": vertices})
                        break
                else:
                    break
            if len(occurrences) == len(rule["premises"]):
                return {
                    "kind": "relator_clause",
                    "rule_id": verify_rule(rule),
                    "occurrences": occurrences,
                }
        return None

    def _admit_rules(
        self, incoming: Iterable[dict[str, Any]], events: dict[str, Any]
    ) -> dict[str, Any] | None:
        checked = _checked_rules(incoming)
        new_ids = sorted(checked.keys() - self._rule_map.keys())
        if not new_ids:
            return None
        new_rules = [checked[rule_id] for rule_id in new_ids]
        self._rule_map.update((rule_id, checked[rule_id]) for rule_id in new_ids)
        self.rules = [self._rule_map[rule_id] for rule_id in sorted(self._rule_map)]
        self._counters["learned_rules"] += len(new_rules)
        events["learned_rules"].extend(new_rules)
        return (
            self._state.refresh_rules(self.rules)
            if self._state is not None
            else self._clause_certificate(new_rules)
        )

    def add_rules(self, rules: Iterable[dict[str, Any]]) -> dict[str, Any]:
        """Admit global clauses atomically with respect to proof validation.

        A rejecting ancestor replaces its entire subtree. Callers must remove
        covered terminal records and mark covered candidates rejected before
        inserting the returned replacement terminal. Admissions do not consume
        ``advance`` work units.
        """
        events = self._events()
        certificate = self._admit_rules(rules, events)
        if certificate is not None:
            self._record_rejection(self._address(), certificate, events)
        return self._finish_events(events)

    def _learn_consequences(self, events: dict[str, Any]) -> dict[str, Any] | None:
        # The oracle is bounded and not trusted: invalid proofs are discarded.
        self._counters["oracle_calls"] += 1
        proposed = discover(
            self.graph, max_relators=24, max_steps=1000,
            strategy=self.oracle_strategy,
        )
        valid = []
        for rule in proposed:
            try:
                verify_rule(rule)
            except ValueError:
                continue
            valid.append(rule)
        return self._admit_rules(valid, events)

    def advance(self, steps: int) -> dict[str, Any]:
        """Execute at most ``steps`` edge-trial / exhausted-frame-exit units.

        ``complete_graphs`` counts edge trials that reach a complete graph,
        before rejection.  ``unresolved`` is cumulative emitted leaves, not
        the number of candidates still unresolved after external rule imports.
        A final frame exit may remain even when ``frontier()`` is empty.
        """
        _integer(steps, "steps")
        events = self._events()
        for _ in range(steps):
            if not self._stack:
                break
            self._counters["work"] += 1
            frame = self._stack[-1]
            if frame.next_choice == len(frame.choices):
                self._stack.pop()
                if self._stack:
                    self._undo_edge()
                self._counters["backtracks"] += 1
                continue
            choice_index = frame.next_choice
            address = self._address() + [choice_index]
            frame.next_choice += 1
            choice = frame.choices[choice_index]
            edge = self.graph.push(choice)
            self._counters["edge_trials"] += 1
            complete = self.graph.complete
            if complete:
                self._counters["complete_graphs"] += 1
            certificate = self._state.push(edge) if self._state is not None else None
            if complete and self.mode == "leaf":
                certificate = check_full(self.graph, girth=self.girth, rules=self.rules)
            if certificate is None and self.lookahead != "off":
                certificate = find_obstruction(
                    self.graph, self.girth, mode=self.lookahead,
                    max_ports=self.lookahead_limit, stats=self._counters,
                )
            if certificate is not None:
                self._record_rejection(
                    address, certificate, events, backjump=self.mode == "incremental"
                )
                continue
            cycle_oracle = (
                self.oracle and self.oracle_schedule == "cycles"
                and choice >= 0
                and len(self.graph.edges) - len(self.graph.types) + 1 >= 2
            )
            if cycle_oracle:
                # Canonical growth is connected. Only an old-to-old edge adds
                # a cycle; a new vertex cannot contribute a new relator.
                learned_certificate = self._learn_consequences(events)
                if learned_certificate is not None:
                    self._record_rejection(address, learned_certificate, events)
                    continue
            if complete:
                learned_certificate = (
                    self._learn_consequences(events)
                    if self.oracle and self.oracle_schedule == "leaf" else None
                )
                if learned_certificate is not None:
                    self._record_rejection(address, learned_certificate, events)
                    continue
                if self.core_fallback:
                    self._counters["core_calls"] += 1
                    core_certificate = propose_exclusion(
                        self.graph.adj, max_product_states=self.core_product_limit
                    )
                    if core_certificate is not None:
                        self._record_rejection(address, core_certificate, events)
                        self._counters["core_cuts"] += 1
                        continue
                dumped = self.graph.dump()
                events["candidates"].append({"address": address, "graph": dumped})
                events["terminals"].append(
                    {
                        "address": address,
                        "certificate": {
                            "kind": "unresolved",
                            "graph_sha256": fingerprint(dumped),
                        },
                    }
                )
                self._counters["unresolved"] += 1
                self._undo_edge()
                continue
            choices = self.graph.choices()
            if not choices:
                events["terminals"].append(
                    {"address": address, "certificate": {"kind": "deadend"}}
                )
                self._undo_edge()
            else:
                self._stack.append(_Frame(choices))
        return self._finish_events(events)

    def snapshot(self) -> dict[str, Any]:
        """Return JSON-compatible state, without consuming search work."""
        return {
            "schema": _SCHEMA,
            "config": self._config.copy(),
            "config_sha256": fingerprint(self._config),
            "rules": deepcopy(self.rules),
            "stack": [{"next_choice": frame.next_choice} for frame in self._stack],
            "counters": self._counters.copy(),
            "exhausted": self.exhausted,
        }

    def frontier(self) -> list[list[int]]:
        """Return a prefix-free cover of the wholly unexplored subtrees."""
        groups: list[list[list[int]]] = []
        prefix: list[int] = []
        for depth, frame in enumerate(self._stack):
            if frame.next_choice == 0:
                groups.append([prefix.copy()])
            else:
                groups.append(
                    [
                        prefix + [choice]
                        for choice in range(frame.next_choice, len(frame.choices))
                    ]
                )
            if depth + 1 < len(self._stack):
                prefix.append(frame.next_choice - 1)
        return [address for group in reversed(groups) for address in group]
