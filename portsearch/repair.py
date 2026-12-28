"""Bounded completions of one connected fixed-inventory partial graph.

Addresses are relative to the supplied fixed graph, not to canonical growth
from a single root. Complete candidates remain unresolved group-theoretically.
"""

from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass
from typing import Any, Iterable

from .constraints import ConstraintState
from .hall import find_obstruction
from .model import Graph
from .verify import verify_rejection, verify_repair_coverage
from .words import fingerprint


_COUNTERS = (
    "work",
    "edge_trials",
    "prunes",
    "complete_graphs",
    "unresolved",
    "backtracks",
    "lookahead_calls",
    "lookahead_labels",
    "lookahead_pairs",
    "lookahead_cuts",
)


@dataclass(slots=True)
class _Frame:
    choices: list[int]
    next_choice: int = 0


def search_repairs(
    initial: dict[str, Any],
    girth: int = 1,
    rules: Iterable[dict[str, Any]] = (),
    lookahead: str = "off",
    max_work: int = 10000,
    lookahead_limit: int = 64,
    connectivity: str = "connected",
) -> dict[str, Any]:
    """Return checked completion-tree evidence without changing fixed edges.

    One work unit is an edge trial or an exhausted-frame exit. Initial local
    and Hall preflight checks are outside that budget: an already excluded or
    complete initial graph can finish even when ``max_work`` is zero. Otherwise
    a zero budget preserves the unexplored root frontier ``[[]]``.
    """
    if lookahead not in ("off", "empty", "hall"):
        raise ValueError("Lookahead must be 'off', 'empty', or 'hall'")
    if type(girth) is not int or girth < 1:
        raise ValueError("Girth must be a positive integer")
    if type(max_work) is not int or max_work < 0:
        raise ValueError("max_work must be a nonnegative integer")
    if type(lookahead_limit) is not int or lookahead_limit < 1:
        raise ValueError("lookahead_limit must be a positive integer")
    try:
        rule_list = list(rules)
    except TypeError as exc:
        raise ValueError("Rules must be iterable") from exc

    # This also independently validates the complete inventory, connectedness,
    # physical ports, fixed graph, and supplied proof rules before any search.
    initial_audit = verify_repair_coverage(initial, girth, [], [[]], rule_list, connectivity=connectivity)
    graph = Graph(initial.get("k"), types=initial["types"],
                  inventory=initial.get("inventory"))
    for edge in initial["edges"]:
        graph.add_edge(*edge)
    initial_dump = graph.dump()
    state = ConstraintState(graph, girth=girth, rules=rule_list)
    counters = dict.fromkeys(_COUNTERS, 0)
    terminals: list[dict[str, Any]] = []
    candidates: list[dict[str, Any]] = []

    def reject(address: list[int], certificate: dict[str, Any]) -> None:
        frozen = deepcopy(certificate)
        verify_rejection(graph.dump(), frozen, girth=girth, rules=rule_list)
        terminals.append({"address": address, "certificate": frozen})
        counters["prunes"] += 1

    def save_candidate(address: list[int]) -> None:
        dumped = graph.dump()
        candidates.append({"address": address, "graph": dumped})
        terminals.append({
            "address": address,
            "certificate": {
                "kind": "unresolved",
                "graph_sha256": fingerprint(dumped),
            },
        })
        counters["unresolved"] += 1

    certificate = state.initial_violation
    if certificate is None and lookahead != "off":
        certificate = find_obstruction(
            graph, girth, mode=lookahead, max_ports=lookahead_limit, stats=counters
        )
    stack = []
    if graph.complete:
        counters["complete_graphs"] += 1
    if certificate is not None:
        reject([], certificate)
    elif graph.complete:
        save_candidate([])
    else:
        stack.append(_Frame(graph.choices()))

    for _ in range(max_work):
        if not stack:
            break
        counters["work"] += 1
        frame = stack[-1]
        if frame.next_choice == len(frame.choices):
            stack.pop()
            counters["backtracks"] += 1
            if stack:
                state.pop()
                graph.pop()
            continue
        index = frame.next_choice
        frame.next_choice += 1
        address = [parent.next_choice - 1 for parent in stack[:-1]] + [index]
        edge = graph.push(frame.choices[index])
        counters["edge_trials"] += 1
        complete = graph.complete
        if complete:
            counters["complete_graphs"] += 1
        certificate = state.push(edge)
        if certificate is None and lookahead != "off":
            certificate = find_obstruction(
                graph, girth, mode=lookahead,
                max_ports=lookahead_limit, stats=counters,
            )
        if certificate is not None:
            reject(address, certificate)
        elif complete:
            save_candidate(address)
        else:
            stack.append(_Frame(graph.choices()))
            continue
        state.pop()
        graph.pop()

    frontier = []
    prefix: list[int] = []
    for depth, frame in enumerate(stack):
        if frame.next_choice == 0:
            frontier.append(prefix.copy())
        else:
            frontier.extend(
                prefix + [index]
                for index in range(frame.next_choice, len(frame.choices))
            )
        if depth + 1 < len(stack):
            prefix.append(frame.next_choice - 1)
    audit = (
        initial_audit
        if not terminals and frontier == [[]]
        else verify_repair_coverage(
            initial_dump, girth, terminals, frontier, rules=rule_list, connectivity=connectivity
        )
    )
    return {
        "schema": "portsearch-repairs-v1" if connectivity == "connected" else "portsearch-repairs-v2",
        **({"connectivity": "any"} if connectivity == "any" else {}),
        "initial": initial_dump,
        "girth": girth,
        "rules": deepcopy(rule_list),
        "lookahead": lookahead,
        "lookahead_limit": lookahead_limit,
        "max_work": max_work,
        "terminals": terminals,
        "frontier": frontier,
        "candidates": candidates,
        "counters": counters,
        "exhausted": not frontier,
        "audit": audit,
    }
