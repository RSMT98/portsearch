import copy
import itertools
import random
import unittest

from portsearch.hall import find_obstruction
from portsearch.model import Graph, INV, POS, TYPES
from portsearch.verify import verify_rejection


FROZEN_TAIL = (
    1, 0, 3, 1, 3, 3, 4, 1, 1, 4, 0, 2, 3, 5, 0, 3, 2, 1,
    2, 4, 6, 6, 3, 2, 2, 0, 0, 5, 4, 3, 3, 0, 3, 5, 0, 4,
    3, 6, 0, 4, 0, 2, 0, 1, 2, 4, 2, 1, 3, 0, 1, 0, 1, 0,
)
NONTRIVIAL_PREFIX = (
    1, 0, 3, 1, 3, 3, 4, 1, 1, 4, 3, 2, 2, 1, 4, 0, 2, 3,
    1, 3, 1, 1, 2, 0, 2, 1,
)


def grow(k, prefix):
    graph = Graph(k)
    for index in prefix:
        graph.push(graph.choices()[index])
    return graph


def nontrivial_graph():
    original = grow(3, NONTRIVIAL_PREFIX)
    graph = Graph(3, types=original.types)
    for edge in original.edges:
        # Expose a distant w target to remove the original unrelated empty row;
        # this edge is irrelevant to the z Hall set {14,17} -> {12}.
        if edge != (6, 9, 20):
            graph.add_edge(*edge)
    return graph


def remaining_pair(path=False, parallel=False):
    graph = Graph(1, types=range(7))
    graph.add_edge(1, 1, 2)
    graph.add_edge(1, 5, 3)
    if path:
        graph.add_edge(0, 3, 0)
        graph.add_edge(2, 0, 6)
    elif parallel:
        graph.add_edge(2, 3, 6)
    return graph


def brute_relaxations(graph, girth):
    """Use all-pairs Floyd distances and permutation enumeration, not matching."""
    size = len(graph.types)
    distance = [[size + 1] * size for _ in range(size)]
    for vertex in range(size):
        distance[vertex][vertex] = 0
    for _, source, target in graph.edges:
        if source != target:
            distance[source][target] = distance[target][source] = 1
    for middle in range(size):
        for source in range(size):
            for target in range(size):
                distance[source][target] = min(
                    distance[source][target],
                    distance[source][middle] + distance[middle][target],
                )
    hall_failed, empty_failed = set(), set()
    for label in POS:
        sources = [
            vertex
            for vertex, typ in enumerate(graph.types)
            if label in TYPES[typ] and graph.adj[vertex][label] == -1
        ]
        targets = [
            vertex
            for vertex, typ in enumerate(graph.types)
            if INV[label] in TYPES[typ] and graph.adj[vertex][INV[label]] == -1
        ]
        allowed = {
            (source, target)
            for source in sources
            for target in targets
            if girth == 1 or distance[source][target] + 1 >= girth
        }
        if not any(
            all(pair in allowed for pair in zip(sources, permutation))
            for permutation in itertools.permutations(targets)
        ):
            hall_failed.add(label)
        if any(not any((source, target) in allowed for target in targets) for source in sources):
            empty_failed.add(label)
        if any(not any((source, target) in allowed for source in sources) for target in targets):
            empty_failed.add(label)
    return hall_failed, empty_failed


class HallTests(unittest.TestCase):
    def test_frozen_six_edge_tail_has_a_checked_empty_port(self):
        graph = grow(5, FROZEN_TAIL)
        before = graph.dump()
        certificate = {
            "kind": "hall", "label": 6, "sources": [34], "neighbors": []
        }
        for mode in ("empty", "hall"):
            self.assertEqual(find_obstruction(graph, 4, mode=mode), certificate)
            self.assertEqual(
                verify_rejection(graph.dump(), certificate, girth=4),
                sorted(graph.edges),
            )
        self.assertEqual(graph.dump(), before)

    def test_general_hall_detects_a_deficiency_without_empty_rows_or_columns(self):
        certificate = {
            "kind": "hall", "label": 2, "sources": [14, 17], "neighbors": [12]
        }
        original = grow(3, NONTRIVIAL_PREFIX)
        verify_rejection(original.dump(), certificate, girth=5)
        graph = nontrivial_graph()
        before = graph.dump()
        self.assertIsNone(find_obstruction(graph, 5, mode="empty"))
        self.assertEqual(find_obstruction(graph, 5), certificate)
        self.assertEqual(
            verify_rejection(graph.dump(), certificate, girth=5),
            sorted(graph.edges),
        )
        self.assertEqual(graph.dump(), before)

    def test_empty_policy_detects_a_zero_column_without_a_zero_row(self):
        graph = grow(1, (0, 1, 0, 1, 0, 0, 0, 0, 0))
        certificate = {
            "kind": "hall", "label": 6, "sources": [4, 6], "neighbors": [5]
        }
        self.assertEqual(find_obstruction(graph, 3, mode="empty"), certificate)
        verify_rejection(graph.dump(), certificate, girth=3)

    def test_threshold_can_decline_a_genuine_hall_failure(self):
        graph = nontrivial_graph()
        self.assertIsNone(find_obstruction(graph, 5, max_ports=2))
        certificate = find_obstruction(graph, 5, max_ports=3)
        self.assertEqual(certificate["sources"], [14, 17])
        verify_rejection(graph.dump(), certificate, girth=5)

    def test_inventory_and_complete_graphs_are_not_lookahead_states(self):
        graph = Graph(1, types=(0, 4))
        graph.add_edge(2, 0, 1)
        stats = {}
        self.assertIsNone(find_obstruction(graph, 10, stats=stats))
        self.assertEqual(stats, {})
        with self.assertRaises(ValueError):
            verify_rejection(
                graph.dump(),
                {"kind": "hall", "label": 2, "sources": [1], "neighbors": []},
                girth=10,
            )
        complete = Graph(1, types=range(7))
        for label in POS:
            sources = [v for v, typ in enumerate(complete.types) if label in TYPES[typ]]
            targets = [v for v, typ in enumerate(complete.types) if INV[label] in TYPES[typ]]
            for source, target in zip(sources, targets):
                complete.add_edge(label, source, target)
        self.assertIsNone(find_obstruction(complete, 5, stats=stats))
        self.assertEqual(stats, {})

    def test_disconnected_empty_graph_has_matchings_including_girth_two(self):
        graph = Graph(1, types=range(7))
        for girth in (2, 3, 5, 100):
            for mode in ("empty", "hall"):
                self.assertIsNone(find_obstruction(graph, girth, mode=mode))

    def test_loops_and_parallel_edges_obey_the_declared_girth(self):
        loop = Graph(1, types=range(7))
        loop.add_edge(1, 1, 2)
        loop.add_edge(1, 5, 6)
        self.assertIsNone(find_obstruction(loop, 1, max_ports=1))
        certificate = find_obstruction(loop, 2, max_ports=1)
        self.assertEqual(certificate, {
            "kind": "hall", "label": 1, "sources": [3], "neighbors": []
        })
        verify_rejection(loop.dump(), certificate, girth=2)
        with self.assertRaises(ValueError):
            verify_rejection(loop.dump(), certificate, girth=1)

        parallel = remaining_pair(parallel=True)
        self.assertIsNone(find_obstruction(parallel, 2, max_ports=1))
        certificate = find_obstruction(parallel, 3, max_ports=1)
        self.assertEqual(certificate["sources"], [3])
        self.assertEqual(certificate["neighbors"], [])
        verify_rejection(parallel.dump(), certificate, girth=3)

    def test_path_length_boundary_and_same_depth_sibling_do_not_reuse_distances(self):
        graph = remaining_pair(path=True)
        self.assertIsNone(find_obstruction(graph, 3, max_ports=1))
        certificate = find_obstruction(graph, 4, max_ports=1)
        self.assertEqual(certificate["sources"], [3])
        verify_rejection(graph.dump(), certificate, girth=4)
        graph.pop()
        self.assertIsNone(find_obstruction(graph, 4, max_ports=1))
        graph.add_edge(2, 0, 1)
        self.assertIsNone(find_obstruction(graph, 4, max_ports=1))

    def test_stats_accumulate_allowed_pairs_and_skip_ineligible_calls(self):
        stats = {
            "lookahead_calls": 4,
            "lookahead_labels": 5,
            "lookahead_pairs": 7,
            "lookahead_cuts": 9,
        }
        graph = Graph(1, types=range(7))
        self.assertIsNone(find_obstruction(graph, 2, mode="empty", stats=stats))
        self.assertEqual(stats, {
            "lookahead_calls": 5,
            "lookahead_labels": 9,
            "lookahead_pairs": 39,
            "lookahead_cuts": 9,
        })
        tail = grow(5, FROZEN_TAIL)
        find_obstruction(tail, 4, max_ports=1, stats=stats)
        self.assertEqual(stats, {
            "lookahead_calls": 6,
            "lookahead_labels": 10,
            "lookahead_pairs": 39,
            "lookahead_cuts": 10,
        })
        find_obstruction(tail, 1, stats=stats)
        self.assertEqual(stats["lookahead_calls"], 6)

    def test_malformed_and_underapproximated_certificates_fail_closed(self):
        graph = nontrivial_graph()
        certificate = {
            "kind": "hall", "label": 2, "sources": [14, 17], "neighbors": [12]
        }
        changes = (
            {"label": 5},
            {"label": True},
            {"sources": []},
            {"sources": [17, 14]},
            {"sources": [14, 14]},
            {"sources": [True]},
            {"sources": [-1]},
            {"sources": [21]},
            {"sources": [0]},
            {"sources": [2]},
            {"sources": [14]},
            {"neighbors": []},
            {"neighbors": [True]},
            {"neighbors": [12, 12]},
            {"neighbors": [17, 12]},
            {"neighbors": [1]},
            {"neighbors": [0]},
            {"girth": 5},
        )
        for change in changes:
            bad = copy.deepcopy(certificate)
            bad.update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                verify_rejection(graph.dump(), bad, girth=5)
        missing = dict(certificate)
        del missing["neighbors"]
        with self.assertRaises(ValueError):
            verify_rejection(graph.dump(), missing, girth=5)

    def test_invalid_options_raise_before_declining_the_graph(self):
        graph = Graph(1)
        for options in (
            {"girth": 0},
            {"girth": True},
            {"girth": 2.0},
            {"girth": 2, "mode": "off"},
            {"girth": 2, "mode": []},
            {"girth": 2, "max_ports": 0},
            {"girth": 2, "max_ports": True},
            {"girth": 2, "max_ports": 1.0},
        ):
            with self.subTest(options=options), self.assertRaises(ValueError):
                find_obstruction(graph, **options)

    def test_small_random_relaxations_agree_with_brute_permutations(self):
        rng = random.Random(9137)
        for case in range(50):
            graph = Graph(1, types=range(7))
            for label in POS:
                sources = [v for v, typ in enumerate(graph.types) if label in TYPES[typ]]
                targets = [v for v, typ in enumerate(graph.types) if INV[label] in TYPES[typ]]
                rng.shuffle(sources)
                rng.shuffle(targets)
                for source, target in list(zip(sources, targets))[:rng.randrange(4)]:
                    graph.add_edge(label, source, target)
            before = graph.dump()
            for girth in range(1, 6):
                hall_failed, empty_failed = brute_relaxations(graph, girth)
                for mode, failed in (("hall", hall_failed), ("empty", empty_failed)):
                    with self.subTest(case=case, girth=girth, mode=mode):
                        certificate = find_obstruction(graph, girth, mode=mode)
                        self.assertEqual(certificate is not None, bool(failed))
                        if certificate is not None:
                            self.assertIn(certificate["label"], failed)
                            self.assertEqual(
                                verify_rejection(graph.dump(), certificate, girth=girth),
                                sorted(graph.edges),
                            )
                self.assertEqual(graph.dump(), before)


if __name__ == "__main__":
    unittest.main()
