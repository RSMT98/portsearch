"""Marked presentation changes, not physical matching cuts or TF proofs."""

import copy
from itertools import product
import json
from math import gcd
import random
import unittest

from portsearch.cycle_reduction import reduce_cycles
from portsearch.cycle_verify import verify_cycle_reduction
from portsearch.model import Graph, INV, POS, TYPES


def _powers(*lengths):
    n = sum(lengths)
    graph = Graph(None, [1] * n, inventory=[n] * 7)
    base = 0
    for length in lengths:
        for i in range(length):
            graph.add_edge(0, base + i, base + (i + 1) % length)
        base += length
    return graph.dump()


def _parallel(copies):
    # Each component reads xY. Include one isolated vertex as well.
    return {"k": copies, "types": [3, 2] * copies + [0],
            "edges": [[a, v, v + 1] for v in range(0, 2*copies, 2) for a in (0, 1)]}


def _colored(k):
    """Complete B graphs with a known nonzero marking in C5."""
    rng = random.Random(6300 + k)
    graph = Graph(k, types=[t for t in range(7) for _ in range(k)])
    for letter in POS:
        for c in range(5):
            sources = [v for v, t in enumerate(graph.types) if letter in TYPES[t] and v % 5 == c]
            targets = [v for v, t in enumerate(graph.types)
                       if INV[letter] in TYPES[t] and v % 5 == (c + 1) % 5]
            rng.shuffle(targets)
            for u, v in zip(sources, targets, strict=True):
                graph.add_edge(letter, u, v)
    return graph.dump()


def _marks(n, edges):
    """Test every homomorphism to C5 by potentials on a spanning forest."""
    adj = [[] for _ in range(n)]
    for a, u, v in edges:
        adj[u].append((v, POS.index(a), 1))
        adj[v].append((u, POS.index(a), -1))

    def compatible(values):
        potential = [None] * n
        for root in range(n):
            if potential[root] is not None:
                continue
            potential[root] = 0
            queue = [root]
            for u in queue:
                for v, a, sign in adj[u]:
                    value = (potential[u] + sign * values[a]) % 5
                    if potential[v] is None:
                        potential[v] = value
                        queue.append(v)
                    elif potential[v] != value:
                        return False
        return True

    return {m for m in product(range(5), repeat=4) if compatible(m)}


class CycleReductionTests(unittest.TestCase):
    def checked(self, source, **kwargs):
        original = copy.deepcopy(source)
        packet = json.loads(json.dumps(reduce_cycles(source, **kwargs)))
        report = verify_cycle_reduction(source, packet)
        self.assertEqual(source, original)
        self.assertTrue(report["immersed"])
        self.assertEqual(report["group_status"], "UNKNOWN")
        return packet, report

    def test_equal_closed_lifts_across_shuffled_components_and_parallel_edges(self):
        rng = random.Random(6301)
        for copies in (1, 3, 5):
            source = _parallel(copies)
            permutation = list(range(len(source["types"])))
            rng.shuffle(permutation)
            for i, t in enumerate(source["types"].copy()):
                source["types"][permutation[i]] = t
            source["edges"] = [[INV[a], permutation[v], permutation[u]] if i % 2
                               else [a, permutation[u], permutation[v]]
                               for i, (a, u, v) in enumerate(source["edges"])]
            rng.shuffle(source["edges"])
            packet, result = self.checked(source)
            self.assertEqual(result["equal_cycle_deletions"], copies - 1)
            self.assertEqual(result["leaf_deletions"], copies - 1)
            self.assertEqual(packet["vertex_map"], list(range(2*copies + 1)))
            x, y = packet["reduced_graph"]["edges"]
            self.assertEqual((x[0], y[0]), (0, 1))
            self.assertEqual(x[1:], y[1:])

    def test_one_power_never_licenses_extracting_its_root(self):
        for exponent in (2, 3, 12, 31):
            graph = _powers(exponent)
            packet, result = self.checked(graph)
            self.assertEqual(packet["steps"], [])
            self.assertEqual(result["remaining_edges"], exponent)
        graph = _powers(2)
        packet = reduce_cycles(graph)
        packet["producer"] = None  # External literal witness, no search telemetry.
        packet["steps"] = [{"kind": "equal_closed_lifts", "word": [4, 4],
                            "starts": [0, 1], "remove_edge": [0, 0, 1]}]
        packet["reduced_graph"]["edges"].pop(0)
        with self.assertRaisesRegex(ValueError, "crossing"):
            verify_cycle_reduction(graph, packet)  # The second lift also uses the edge.
        packet["steps"][0] = {"kind": "leaf", "vertex": 0, "remove_edge": [0, 0, 1]}
        with self.assertRaises(ValueError):
            verify_cycle_reduction(graph, packet)

    def test_ordinary_cross_component_witness_closes_the_entire_fold_queue(self):
        graph = _powers(1, 257)
        packet, result = self.checked(graph, max_steps=1)
        self.assertEqual(result["ordinary_folds"], 1)
        self.assertEqual(result["producer_status"], "step_budget")
        self.assertEqual(packet["vertex_map"], [0] + [1]*257)
        self.assertEqual(packet["reduced_graph"]["edges"], [[0, 0, 0], [0, 1, 1]])
        for field, value in (("kind", "tf_root"), ("open_end", 1), ("closed_start", 3),
                             ("word", [True]), ("open_start", -1), ("allow_TF_roots", True)):
            bad = copy.deepcopy(packet)
            bad["steps"][0][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                verify_cycle_reduction(graph, bad)
        packet["vertex_map"][1] = 0
        with self.assertRaises(ValueError):
            verify_cycle_reduction(graph, packet)

    def test_two_relators_reduce_to_their_gcd_not_to_a_root(self):
        for lengths in ((6, 10), (12, 18, 30), (8, 3), (2, 2), (1, 1)):
            packet, report = self.checked(_powers(*lengths))
            self.assertEqual(report["remaining_edges"], gcd(*lengths))
            self.assertEqual(report["equal_cycle_deletions"], len(lengths) - 1)
            edges = packet["reduced_graph"]["edges"]
            self.assertEqual({e[1] for e in edges}, {e[2] for e in edges})

    def test_proof_and_scope_mutations_fail_closed(self):
        graph = _parallel(3)
        packet, _ = self.checked(graph)
        first = packet["steps"][0]
        for field, value in (("word", first["word"]*2), ("word", first["word"][:1]),
                             ("word", []), ("starts", [first["starts"][0]]*2),
                             ("starts", [-1, 0]), ("remove_edge", [0, False, 1]),
                             ("kind", "tf_root"), ("assumptions", ["TF"])):
            bad = copy.deepcopy(packet)
            bad["steps"][0][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                verify_cycle_reduction(graph, bad)
        for path, key, value in (((), "schema", "portsearch-cycle-reduction-v2"),
                                 ((), "source_sha256", "0" * 64),
                                 ((), "steps", [first, *packet["steps"]]),
                                 (("steps", 1), "vertex", 6),
                                 (("vertex_map",), 0, False),
                                 (("reduced_graph",), "vertices", 6),
                                 (("reduced_graph",), "edges", []),
                                 (("reduced_graph", "edges", 0), 0, False),
                                 (("producer",), "status", "irreducible"),
                                 (("producer",), "pair_budget", -1)):
            bad = copy.deepcopy(packet)
            slot = bad
            for name in path:
                slot = slot[name]
            slot[key] = value
            with self.subTest(path=path, key=key), self.assertRaises(ValueError):
                verify_cycle_reduction(graph, bad)
        with self.assertRaises(ValueError):
            verify_cycle_reduction({**graph, "k": 5}, packet)

    def test_zero_and_partial_budgets_leave_replayable_prefixes(self):
        graph = _parallel(3)
        for limit in (False, 1.5, -1):
            for name in ("max_steps", "pair_budget"):
                with self.assertRaises(ValueError):
                    reduce_cycles(graph, **{name: limit})
        for limit in (0, 1):
            packet, report = self.checked(graph, pair_budget=limit)
            self.assertEqual(packet["producer"]["pairs_examined"], limit)
            self.assertEqual(report["producer_status"], "pair_budget")
            self.assertEqual(report["remaining_edges"], 6)
            _, report = self.checked(graph, max_steps=limit)
            self.assertEqual(report["remaining_edges"], 6 - limit)
        tree = _powers(31)
        tree["edges"].pop()
        _, report = self.checked(tree, pair_budget=0)
        self.assertEqual(report["leaf_deletions"], 30)
        self.assertEqual(report["remaining_edges"], 0)
        malformed = copy.deepcopy(tree)
        malformed["edges"].append(malformed["edges"][0])
        with self.assertRaises(ValueError):
            reduce_cycles(malformed, max_steps=0)
        with self.assertRaises(ValueError):
            verify_cycle_reduction(malformed, reduce_cycles(tree, max_steps=0))

    def test_external_prefix_checks_forced_germs_and_rejects_a_coarser_congruence(self):
        # Folding 1 with 2 forces the whole x-cycle to coincide, then the
        # y exits at 1 and 3 coincide even though 2 has no y germ.
        source = {"k": 5, "types": [1]*5 + [2]*3, "edges": [
            [0, 0, 0], [0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 1],
            [1, 1, 5], [1, 3, 6], [1, 0, 7],
        ]}
        packet = reduce_cycles(source, max_steps=0)
        packet.update(producer=None, steps=[
            {"kind": "ordinary_fold", "closed_start": 0, "open_start": 1, "open_end": 2, "word": [0]},
        ], vertex_map=[0, 1, 1, 1, 1, 2, 2, 3], reduced_graph={
            "vertices": 4, "edges": [[0, 0, 0], [0, 1, 1], [1, 0, 3], [1, 1, 2]],
        })
        self.assertEqual(verify_cycle_reduction(source, packet)["remaining_vertices"], 4)
        # Still immersed and a graph quotient, but the distinct component
        # roots cannot be identified on the evidence of this witness.
        packet.update(vertex_map=[0]*5 + [1]*3, reduced_graph={
            "vertices": 2, "edges": [[0, 0, 0], [1, 0, 1]],
        })
        with self.assertRaises(ValueError):
            verify_cycle_reduction(source, packet)

    def test_preserves_every_cyclic_marking_on_complete_larger_graphs(self):
        for k in (5, 65):
            graph = _colored(k)
            before = _marks(7*k, graph["edges"])
            self.assertIn((1, 1, 1, 1), before)
            packet, report = self.checked(graph, max_steps=16, pair_budget=30_000)
            reduced = packet["reduced_graph"]
            self.assertLess(report["remaining_vertices"], 7*k)
            self.assertEqual(_marks(reduced["vertices"], reduced["edges"]), before)
