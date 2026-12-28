import json
import unittest
from itertools import product
from pathlib import Path

from portsearch import rules, verify, words


INV = (4, 3, 5, 1, 0, 2, 7, 6)
POS = (0, 1, 2, 6)
TYPES = (
    (2, 4, 6), (0, 1, 4, 5), (3, 4, 7), (0, 1, 2, 3),
    (2, 5, 7), (0, 1, 6, 7), (3, 5, 6),
)
REFERENCES = {
    "premise": (), "inverse": ("source",), "product": ("left", "right"),
    "conjugate": ("source",), "overlap": ("left", "right"),
    "eliminate": ("relation", "target"),
}


def _occurrences(graph, rule):
    result = []
    for index, premise in enumerate(rule["premises"]):
        for start in range(len(graph.types)):
            vertices = [start]
            for label in premise:
                target = graph.adj[vertices[-1]][label]
                if target < 0:
                    break
                vertices.append(target)
            if len(vertices) == len(premise) + 1 and vertices[-1] == start:
                result.append({"premise": index, "vertices": vertices})
                break
        else:
            raise AssertionError("A learned premise has no actual closed occurrence")
    return result


def _cycles(*relators):
    types, edges = [], []
    for relator in relators:
        start = len(types)
        size = len(relator)
        for index, label in enumerate(relator):
            ports = {INV[relator[index - 1]], label}
            types.append(next(t for t, allowed in enumerate(TYPES) if ports <= set(allowed)))
            source, target = start + index, start + (index + 1) % size
            edges.append(
                [label, source, target] if label in POS else [INV[label], target, source]
            )
    quota = max(types.count(t) for t in range(7))
    return {"k": quota if quota % 2 else quota + 1, "types": types, "edges": edges}


def _exhaustive_overlaps(active):
    """Reference every source orientation/rotation and eligible prefix length."""
    for source in sorted(active):
        minimum = len(source) // 2 + 1
        for sign, word in ((1, source), (-1, words.inverse(source))):
            for source_rotation in range(len(word)):
                first = word[source_rotation:] + word[:source_rotation]
                for target in sorted(active):
                    if source == target:
                        continue
                    for target_rotation in range(len(target)):
                        second = target[target_rotation:] + target[:target_rotation]
                        lengths = [
                            length for length in range(minimum, min(len(first), len(second)) + 1)
                            if first[:length] == second[:length]
                        ]
                        for length in lengths:
                            result = words.canonical_word(words.reduce_word(
                                words.inverse(first[length:]) + second[length:]
                            ))
                            if len(result) < len(target):
                                yield (
                                    len(result) - len(target), len(result), result,
                                    source, target, sign, source_rotation, target_rotation,
                                    lengths[-1],
                                )


class ClosureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).resolve().parent / "fixtures" / "k1-unresolved.json"
        cls.candidates = json.loads(path.read_text())["candidates"]

    def checked_rule(self, dump, max_steps=1000):
        graph = verify.verify_graph(dump)
        found = rules.discover(graph, max_steps=max_steps, strategy="closure")
        self.assertEqual(len(found), 1)
        rule = found[0]
        rule_id = verify.verify_rule(rule)
        certificate = {
            "kind": "relator_clause", "rule_id": rule_id,
            "occurrences": _occurrences(graph, rule),
        }
        verify.verify_rejection(dump, certificate, rules=found)
        return rule, certificate

    def test_all_frozen_residuals_have_checked_graph_rejections(self):
        for candidate in self.candidates:
            with self.subTest(graph=candidate["graph_sha256"]):
                self.checked_rule(candidate["graph"])

    def test_elimination_chain_is_compacted_and_uses_only_needed_premises(self):
        rule, _ = self.checked_rule(self.candidates[0]["graph"])
        self.assertGreater(len(rule["premises"]), 2)
        reached = set()
        pending = [len(rule["derivation"]) - 1]
        while pending:
            index = pending.pop()
            if index in reached:
                continue
            reached.add(index)
            node = rule["derivation"][index]
            pending.extend(node[field] for field in REFERENCES[node["op"]])
        self.assertEqual(reached, set(range(len(rule["derivation"]))))
        self.assertEqual(
            {node["index"] for node in rule["derivation"] if node["op"] == "premise"},
            set(range(len(rule["premises"]))),
        )

    def test_cyclic_generator_power_transports_to_an_admitted_root(self):
        # This graph has y=z=w=x^2 and x^7=1. A finite image alone is not a proof.
        rule, _ = self.checked_rule(self.candidates[101]["graph"])
        self.assertIn(rule["conclusion"]["root"], ([2], [6]))
        self.assertEqual(rule["conclusion"]["exponent"], 7)

    def test_composite_roots_vanish_after_the_last_generator_elimination(self):
        for relators, root in (
            (((0,), (1,)), [0, 3]),
            (((0,), (1, 2)), [0, 5, 3]),
        ):
            with self.subTest(root=root):
                rule, _ = self.checked_rule(_cycles(*relators))
                self.assertEqual(rule["conclusion"], {"root": root, "exponent": 1})

    def test_composite_root_power_handles_an_inverse_generator_image(self):
        # x=1 and y^3=1 prove (xY)^3=1, not (xY)=1 by TF extraction.
        rule, _ = self.checked_rule(_cycles((0,), (1, 1, 1)))
        self.assertEqual(rule["conclusion"], {"root": [0, 3], "exponent": 3})

    def test_composite_root_transports_a_noncommuting_word_power(self):
        # With x=1, y z [z,w]=1, and [z,w]^2=1, xZY maps to [z,w].
        # The other three admitted roots retain infinite abelian images.
        commutator = (2, 6, 5, 7)
        rule, _ = self.checked_rule(_cycles(
            (0,), (1, 2) + commutator, commutator * 2,
        ))
        self.assertEqual(rule["conclusion"], {"root": [0, 5, 3], "exponent": 2})

    def test_overlap_index_preserves_all_eligible_prefix_consequences(self):
        small_words = {
            words.canonical_word(word)
            for length in range(1, 5)
            for word in product((0, 1, 3, 4), repeat=length)
        }
        small_words.discard(())
        long_words = {
            words.canonical_word(word) for word in (
                (0, 1) * 2, (0, 1) * 3,
                (0, 1, 2, 6, 0, 1), (0, 1, 2, 6, 0, 2),
                (0, 1, 4, 3) * 2, (0, 1, 4, 3) * 3,
            )
        }
        for active in (small_words, long_words, {(0, 1) * 3}, set()):
            with self.subTest(active_words=len(active)):
                expected = list(_exhaustive_overlaps(active))
                closure = rules._Closure(active, 1000000)
                actual = list(closure._overlap_trials())
                # Rotationally identical witnesses may be deduplicated, but
                # no (source, target, consequence) may disappear or be added.
                self.assertEqual(
                    {(node[3], node[4], node[2]) for node in actual},
                    {(node[3], node[4], node[2]) for node in expected},
                )
                self.assertEqual(min(actual, default=None), min(expected, default=None))

    def test_actual_partial_graph_proof_survives_completion(self):
        complete = self.candidates[0]["graph"]
        complete_rule, certificate = self.checked_rule(complete)
        core = verify.verify_rejection(complete, certificate, rules=[complete_rule])
        partial = dict(complete, edges=[edge for edge in complete["edges"] if tuple(edge) in core])
        self.assertLess(len(partial["edges"]), len(complete["edges"]))
        before = json.dumps(partial, sort_keys=True)
        rule, certificate = self.checked_rule(partial)
        self.assertEqual(before, json.dumps(partial, sort_keys=True))
        verify.verify_rejection(complete, certificate, rules=[rule])

    def test_torsion_free_assumptions_are_not_unconditional_substitutions(self):
        # <y^2,zW,xw> maps onto Z with x=W,y=1,z=w; all admitted roots
        # have infinite images. No valid v1 root-power exclusion exists here.
        dump = _cycles((1, 1), (2, 7), (0, 6))
        graph = verify.verify_graph(dump)
        self.assertEqual(rules.discover(graph, strategy="closure", max_steps=10000), [])

    def test_zero_small_and_invalid_budgets_do_not_reject_unknowns(self):
        graph = verify.verify_graph(self.candidates[0]["graph"])
        for kwargs in ({"max_steps": 0}, {"max_relators": 0}, {"max_steps": 1}):
            with self.subTest(kwargs=kwargs):
                self.assertEqual(rules.discover(graph, strategy="closure", **kwargs), [])
        for strategy in ("", "conditional_tf", None, [], True):
            with self.subTest(strategy=strategy), self.assertRaises(ValueError):
                rules.discover(graph, strategy=strategy, max_steps=0)
        for kwargs in ({"max_steps": -1}, {"max_relators": True}):
            with self.assertRaises(ValueError):
                rules.discover(graph, strategy="closure", **kwargs)


if __name__ == "__main__":
    unittest.main()
