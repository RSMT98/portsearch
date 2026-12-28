"""Projected graph sets and independent coverage for globally compiled word rules."""

import copy
import importlib.util
import shutil
import unittest

SAT = importlib.util.find_spec('pysat') is not None and shutil.which('drat-trim')


@unittest.skipUnless(SAT, 'SAT extra and independent DRAT checker required')
class WordTheoryTests(unittest.TestCase):
    def test_compiled_rules_preserve_the_full_reference_graph_set(self):
        from portsearch.matching import MatchingProblem, candidate_graphs, run
        from portsearch.matching_verify import verify_run
        problem = MatchingProblem.uniform(1)
        lazy = run(problem, max_models=2000, seeds=True)
        compiled = run(problem, max_models=2000, seeds=True, word_clauses=True)
        graph_set = lambda r: {tuple(sorted(map(tuple, g['edges']))) for g in candidate_graphs(r)}
        self.assertEqual(graph_set(compiled), graph_set(lazy))
        self.assertEqual(compiled['schema'], 'portsearch-matching-run-v3')
        self.assertFalse(compiled['frontier'])
        self.assertEqual(verify_run(compiled)['status'], 'CHECKED_EXHAUSTED_WITH_UNRESOLVED')
        self.assertLess(compiled['stats']['models'], lazy['stats']['models'])
        bad = copy.deepcopy(compiled)
        bad['theory'] = 'unchecked'
        with self.assertRaises(ValueError):
            verify_run(bad)
        bad = copy.deepcopy(compiled)
        bad['candidates'].pop()
        with self.assertRaises(ValueError):
            verify_run(bad)

    def test_resume_and_theory_mutation_do_not_lose_scope(self):
        from portsearch.matching import MatchingProblem, run
        from portsearch.matching_verify import verify_run
        problem = MatchingProblem.uniform(1)
        partial = run(problem, max_models=5, word_clauses=True)
        self.assertTrue(partial["frontier"])
        self.assertEqual(verify_run(partial)["frontier"], "complement_of_word_theory_cuts_and_candidates")
        with self.assertRaises(ValueError):
            run(problem, resume=partial, max_models=1, word_clauses=False)
        final = run(problem, resume=partial, max_models=2000)
        self.assertFalse(final["frontier"])
        self.assertEqual(len(final["candidates"]), 360)
        bad = copy.deepcopy(final)
        bad["rules"].clear()
        with self.assertRaises(ValueError):
            verify_run(bad)

    def test_global_goal_rules_have_independent_exhaustion_proof(self):
        from portsearch.matching import MatchingProblem, run
        from portsearch.matching_verify import verify_run
        receipt = run(MatchingProblem.uniform(1), max_models=2000,
                      word_clauses=True, oracle="goals", oracle_steps=4000)
        self.assertEqual(verify_run(receipt)["status"], "CHECKED_EXCLUDED_IN_SCOPE")
        self.assertEqual(receipt["candidates"], [])

    def test_independent_encoders_agree_on_fixed_and_disconnected_scope(self):
        from portsearch.matching import MatchingProblem, run
        from portsearch.matching_verify import verify_run
        from portsearch.model import Graph
        from portsearch.obstructions import seed_obstruction_rules
        from portsearch.word_theory import WordTheory, protected_rules
        from portsearch.word_verify import word_encoding
        from portsearch.verify import verify_graph
        # All edges of one color are fixed, including disconnected x loops.
        problem = MatchingProblem.uniform(3)
        graph = Graph(3, types=[t for t in range(7) for _ in range(3)])
        for vertex in (3, 4, 5):
            graph.add_edge(0, vertex, vertex)
        problem = MatchingProblem.from_initial(graph.dump())
        for seeds in (False, True):
            receipt = run(problem, max_models=3, word_clauses=True, seeds=seeds)
            self.assertEqual(verify_run(receipt)["status"], "CHECKED_PARTIAL")
        # Encoder agreement is supplementary; graph projection/exhaustion tests
        # above compare with the pre-existing independent search contract.
        from portsearch.matching_verify import _encoding
        initial, variables, _, _ = _encoding(problem.dump())
        rules = protected_rules() + seed_obstruction_rules()
        producer = WordTheory(graph, variables)
        for rule in rules:
            producer.add_rule(rule)
        count, clauses = word_encoding(initial, variables, rules)
        self.assertEqual((producer.top, producer.clauses), (count, clauses))


if __name__ == '__main__':
    unittest.main()
