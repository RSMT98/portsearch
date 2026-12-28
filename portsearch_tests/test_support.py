"""Native proposals are untrusted; only the public independent checker admits cuts."""
import copy
import importlib.util
import json
from pathlib import Path
import shutil
import unittest

from portsearch.model import Graph, INV, POS, TYPES
from portsearch.verify import verify_rejection


def named(k, shifts=()):
    graph = Graph(k, types=[t for t in range(7) for _ in range(k)])
    for i, label in enumerate(POS):
        sources = [v for v,t in enumerate(graph.types) if label in TYPES[t]]
        targets = [v for v,t in enumerate(graph.types) if INV[label] in TYPES[t]]
        shift = shifts[i] if shifts else 0
        for j, source in enumerate(sources):
            graph.add_edge(label, source, targets[(j+shift)%len(targets)])
    return graph


@unittest.skipUnless(shutil.which('c++'), 'C++ compiler required for untrusted discovery')
class SupportTests(unittest.TestCase):
    def test_scoped_support_and_budget_failure(self):
        from portsearch.support import SupportWorker
        with SupportWorker() as worker:
            # k1 follows directly from 3+10<16; no invented group equality.
            small = named(1)
            proof = worker.propose(small)
            self.assertEqual(verify_rejection(small.dump(), proof), [])
            large = named(3)
            from portsearch.matching_verify import connected
            from portsearch.verify import verify_graph
            self.assertFalse(connected(verify_graph(large.dump())))
            bad = copy.deepcopy(proof)
            with self.assertRaises(ValueError):
                verify_rejection(large.dump(), bad)
            self.assertIsNone(worker.propose(large, max_work=0))
            proof = worker.propose(large)
            self.assertIsNotNone(proof)
            guard = verify_rejection(large.dump(), proof)
            partial = Graph(3, types=large.types)
            for edge in guard:
                partial.add_edge(*edge)
            self.assertEqual(verify_rejection(partial.dump(), proof), guard)
            bad = copy.deepcopy(proof)
            bad['steps'] = []
            with self.assertRaises(ValueError):
                verify_rejection(large.dump(), bad)
            bad = copy.deepcopy(proof)
            bad['edges'].pop()
            with self.assertRaises(ValueError):
                verify_rejection(large.dump(), bad)

    def test_previous_k3_unknowns_have_checked_partial_guards(self):
        from portsearch.support import SupportWorker
        records = json.loads((Path(__file__).resolve().parent /
            'fixtures/E010-k3/final-unknown-triage.json').read_text())
        with SupportWorker() as worker:
            for record in records:
                graph = Graph(3, types=record['source']['types'])
                for edge in record['source']['edges']:
                    graph.add_edge(*edge)
                for anchor in (0,7,20):
                    proof = worker.propose(graph, anchor=anchor)
                    self.assertIsNotNone(proof)
                    guard = verify_rejection(graph.dump(), proof)
                    partial = Graph(3, types=graph.types)
                    for edge in guard:partial.add_edge(*edge)
                    verify_rejection(partial.dump(), proof)
                    self.assertLessEqual(len(guard),36)

    def test_conditional_root_and_witness_mutations(self):
        path = (Path(__file__).resolve().parents[1] /
                'portsearch_tests/fixtures/E011-phase50/conditional-control.json')
        record = json.loads(path.read_text())
        proof = record['certificate']
        verify_rejection(record['graph'], proof)
        mutations = []
        bad = copy.deepcopy(proof)
        bad['steps'] = [s for s in bad['steps'] if s['kind'] != 'TF_root']
        mutations.append(bad)
        for field in ('cycle', 'words', 'paths'):
            bad = copy.deepcopy(proof)
            next(s for s in bad['steps'] if s['kind'] == 'TF_root')[field].pop()
            mutations.append(bad)
        bad = copy.deepcopy(proof)
        next(s for s in bad['steps'] if s['kind'] == 'TF_root')['kind'] = 'ordinary_root'
        mutations.append(bad)
        for bad in mutations:
            with self.assertRaises(ValueError):
                verify_rejection(record['graph'], bad)

    @unittest.skipUnless(importlib.util.find_spec('pysat'), 'SAT tools required')
    def test_shared_proofs_and_type_preserving_transports(self):
        from portsearch.matching import MatchingProblem, run
        from portsearch.matching_verify import verify_run
        problem = MatchingProblem.uniform(3)
        receipt = run(problem, max_models=10, support_work=100000, support_orbits=16)
        self.assertEqual(verify_run(receipt)['status'], 'CHECKED_PARTIAL')
        self.assertGreater(len(receipt['cuts']), 10)
        self.assertLess(len(receipt['support_proofs']), len(receipt['cuts']))
        resumed = run(problem, resume=receipt, max_models=10, support_work=100000)
        self.assertGreater(len(resumed['cuts']), len(receipt['cuts']))
        self.assertEqual(verify_run(resumed)['status'], 'CHECKED_PARTIAL')
        for mutation in ('proof', 'permutation', 'guard'):
            bad = copy.deepcopy(receipt)
            cut = next(c for c in bad['cuts'] if c['certificate']['kind']=='support_transport_v1')
            if mutation == 'proof':
                bad['support_proofs'].clear()
            elif mutation == 'permutation':
                cut['certificate']['permutation'][0] = 3  # Wrong type and non-bijection.
            else:
                cut['guard'].clear()
            with self.assertRaises(ValueError):
                verify_run(bad)

    @unittest.skipUnless(importlib.util.find_spec('pysat'), 'SAT tools required')
    def test_transport_scope_and_replay_isolation(self):
        from portsearch.matching import MatchingProblem, run
        from portsearch.matching_verify import verify_run
        graph = named(3)
        partial = Graph(3, types=graph.types)
        for edge in graph.edges[:5]:
            partial.add_edge(*edge)
        receipt = run(MatchingProblem.from_initial(partial.dump()), max_models=20,
                      support_work=100000, support_orbits=16)
        before = copy.deepcopy(receipt)
        verify_run(receipt)
        self.assertEqual(receipt, before)
        # An earlier cut must not lend its premises to a later cut.
        bad = copy.deepcopy(receipt)
        original = next(c for c in bad['cuts'] if c['guard'])
        extra = copy.deepcopy(original)
        extra['guard'] = []
        bad['cuts'].append(extra)
        with self.assertRaises(ValueError):
            verify_run(bad)
        bad = copy.deepcopy(receipt)
        key, proof = next(iter(bad['support_proofs'].items()))
        proof['edges'][0]['edge'][1] = len(graph.types)
        # Hash-correct but invalid graph evidence must still be rejected.
        from portsearch.words import fingerprint
        bad['support_proofs'][fingerprint(proof)] = bad['support_proofs'].pop(key)
        with self.assertRaises(ValueError):
            verify_run(bad)

    @unittest.skipUnless(importlib.util.find_spec('pysat'), 'SAT tools required')
    def test_shared_proof_exhaustion_preserves_word_theory(self):
        from portsearch.matching import MatchingProblem, run
        from portsearch.matching_verify import verify_run
        problem = MatchingProblem.uniform(1)
        receipt = run(problem, max_models=2000, support_work=100000,
                      support_orbits=16, word_clauses=True)
        self.assertEqual(receipt['schema'], 'portsearch-matching-run-v4')
        self.assertEqual(verify_run(receipt)['status'], 'CHECKED_EXCLUDED_IN_SCOPE')
        self.assertFalse(receipt['frontier'])
        with self.assertRaises(ValueError):
            run(problem, resume=receipt, max_models=0, word_clauses=False)
        self.assertEqual(run(problem, resume=receipt, max_models=0), receipt)

    @unittest.skipUnless(importlib.util.find_spec('pysat') and shutil.which('drat-trim'), 'SAT audit tools required')
    def test_matching_exhaustion_remains_independently_checked(self):
        from portsearch.matching import MatchingProblem,run
        from portsearch.matching_verify import verify_run
        receipt=run(MatchingProblem.uniform(1),support_work=100000,max_models=2000)
        self.assertEqual(verify_run(receipt)['status'],'CHECKED_EXCLUDED_IN_SCOPE')
        self.assertGreater(receipt['stats']['support_calls'],0)
        receipt=run(MatchingProblem.uniform(3),support_work=100000,max_models=20)
        self.assertEqual(verify_run(receipt)['status'],'CHECKED_PARTIAL')
        self.assertTrue(receipt['frontier'])


if __name__ == '__main__':
    unittest.main()
