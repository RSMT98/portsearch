"""A conditional proof can change a matching ledger only after fresh replay."""
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
import importlib.util
from io import StringIO
import json
from math import factorial
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from portsearch.cli import main
from portsearch.matching import MatchingProblem, candidate_graphs, run
from portsearch.matching_verify import verify_problem, verify_run
from portsearch.rectangle import RectangleWorker
from portsearch.rectangle_verify import verify_rectangle
from portsearch.verify import verify_graph
from portsearch.words import fingerprint


SAT = importlib.util.find_spec('pysat') and shutil.which('drat-trim')
FIXTURES = Path(__file__).resolve().parent / 'fixtures'


def two_cycle():
    graph = MatchingProblem.uniform(5).dump()['initial']
    graph['edges'] = [[6, 25, 26], [6, 26, 25]]
    return MatchingProblem.from_initial(graph)


def residual():
    # Three remaining sources of each label. The fixed facts alone do not
    # settle this instance, so the completed proof must cover 1,296 leaves.
    graph = MatchingProblem.uniform(3).dump()['initial']
    graph['edges'] = [
        [0,3,4], [0,11,5], [0,10,7], [0,15,0], [0,9,6], [0,17,8],
        [1,5,20], [1,15,6], [1,3,10], [1,11,7], [1,17,11], [1,9,8],
        [2,10,13], [2,13,18], [2,11,19], [2,12,20], [2,1,3], [2,14,4],
        [6,18,6], [6,19,15], [6,20,7], [6,2,17], [6,15,12], [6,17,14],
    ]
    return MatchingProblem.from_initial(graph)


class RectangleReplayTests(unittest.TestCase):
    def test_identity_and_orbit_do_not_alone_prove_support(self):
        graph = MatchingProblem.uniform(5).dump()['initial']
        graph['edges'] = [[0,5,6], [0,6,5]]
        host = verify_graph(graph)
        # A valid x^2 orbit even after reversing, but not a D contradiction.
        cert = dict(kind='rectangle_support_v1', anchor=0, edges=graph['edges'],
                    epochs=[[[0,1], [[0,5,6,6,5]], [2,1,5,6]]])
        with self.assertRaisesRegex(ValueError, 'support exclusion'):
            verify_rectangle(host, cert)
        for bad in ([2,1,5,6,7], [2,1,5,5], [2,1,5], [0,0,5,6], [1,0,5,6,6,5],
                    [2,True,5,6], [2,0,5,False], [9,0,5,6]):
            with self.subTest(bad=bad), self.assertRaises(ValueError) as rejected:
                verify_rectangle(host, dict(cert, epochs=[[[0,1], [[0,5,6,6,5]], bad]]))
            self.assertNotIn('support exclusion', str(rejected.exception))
        with self.assertRaisesRegex(ValueError, 'antecedent'):
            verify_rectangle(host, dict(cert, epochs=[[[0,1], [[1,5,6,6,5]], [2,0,5,6]]]))

    def test_empty_proof_requires_complete_odd_small_host(self):
        cert = dict(kind='rectangle_support_v1', anchor=0, edges=[], epochs=[])
        self.assertEqual(verify_rectangle(verify_problem(MatchingProblem.uniform(1).dump()), cert), [])
        for graph in (MatchingProblem.uniform(3).dump()['initial'], dict(k=1,types=[1],edges=[]),
                      dict(schema='portsearch-graph-v2', inventory=[2]*7, types=list(range(7))*2, edges=[])):
            with self.assertRaises(ValueError):
                verify_rectangle(verify_graph(graph), cert)


@unittest.skipUnless(shutil.which('c++'), 'Native rectangle discovery requires C++17')
class RectangleMatchingTests(unittest.TestCase):
    def test_fixed_period_edges_and_malformed_receipts(self):
        problem = two_cycle()
        receipt = run(problem, rectangle_work=100000, max_models=0, initial_support_anchor=1)
        checked = verify_run(json.loads(json.dumps(receipt)))
        self.assertEqual(checked['status'], 'CHECKED_EXCLUDED_IN_SCOPE')
        self.assertEqual(checked['residual_factorials'], [15,15,15,13])
        self.assertEqual(receipt['schema'], 'portsearch-matching-initial-v2')
        cert = receipt['proof']
        self.assertEqual(verify_rectangle(verify_problem(problem.dump()), cert), [(6,25,26),(6,26,25)])
        self.assertTrue(any(e[2][0]==2 for e in cert['epochs']))
        self.assertEqual(list(candidate_graphs(receipt)), [])
        self.assertEqual(run(problem, resume=receipt, max_models=0), receipt)
        for mutate in (
            lambda r: r.update(schema='portsearch-matching-initial-v1'),
            lambda r: r.update(frontier=True),
            lambda r: r.update(proof=None),
            lambda r: r['policy'].update(initial_support_anchor=2),
            lambda r: r['policy'].update(rectangle_work=8000001),
            lambda r: r['policy'].update(rectangle_work=True),
            lambda r: r['problem'].update(goal='TF'),
            lambda r: r['problem']['initial']['edges'].pop(),
            lambda r: r['proof'].update(kind='ordinary'),
            lambda r: r['proof'].update(anchor=False),
            lambda r: r['proof']['edges'].reverse(),
            lambda r: r['proof']['edges'][0].__setitem__(1,35),
            lambda r: r['proof']['epochs'][0][0].__setitem__(0, False),
            lambda r: r['proof']['epochs'][0][0].__setitem__(0, 2),
            lambda r: r['proof']['epochs'][0][0].clear(),
            lambda r: r['proof']['epochs'][0][2].pop(),
            lambda r: r['proof']['epochs'].clear(),
        ):
            bad = deepcopy(receipt)
            mutate(bad)
            with self.assertRaises(ValueError):
                verify_run(bad)

    def test_budget_and_open_scope_before_boolean_encoding(self):
        for bad in (True, -1, 1.0, '3', 8000001):
            with self.assertRaises(ValueError):
                run(MatchingProblem.uniform(3), max_models=0, rectangle_work=bad)
        for k in (3,5,1001):
            p = MatchingProblem.uniform(k)
            receipt = run(p, max_models=0, rectangle_work=1)
            self.assertIsNone(receipt['proof'])
            self.assertEqual(verify_run(receipt)['frontier'], 'all_completions')
            self.assertEqual(verify_run(receipt)['residual_factorials'], [3*k]*4)
            self.assertEqual(receipt['stats']['rectangle_limits'], 1)
            with self.assertRaises(ValueError):
                verify_run(dict(receipt, frontier=False))
        with RectangleWorker() as worker:
            self.assertIsNone(worker._propose_on_verified(verify_problem(two_cycle().dump()),1)[0])
            self.assertIsNotNone(worker._propose_on_verified(verify_problem(two_cycle().dump()),100000)[0])
            self.assertIsNone(worker._propose_on_verified(verify_problem(MatchingProblem.uniform(5).dump()),100000)[0])

    def test_real_nonuniform_fixed_closure_and_large_fallback(self):
        initial = json.loads((FIXTURES/'rectangle-77.json').read_bytes())
        p = MatchingProblem.from_initial(initial)
        old = run(p, max_models=0, initial_support_work=1000000)
        self.assertTrue(old['frontier'])
        closed = run(p, resume=old, max_models=0, rectangle_work=1000000)
        self.assertEqual(verify_run(closed)['unfiltered_matchings'], factorial(8)**4)
        self.assertFalse(closed['frontier'])
        bad = deepcopy(closed)
        next(e for e in bad['proof']['epochs'] if e[1])[1].clear()
        with self.assertRaises(ValueError):
            verify_run(bad)
        g = json.loads((FIXTURES/'rectangle-455.json').read_bytes())
        seen = [0]*8
        keep = []
        for edge in g['edges']:
            seen[edge[0]] += 1
            if seen[edge[0]] > 64:
                keep.append(edge)
        p = MatchingProblem.from_initial(dict(g, edges=keep))
        limited = run(p, max_models=0, rectangle_work=1000000)
        self.assertTrue(limited['frontier'])
        self.assertEqual(limited['stats']['rectangle_windowed'], 1)
        fallback = run(p, resume=limited, max_models=0, rectangle_work=1000000, initial_support_work=1000000)
        self.assertEqual(fallback['proof']['kind'], 'potential_support_v1')
        self.assertEqual(verify_run(fallback)['status'], 'CHECKED_EXCLUDED_IN_SCOPE')

    @unittest.skipUnless(SAT, 'SAT extra and DRAT checker')
    def test_true_boolean_exhaustion_with_rectangles(self):
        p = residual()
        preflight = run(p, max_models=0, rectangle_work=1000000)
        self.assertTrue(preflight['frontier'])
        first = run(p, resume=preflight, max_models=3, rectangle_work=1000000)
        self.assertTrue(first['frontier'])
        self.assertEqual(first['schema'], 'portsearch-matching-run-v5')
        final = run(p, resume=first, max_models=1300, rectangle_work=1000000)
        audit = verify_run(json.loads(json.dumps(final)))
        self.assertEqual(audit['status'], 'CHECKED_EXCLUDED_IN_SCOPE')
        self.assertEqual(audit['unfiltered_matchings'], 1296)
        self.assertTrue(audit['boolean_audit'])
        bad = deepcopy(final)
        cut = next(c for c in bad['cuts'] if c['certificate']['kind']=='rectangle_support_v1' and c['guard'])
        cut['guard'].pop()
        with self.assertRaises(ValueError):
            verify_run(bad)
        with self.assertRaises(ValueError):
            verify_run(dict(final, schema='portsearch-matching-run-v4'))
        with self.assertRaises(ValueError):
            verify_run(dict(first, frontier=False))

    @unittest.skipUnless(SAT, 'SAT extra and DRAT checker')
    def test_mixed_proof_bank_transports_and_resume(self):
        p = MatchingProblem.uniform(3)
        old = run(p, max_models=6, support_work=1000000, support_orbits=2)
        self.assertEqual(old['schema'], 'portsearch-matching-run-v4')
        first = run(p, max_models=10, resume=old, rectangle_work=1000000, support_orbits=3)
        self.assertEqual(first['cuts'][:len(old['cuts'])], old['cuts'])
        bank = first['support_proofs']
        self.assertEqual({c['kind'] for c in bank.values()}, {'potential_support_v1','rectangle_support_v1'})
        cut = next(c for c in first['cuts'] if c['certificate'].get('proof_id') in bank and
                   bank[c['certificate']['proof_id']]['kind']=='rectangle_support_v1')
        key = cut['certificate']['proof_id']
        with self.assertRaises(ValueError):
            verify_run(dict(first, schema='portsearch-matching-run-v4'))
        for mutation in ('missing', 'permutation', 'rehash'):
            bad = deepcopy(first)
            item = bad['cuts'][first['cuts'].index(cut)]
            if mutation == 'missing':
                item['guard'].pop()
            elif mutation == 'permutation':
                perm = item['certificate']['permutation']
                perm[0], perm[3] = perm[3], perm[0]
            else:
                badproof = bad['support_proofs'].pop(key)
                badproof['epochs'].clear()
                replacement = fingerprint(badproof)
                bad['support_proofs'][replacement] = badproof
                for c in bad['cuts']:
                    if c['certificate'].get('proof_id') == key:
                        c['certificate']['proof_id'] = replacement
            with self.assertRaises(ValueError):
                verify_run(bad)
        later = run(p, resume=first, max_models=5, rectangle_work=1, support_work=1000000)
        self.assertGreater(later['stats']['support_calls'],0)
        self.assertEqual(later['stats']['support_calls'],later['stats']['rectangle_calls'])
        disabled = run(p, resume=later, max_models=0)
        self.assertEqual(disabled['cuts'], later['cuts'])
        self.assertEqual(disabled['support_proofs'], later['support_proofs'])
        self.assertEqual(verify_run(disabled),verify_run(later))

    @unittest.skipUnless(SAT, 'SAT extra and DRAT checker')
    def test_open_receipt_keeps_unknowns_and_word_theory(self):
        p = MatchingProblem.uniform(5)
        r = run(p, max_models=6, rectangle_work=1, word_clauses=True)
        self.assertGreater(verify_run(r)['unresolved'],0)
        again = run(p, resume=r, max_models=0, rectangle_work=1)
        self.assertEqual(list(candidate_graphs(r)), list(candidate_graphs(again)))
        self.assertEqual(again['theory'], 'closed-walk-implications-v1')
        with self.assertRaises(ValueError):
            run(p, resume=r, max_models=0, word_clauses=False)
        with self.assertRaises(ValueError):
            verify_run(dict(again, frontier=False))

    @unittest.skipUnless(SAT, 'SAT extra and DRAT checker')
    def test_cli_matching_selection_and_atomic_resume(self):
        with TemporaryDirectory() as tmp, redirect_stdout(StringIO()), redirect_stderr(StringIO()):
            for k in (1,3,5):
                state = Path(tmp)/str(k)
                args = ['solve','--k',str(k),'--state',str(state)]
                self.assertEqual(main([*args,'--models','0','--rectangle-work','100000',
                                       '--initial-support-work','3000']),0)
                saved = state/'matching.json'
                self.assertEqual(json.loads(saved.read_bytes())['frontier'], k!=1)
                self.assertEqual(main([*args,'--audit-only']),0)
                self.assertEqual(main([*args,'--models','2']),0)
                self.assertEqual(json.loads(saved.read_bytes())['policy']['rectangle_work'],100000)
                self.assertEqual(json.loads(saved.read_bytes())['policy']['initial_support_work'],3000)
                before = saved.read_bytes()
                for extra in (['--audit-only','--rectangle-work','2'], ['--rectangle-work','-1'],
                              ['--backend','selected','--rectangle-work','100']):
                    self.assertEqual(main(args+extra),2)
                    self.assertEqual(saved.read_bytes(),before)
            file = Path(tmp)/'resume.json'
            args = ['--state',str(file)]
            self.assertEqual(main(['match',*args,'--k','5','--rectangle-work','1000000','--models','0',
                                   '--initial-support-anchor','3','--oracle','off','--support-orbits','2']),0)
            self.assertEqual(main(['match',*args,'--models','8']),0)
            r = json.loads(file.read_bytes())
            self.assertTrue(r['support_proofs'])
            self.assertEqual(r['policy']['initial_support_anchor'],3)
            self.assertEqual(main(['match',*args,'--rectangle-work','0','--models','0']),0)
            self.assertEqual(json.loads(file.read_bytes())['cuts'],r['cuts'])
            self.assertEqual(main(['match-audit',*args]),0)
            self.assertEqual(main(['match-export-candidates',*args]),0)
            r['frontier'] = False
            file.write_text(json.dumps(r))
            before = file.read_bytes()
            self.assertEqual(main(['match',*args,'--models','1']),2)
            self.assertEqual(file.read_bytes(),before)
            for malformed in (None, dict(r, policy={'bad_option': 1})):
                file.write_text(json.dumps(malformed))
                before = file.read_bytes()
                self.assertEqual(main(['match',*args,'--models','0']),2)
                self.assertEqual(file.read_bytes(),before)
