"""Finite excursion arithmetic is not an exclusion or a finite TF certificate."""

from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
from math import factorial
from pathlib import Path
import tempfile
import unittest

from portsearch.cli import main
from portsearch.forest import check_forest, repeat_forest
from portsearch.matching import MatchingProblem
from portsearch.verify import verify_graph


# One tree. From a given spoke, every ordered pair of endpoints of a given
# type has a different horizontal word, except the three immediate reversals.
_TREE = {'k': 1, 'types': list(range(7)),
         'edges': [[6, 0, 2], [6, 5, 4], [6, 6, 5], [2, 0, 6], [2, 3, 4], [2, 4, 1]]}


class ForestTests(unittest.TestCase):
    def test_equal_spellings_in_different_trees_are_squared_together(self):
        for k in (1, 3, 5, 7):
            template = repeat_forest(_TREE, k)
            result = check_forest(template)
            self.assertEqual(result['squares'], [[(6 if i == j else 9)*k*k for j in range(3)]
                                                 for i in range(3)])
            self.assertEqual(result['denominator'], 9*k*k)
            self.assertFalse(result['subcritical'])
            self.assertEqual(result['finite_matching_status'], 'UNKNOWN')
            graph = verify_graph(MatchingProblem.from_initial(template).dump()['initial'])
            self.assertEqual([sum(row[i] >= 0 for row in graph.adj) for i in (0, 1, 2, 6)],
                             [0, 0, 3*k, 3*k])

    def test_no_hidden_cycles_including_parallel_edges(self):
        for edges in (_TREE['edges'][:-1],
                      [[6, 0, 5], [6, 5, 2], [6, 6, 4], [2, 0, 1], [2, 3, 4], [2, 4, 6]],
                      [*_TREE['edges'], [0, 1, 2]]):
            with self.assertRaises(ValueError):
                check_forest({**_TREE, 'edges': edges})

    def test_cli_exports_global_xy_scope_without_overwriting_evidence(self):
        with tempfile.TemporaryDirectory() as work, redirect_stderr(StringIO()), redirect_stdout(StringIO()):
            d = Path(work)
            template, initial, receipt = d/'tree.json', d/'initial.json', d/'receipt.json'
            template.write_text(json.dumps(_TREE))
            base = ['forest', '--input', str(template), '--initial-output', str(initial)]
            for k in ('-1', '0', '2'):
                self.assertEqual(main([*base, '--copies', k]), 2)
                self.assertFalse(initial.exists())
            from portsearch.matching_verify import _encoding
            args = [*base, '--copies', '5']
            self.assertEqual(main([*args, '--output', str(initial)]), 2)
            self.assertFalse(initial.exists())
            self.assertEqual(main([*args, '--output', str(receipt)]), 0)
            self.assertEqual(json.loads(receipt.read_bytes())['finite_matching_status'], 'UNKNOWN')
            original = initial.read_bytes()
            self.assertEqual(main([*base, '--copies', '3']), 2)
            self.assertEqual(initial.read_bytes(), original)
            problem = MatchingProblem.from_initial(json.loads(original))
            graph, variables, _, count = _encoding(problem.dump())
            self.assertEqual(graph.inventory, (5,)*7)
            self.assertEqual(len(graph.edges), 30)
            # Both labels can choose among all 15 targets, including across copies.
            self.assertEqual(count, factorial(15)**2)
            self.assertIn((0, 1, 28), variables)
            self.assertIn((1, 3, 34), variables)
