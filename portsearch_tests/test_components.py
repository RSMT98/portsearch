"""Component exclusions use the full odd target, never component-wise TF claims."""
import copy
import unittest


class ComponentTests(unittest.TestCase):
    def test_disconnected_k3_has_a_complete_checked_exclusion(self):
        from portsearch.components import certify_disconnected_k3
        from portsearch.component_verify import verify_disconnected_k3
        packet = certify_disconnected_k3()
        report = verify_disconnected_k3(packet)
        self.assertEqual(report['status'], 'CHECKED_EXCLUDED_DISCONNECTED_K3')
        self.assertEqual(report['even_component_matchings'], 384)
        self.assertEqual(report['proper_odd_profiles'], 9)
        self.assertFalse(report['full_k3_settled'])
        bad = copy.deepcopy(packet)
        bad['covers'][0]['cases'].pop()
        with self.assertRaises(ValueError):
            verify_disconnected_k3(bad)
        bad = copy.deepcopy(packet)
        bad['support_theorem'] = 'unverified'
        with self.assertRaises(ValueError):
            verify_disconnected_k3(bad)
        bad = copy.deepcopy(packet)
        bad['rules'][0]['conclusion']['bound'] = 999
        with self.assertRaises(ValueError):
            verify_disconnected_k3(bad)

    def test_small_odd_component_must_be_sealed(self):
        from portsearch.components import small_odd_component
        from portsearch.model import Graph, POS, INV, TYPES
        from portsearch.verify import verify_rejection
        graph = Graph(3, types=list(range(7)))
        for q in POS:
            sources = [v for v in range(7) if q in TYPES[v]]
            targets = [v for v in range(7) if INV[q] in TYPES[v]]
            for source, target in zip(sources, targets):
                graph.add_edge(q, source, target)
        certificate = small_odd_component(graph)
        self.assertEqual(certificate['kind'], 'small_odd_component')
        self.assertEqual(len(verify_rejection(graph.dump(), certificate)), 12)
        bad = graph.dump()
        bad['edges'].pop()
        with self.assertRaises(ValueError):
            verify_rejection(bad, certificate)
        bad = copy.deepcopy(certificate)
        bad['vertices'].pop()
        with self.assertRaises(ValueError):
            verify_rejection(graph.dump(), bad)

    def test_scoped_generator_powers_do_not_leak_to_k5(self):
        from portsearch.components import generator_power_guards
        from portsearch.model import Graph
        from portsearch.verify import verify_rejection
        graph = Graph(3, types=[t for t in range(7) for _ in range(3)])
        cuts = generator_power_guards(graph)
        self.assertEqual(len(cuts), 16)
        for cut in cuts:
            witness = Graph(3, types=graph.types)
            for edge in cut['guard']:
                witness.add_edge(*edge)
            self.assertEqual(verify_rejection(witness.dump(), cut['certificate']), list(map(tuple, cut['guard'])))
            too_large = witness.dump()
            too_large['k'] = 5
            with self.assertRaises(ValueError):
                verify_rejection(too_large, cut['certificate'])
        self.assertFalse(generator_power_guards(Graph(5, types=[t for t in range(7) for _ in range(5)])))
        graph.add_edge(0, 3, 3)
        fixed = generator_power_guards(graph)
        self.assertTrue(any(not cut['guard'] for cut in fixed))


if __name__ == '__main__':
    unittest.main()
