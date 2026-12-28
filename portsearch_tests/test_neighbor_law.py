"""Finite local tests and valid B samples never certify a finite TF witness."""
from collections import Counter
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import tempfile
import unittest

from portsearch.cli import main
from portsearch.neighbor_law import NeighborLaw
from portsearch.verify import verify_graph

BASE = Path(__file__).resolve().parent / "fixtures/E091-correlated"
JOINT = BASE.parent / "E097-thinner"
PORTS = ("Bzw", "ABZ", "BCW", "ACz", "zZW", "AwW", "CZw", "abc")


class NeighborLawTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = json.loads((BASE / "near1.json").read_bytes())
        cls.law = NeighborLaw(cls.doc)

    def test_exact_census_and_arithmetic(self):
        for name, result in (("near1", "near1-check"), ("near2", "near2-check"), ("packet", "verified")):
            check = json.loads((BASE / f"{result}.json").read_bytes())
            proof = NeighborLaw(json.loads((BASE / f"{name}.json").read_bytes())).summary
            self.assertEqual(proof["maximum_ratio"], check["max_quotient"])
            self.assertLess(Fraction(proof["maximum_ratio"]), 1)
            self.assertEqual(proof["vertices_per_selected"], check["ratio"])
            self.assertEqual([proof["states"], proof["transitions"], proof["edge_pools"]], [1170, 32032, 691])
            self.assertEqual(proof["finite_matching_status"], "UNKNOWN")

    def test_rejects_malformed_and_weakened_certificates(self):
        for key in ("weight", "transfers", "cells"):
            for action in ("drop", "duplicate", "change", "bool", "zero", "wrong"):
                data = deepcopy(self.doc)
                row = data[key][0]
                if action == "drop":
                    data[key].pop()
                if action == "duplicate":
                    data[key].append(row)
                if action == "change":
                    row[-1] *= 10000
                if action == "bool":
                    row[-1] = True
                if action == "zero":
                    row[-1] = 0
                if action == "wrong":
                    row[0] = []
                with self.subTest(key=key, action=action), self.assertRaises(ValueError):
                    NeighborLaw(data)
        for key, value in (("schema", "not-v1"), ("a", 0), ("n", 0), ("e", 1), ("n", False)):
            with self.assertRaises(ValueError):
                NeighborLaw({**self.doc, key: value})

    def test_layout_and_sampling(self):
        for n in (1, 3, 5, 9, 15, 21, 33, 75, 201, 3003, 10**38+1):
            layout = self.law.layout(n)
            directed, kinds = Counter(), Counter()
            for u, i, j, h, count in layout["refined"]:
                kind = self.doc["cells"][u][0]
                kinds[kind] += count
                for c, v in zip(PORTS[kind], (i, j, h), strict=True):
                    self.assertGreater(count, 0)
                    directed[c, u, v] += count
            for (c, u, v), count in directed.items():
                self.assertEqual(count, directed[c.swapcase(), v, u])
            self.assertEqual([kinds[i] for i in range(8)], [*layout["inventory"], n])
            self.assertEqual(layout["finite_matching_status"], "UNKNOWN")
            if n > 10000:
                continue
            graph = self.law.sample(n, 348)
            self.assertEqual(graph["inventory"], layout["inventory"])
            view = verify_graph(graph, complete=True)
            self.assertEqual(sum(view.counts[i] for i in (1, 3, 5)), n)
        self.assertEqual(self.law.sample(15, 348), self.law.sample(15, 348))
        self.assertNotEqual(self.law.sample(333, 348), self.law.sample(333, 349))
        for bad in (0, 2, -1, True, 1.0, "1"):
            with self.assertRaises(ValueError):
                self.law.layout(bad)

    def test_cli_writes_new_files_only(self):
        with tempfile.TemporaryDirectory() as work, redirect_stderr(StringIO()), redirect_stdout(StringIO()):
            loc = Path(work)
            data = loc / "source.json"
            original = (BASE / "near1.json").read_bytes()
            data.write_bytes(original)
            base = ["turn-law", "--input", str(data)]
            self.assertEqual(main(base), 0)
            for args in (["--output", str(data)], ["--seed", "4"],
                         ["--graph-output", str(loc / "x")], ["--selected", "2"]):
                self.assertEqual(main(base+args), 2)
            receipt = loc / "receipt.json"
            graph = loc / "graph.json"
            layout = loc / "layout.json"
            run = base + ["--selected", "15", "--output", str(receipt),
                          "--graph-output", str(graph), "--layout-output", str(layout)]
            self.assertEqual(main(run), 0)
            self.assertEqual(main(run), 2)
            self.assertEqual(data.read_bytes(), original)
            audit = json.loads(receipt.read_bytes())
            self.assertEqual(audit["rounded"]["finite_matching_status"], "UNKNOWN")
            self.assertEqual(audit["rounded"]["inventory"], [4, 5, 6, 5, 2, 5, 4])
            self.assertEqual(json.loads(layout.read_bytes()), self.law.layout(15))
            self.assertEqual(json.loads(graph.read_bytes()), self.law.sample(15, 0))


class JointLawTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = json.loads((JOINT / "packet.json").read_bytes())
        cls.law = NeighborLaw(cls.doc)

    def test_independent_ordered_pair_audit(self):
        expected = json.loads((JOINT / "checked.json").read_bytes())
        result = self.law.summary
        self.assertEqual(result["schema"], "portsearch-joint-law-audit-v1")
        self.assertEqual(result["finite_matching_status"], "UNKNOWN")
        for key, external in (("states", "ordered_rows"), ("transitions", "ordered_arcs"),
                              ("edge_pools", "pools"), ("prices", "prices"), ("cells", "cells"),
                              ("refined_types", "vertex_types"), ("maximum_ratio", "largest_ratio"),
                              ("vertices_per_selected", "ratio")):
            self.assertEqual(result[key], expected[external])
        self.assertEqual(result["inventory"], expected["limit_profile"][:-1])

    def test_corruption_and_schema_separation(self):
        rows, prices = self.doc["vertices"], self.doc["price"]
        balance = [[*rows[i][:-1], rows[i][-1] + delta] for i, delta in enumerate((1, -1))]
        for name, changes in (
            ("foreign", {"schema": "e091-fano-v1"}), ("extra", {"weight": []}),
            ("wrong count", {"e": self.doc["e"] - 1}), ("missing", {"vertices": rows[:-1]}),
            ("duplicate", {"vertices": [rows[1], *rows[1:]]}),
            ("bad neighbor", {"vertices": [[0, 0, *rows[0][2:]], *rows[1:]]}),
            ("bad side", {"vertices": [*balance, *rows[2:]]}),
            ("bool", {"vertices": [[*rows[0][:-1], True], *rows[1:]]}),
            ("missing price", {"price": prices[:-1]}), ("zero price", {"price": [0, *prices[1:]]}),
            ("bool price", {"price": [True, *prices[1:]]}),
            ("failed inequality", {"price": [1, *prices[1:]]}),
        ):
            with self.subTest(name=name), self.assertRaises(ValueError):
                NeighborLaw(self.doc | changes)

    def test_same_pool_counts_do_not_license_product_law(self):
        # Restore independent choices at one cell, preserving every one-slot
        # margin. Scale the entire measure so that no rational rounding is needed.
        cell = 4
        scale = self.law.mass[cell] ** 2
        doc = {k: self.doc[k] * scale for k in ("n", "a", "e")}
        rows = []
        for s, x, y, z, amount in self.doc["vertices"]:
            if s == cell:
                amount = 1
                for c, t in zip(self.law.neighbors[s], (x, y, z), strict=True):
                    amount *= self.law.mates[s, c][t]
            else:
                amount *= scale
            rows.append([s, x, y, z, amount])
        with self.assertRaisesRegex(ValueError, "strict inequality"):
            NeighborLaw(self.doc | doc | {"vertices": rows})

    def test_same_turns_can_require_different_layouts(self):
        # A signed cube trade preserves all two-slot marginals. Both certificates
        # must pass, but the last rounding stage must honor the supplied triple.
        rows = []
        for s, x, y, z, amount in self.doc["vertices"]:
            if s == 4 and x in (63, 64) and y in (18, 19) and z in (18, 21):
                amount += 100000 * (-1) ** ((x == 63) + (y == 18) + (z == 18))
            rows.append([s, x, y, z, amount])
        other = NeighborLaw(self.doc | {"vertices": rows})
        self.assertEqual(self.law.summary["maximum_ratio"], other.summary["maximum_ratio"])
        n = self.doc["n"] + 3
        self.assertNotEqual(self.law.layout(n)["refined"], other.layout(n)["refined"])

    def test_joint_layouts(self):
        for case in json.loads((JOINT / "controls.json").read_bytes())["layouts"]:
            layout = self.law.layout(case["selected"])
            raw = json.dumps(layout["refined"], separators=(",", ":")).encode()
            self.assertEqual(sha256(raw).hexdigest(), case["table_sha256"])
            self.assertEqual(layout["inventory"], case["profile"])
            self.assertEqual(layout["schema"], "portsearch-joint-layout-v1")

    def test_samples_preserve_split_incidence(self):
        # Reconstruct the split center triples from the contracted graph. A
        # mere check of vertex counts or even individual port counts misses
        # a sampler that forgets the correlation across the three spokes.
        for n in (3, 15, 333, 3003):
            view = verify_graph(self.law.sample(n, 671), complete=True)
            vertices = []
            expected = Counter()
            for s, i, j, k, count in self.law.layout(n)["refined"]:
                kind = self.law.cells[s][0]
                if kind == 7:
                    expected[s, i, j, k] += count
                else:
                    ports = dict(zip(PORTS[kind], (i, j, k), strict=True))
                    vertices.extend([(s, ports)] * count)
            observed = Counter()
            for u, (cell, ports) in enumerate(vertices):
                if "A" in ports:
                    b, c = view.adj[u][:2]
                    self.assertEqual(vertices[b][1]["B"], ports["A"])
                    self.assertEqual(vertices[c][1]["C"], ports["A"])
                    observed[ports["A"], cell, vertices[b][0], vertices[c][0]] += 1
                for letter, label in (("w", 6), ("z", 2)):
                    if letter in ports:
                        v, target = vertices[view.adj[u][label]]
                        self.assertEqual((ports[letter], target[letter.upper()]), (v, cell))
            self.assertEqual(observed, expected)

    def test_cli_rejects_before_writing(self):
        with tempfile.TemporaryDirectory() as work, redirect_stdout(StringIO()), redirect_stderr(StringIO()):
            base = Path(work)
            graph, layout, receipt = (base / name for name in ("graph", "layout", "audit"))
            args = ["turn-law", "--selected", "15", "--layout-output", str(layout),
                    "--graph-output", str(graph), "--seed", "927", "--output", str(receipt)]
            broken = base / "broken"
            broken.write_text(json.dumps(self.doc | {"price": [1, *self.doc["price"][1:]]}))
            self.assertEqual(main(args + ["--input", str(broken)]), 2)
            self.assertFalse(any(p.exists() for p in (graph, layout, receipt)))
            self.assertEqual(main(args + ["--input", str(JOINT / "packet.json")]), 0)
            self.assertEqual(json.loads(layout.read_bytes()), self.law.layout(15))
            sample = json.loads(graph.read_bytes())
            self.assertEqual(sample, self.law.sample(15, 927))
            view = verify_graph(sample, complete=True)
            self.assertEqual(len(view.types), 31)
            self.assertEqual(json.loads(receipt.read_bytes())["rounded"]["finite_matching_status"], "UNKNOWN")


if __name__ == "__main__":
    unittest.main()
