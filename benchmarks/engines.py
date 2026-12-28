"""Non-SAT generators for a uniform matching problem. All ids are one-based."""


class Assignment:
    def __init__(self, name, n, clauses):
        self.name = name
        self.n = n
        self.rows = 4 * n
        self.vars = list(range(4 * n))
        # Verify the encoding contract: 4 row/column permutation matrices.
        groups = [tuple(i * n + j + 1 for j in range(n)) for i in self.vars]
        groups.extend(
            tuple(m * n * n + j * n + i + 1 for j in range(n))
            for m in range(4)
            for i in range(n)
        )
        import itertools

        expected = {tuple(g) for g in groups} | {
            (-i, -j) for g in groups for i, j in itertools.combinations(g, 2)
        }
        assert {tuple(t) for t in clauses} == expected
        if name == "z3":
            import z3

            self.z = z3
            self.s = z3.Solver()
            self.x = [z3.Int("a%d" % i) for i in self.vars]
            for v in self.x:
                self.s.add(v >= 0, v < n)
            for i in range(4):
                self.s.add(z3.Distinct(self.x[n * i : n * (i + 1)]))
        elif name == "cpsat":
            from ortools.sat.python import cp_model as cp

            self.cp = cp
            self.m = cp.CpModel()
            self.s = cp.CpSolver()
            self.s.parameters.num_search_workers = 1
            self.x = [self.m.new_int_var(0, n - 1, "a%d" % i) for i in self.vars]
            for i in range(4):
                self.m.add_all_different(self.x[n * i : n * (i + 1)])
        elif name == "highs":
            import highspy as hi

            self.hi = hi
            self.s = hi.Highs()
            self.s.setOptionValue("output_flag", False)
            self.s.setOptionValue("threads", 1)
            self.x = self.s.addVariables(
                4 * n * n, lb=0, ub=1, type=hi.HighsVarType.kInteger
            )
            for group in groups:
                self.s.addConstr(sum(self.x[j - 1] for j in group) == 1)
        else:
            raise ValueError(name)
        self.calls = 0

    def conf_budget(self, n):
        pass

    def add_clause(self, c):
        assert all(t < 0 for t in c) and c
        loc = [divmod(-t - 1, self.n) for t in c]
        assert len(set(i for i, j in loc)) == len(loc)
        if self.name == "z3":
            self.s.add(self.z.Or([self.x[i] != j for i, j in loc]))
        elif self.name == "cpsat":
            self.m.add_forbidden_assignments(
                [self.x[i] for i, j in loc], [[j for i, j in loc]]
            )
        else:
            self.s.addConstr(sum(self.x[-t - 1] for t in c) <= len(c) - 1)

    def solve_limited(self):
        self.calls += 1
        if self.name == "z3":
            ans = self.s.check()
            if ans == self.z.unsat:
                return False
            if ans != self.z.sat:
                return None
            m = self.s.model()
            self.row = [m[v].as_long() for v in self.x]
        elif self.name == "cpsat":
            ans = self.s.solve(self.m)
            if ans == self.cp.INFEASIBLE:
                return False
            if ans not in (self.cp.OPTIMAL, self.cp.FEASIBLE):
                return None
            self.row = [self.s.value(v) for v in self.x]
        else:
            self.s.run()
            ans = self.s.getModelStatus()
            if ans == self.hi.HighsModelStatus.kInfeasible:
                return False
            if ans != self.hi.HighsModelStatus.kOptimal:
                return None
            idx = [i for i, v in enumerate(self.s.getSolution().col_value) if v > 0.5]
            assert [i // self.n for i in idx] == self.vars
            self.row = [i % self.n for i in idx]
        for i in range(4):
            assert sorted(self.row[i * self.n : (i + 1) * self.n]) == list(
                range(self.n)
            )
        return True

    def get_model(self):
        return [i * self.n + j + 1 for i, j in enumerate(self.row)]

    def accum_stats(self):
        return {"calls": self.calls}

    def __enter__(self):
        return self

    def __exit__(self, *args):
        pass
