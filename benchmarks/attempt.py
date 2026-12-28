import inspect
import json
import math
import sys
import time
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from engines import Assignment

from portsearch import matching as mod

name, k, stem = sys.argv[1:]
k = int(k)
out = Path(stem)
out.mkdir(parents=True)
t0 = time.monotonic()
last = t0


def pulse(i, s, policy):
    global last
    now = time.monotonic()
    if now - last >= 20 or now - t0 >= 1800:
        last = now
        record = dict(s, policy=policy, stats={"models": i}, audit=None)
        tmp = out / "temp"
        tmp.write_text(json.dumps(record, separators=(",", ":")))
        tmp.replace(out / "checkpoint.json")
        with (out / "history.jsonl").open("a") as f:
            print(
                json.dumps(
                    dict(
                        seconds=now - t0,
                        models=i,
                        cuts=len(s["cuts"]),
                        candidates=len(s["candidates"]),
                        rules=len(s["rules"]),
                    )
                ),
                file=f,
            )
        if now - t0 >= 1800:
            (out / "estimate.txt").write_text(
                "Over 30 minutes. ETA is not identifiable. Guard overlap and unknown number of remaining models prevent extrapolation.\n"
            )
            return True
    return False


def generator(Solver, solver, clauses):
    return (
        Assignment(name, 3 * k, clauses)
        if name in ("z3", "highs", "cpsat")
        else Solver(name=solver, bootstrap_with=clauses)
    )


# No edits to the checkout. Only instrument the model loop and select the generator.
src = inspect.getsource(mod.run)
old = "backend = resources.enter_context(Solver(name=solver, bootstrap_with=clauses))"
assert src.count(old) == 1 and src.count("for _ in range(max_models):") == 1
src = src.replace(
    old, "backend = resources.enter_context(generator(Solver,solver,clauses))"
)
src = src.replace(
    "for _ in range(max_models):",
    "for iteration in range(max_models):\n            if pulse(iteration,result,policy): break",
)
src = src.replace('policy = {"solver": solver,', 'policy = {"solver": display,')
env = dict(
    vars(mod),
    pulse=pulse,
    generator=generator,
    display=("cadical300" if name == "support" else name),
)
exec(src, env)
engine = name if name not in ("z3", "highs", "cpsat", "support") else "cadical300"
record = env["run"](
    mod.MatchingProblem.uniform(k),
    max_models=math.factorial(3 * k) ** 4 + 1,
    solver=engine,
    oracle="closure",
    max_conflicts=2147483647,
    support_bounds=name == "support",
)
(out / "proof.json").write_text(json.dumps(record, separators=(",", ":")))
print(json.dumps({key: record[key] for key in ("audit", "policy", "stats")}, indent=2))
