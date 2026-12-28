# Full-domain measurements

The input has seven equally populated types, the original marking, no fixed edges, all connectivity classes and no additional girth restriction. Each method must account for every labelled assignment and check its evidence. No measurement starts from a partially completed graph.

## Seven vertices

[All 55 observations](k1.csv) come from five shuffled rounds on a Ryzen 7 5700X. Each run used a fresh process pinned to one logical CPU. The seconds column includes startup, library imports, search, proof checking and persistence. The wall column records GNU time inside the outer driver. All configurations excluded every assignment and their saved evidence was checked again.

The median was 0.146 s for Portsearch and 0.665 s for the fastest alternative, CaDiCaL 3.0 with additional support bounds. The ratio of medians was 4.55. Portsearch could discharge 720 assignments by counting prohibited w/z cycles and 576 by internal exclusions, without individual extension jobs. Startup costs matter at this size.

## Twenty-one vertices

[Current runs](k3.csv) use GNU time wall seconds. The one-worker Portsearch and ten single-threaded external configurations ran concurrently on separate logical CPUs, sharing hardware. Each alternative had a 30-minute search window plus final checking. All ten retained a frontier of unexplored assignments. A zero retained-candidate count says nothing about that frontier. Times of unfinished runs are lower bounds on completion time. Each verified exclusion can cover many assignments and these sets overlap, so the remaining number of proposals and the completion time are unknown.

The eight-worker runs were measured separately. The [compact summaries](verified-runs.json) include an earlier eight-worker best and two current runs. All three cover the same inventory and reproduce the same audit digest. Differences in background load, Python optimization and scheduling prevent a controlled estimate of parallel scaling. Replay performed again after each run is outside the reported times. These summaries identify results. To regenerate proof streams and check them, use the commands in the [main README](../README.md).

The exclusion uses the mathematical support bounds in [Nielsen and Soelberg, Theorem 1.4](https://mathdept.byu.edu/~pace/KaplanskyConjecture_web.pdf#page=2). The executable checker takes that theorem as input.

## What was compared

Portsearch uses domain-specific symmetry handling and algebraic pruning. The alternatives use external proposal engines plus the Portsearch matching oracle and independent checker. The comparison measures these systems as configured, including the cost of the different encodings and checks.

- Six [PySAT](https://pysathq.github.io/docs/html/api/solvers.html) configurations used CaDiCaL 1.9.5 and 3.0, MapleSAT, MapleChrono, MiniSat 2.2 and Glucose 4.2. A seventh enabled additional support bounds with CaDiCaL 3.0.
- [Z3](https://theory.stanford.edu/~nikolaj/programmingz3.html) and [OR-Tools CP-SAT](https://developers.google.com/optimization/cp/cp_solver) used four permutations of integer variables with distinct values. [HiGHS](https://highs.dev/) used four binary assignment matrices. See the [adapter code](engines.py).
- All external generators received the same checked blocking constraints from the matching engine with closure enabled. Exhaustion was independently tested using a Boolean cover proof produced by CaDiCaL and checked by drat-trim. The one-worker test results include the time spent in the wrappers. The timing data is descriptive, with one trial per method at 21 vertices.

The optional [comparison driver](attempt.py) takes an engine, k and a new output directory. Example for seven vertices from the repository root, after installing the SAT extra and drat-trim:

```bash
.venv/bin/python benchmarks/attempt.py cadical300 1 runs/cadical-seven
```

For Z3, CP-SAT and HiGHS the additional packages used were z3-solver 5.5.0.0, ortools 9.15.6755 and highspy 1.16.1, respectively. Use one thread in numerical libraries. The driver writes checkpoints during longer runs and stops proposing new matches after 30 minutes. Use the normal solve command for the native system.
