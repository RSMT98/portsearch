# Portsearch

Portsearch searches for small counterexamples to Kaplansky's zero-divisor conjecture in a specific family of labelled graphs. It enumerates graphs, proves exclusions for entire branches, and checks that every branch is accounted for.

**Result.** For 21 vertices, the search excluded every one of the 17,340,121,312,772,751,360,000 labelled assignments, including disconnected graphs and loops. A second implementation checked the search evidence. The 35-vertex case is open.

## Run a search

Use Linux, Python 3.11 or later, a C++17 compiler and Boost.Multiprecision headers. On Debian or Ubuntu the compiler and headers are in the packages `g++` and `libboost-dev`. Native workers are compiled on first use.

```bash
python3 -m venv .venv
.venv/bin/python -m pip install -e .
.venv/bin/portsearch solve --k 1 --state runs/seven
.venv/bin/portsearch solve --k 1 --state runs/seven --audit-only
```

To reproduce the 21-vertex search and check its saved evidence again, use a fresh directory.

```bash
.venv/bin/portsearch solve --k 3 --workers 8 --state runs/first --output runs/first.json
.venv/bin/portsearch solve --k 3 --workers 8 --state runs/first --audit-only
```

Use a separate state directory per size. Repeat the same command to continue a partial search. A bounded pass can finish with work still pending. Inspect the remaining scope before interpreting the result. A graph that passes all current filters still requires a proof that its group is torsion-free and the second factor is nonzero.

## What the system enumerates

The positive odd parameter k gives the number of copies of each of seven vertex types. A port accepts one edge of a specified label and direction. Each of the four labels x, y, w and z has 3k outputs and 3k inputs. A complete graph therefore corresponds to four permutations, or ((3k)!)⁴ labelled assignments.

1. Build initial x/y patterns up to renaming vertices within types. The general generator combines rooted trees and directed cycles with side trees. The small k=3 implementation enumerates renamings directly.
2. Assign the remaining x/y ports. Break the work into independent subproblems and extend them with w/z edges using depth-first search with rollback.
3. Derive group relations from closed paths. For example, a z-loop forces z to be the identity, which excludes a valid counterexample in this family. Reject all completions that keep the conflicting edges.
4. Save the branches and proof steps. The verification code reconstructs the choices, checks exclusions and accounts for the number of labelled assignments represented by each branch.

The [mathematical contract](portsearch-docs/SYSTEM.md) derives the group-algebra identity and the basic exclusions. It also describes the original connected-graph search. The uniform solve entry point above includes disconnected graphs.

## Results and implementation

| Vertices | Scope | Observed time including checks |
|---|---|---|
| 7 | All 1,296 assignments | 0.146 s median, five single-worker runs |
| 21 | All (9!)⁴ assignments | 22 min 49.77 s with one worker |
| 21 | Same scope | 3 min 06.14 s with eight workers |
| 21 | Fastest recorded full run | 2 min 34.57 s with eight workers |

See the [measurement notes and raw timings](benchmarks/README.md) for the comparison with SAT, constraint programming, SMT and integer programming. These results concern this graph construction over the field of two elements. They do not rule out other constructions of the same size.

- [Command dispatch](portsearch/cli.py), [general generator](portsearch/selected.py) and [scheduler](portsearch/selected_campaign.py)
- [Depth-first search](portsearch/native/extension_search.cpp) and [independent checker](portsearch/native/extension_check.cpp)
- [Regression tests](portsearch_tests) with self-contained fixtures

## Tests

For the optional matching backend install the SAT extra and put [drat-trim](https://github.com/marijnheule/drat-trim) on PATH. The complete suite includes solver and native integration tests.

```bash
.venv/bin/python -m pip install -e '.[sat]'
.venv/bin/python -m unittest discover -s portsearch_tests -v
```
