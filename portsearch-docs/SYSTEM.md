# Mathematical contract and search algorithm

## 1. The finite objects

The signed alphabet is

```text
0=x, 1=y, 2=z, 3=y^-1, 4=x^-1, 5=z^-1, 6=w, 7=w^-1
inverse = (4,3,5,1,0,2,7,6)
```

The seven allowed outgoing-port sets are:

| Type | Ports |
|---|---|
| 0 | 2,4,6 |
| 1 | 0,1,4,5 |
| 2 | 3,4,7 |
| 3 | 0,1,2,3 |
| 4 | 2,5,7 |
| 5 | 0,1,6,7 |
| 6 | 3,5,6 |

A dimension is `(k,g)`: exactly `k` vertices of each type, positive odd `k`,
connectedness, and minimum undirected girth `g`. Each positive port is matched
to one inverse port. There are `7k` vertices and `12k` edges. Girth one imposes
no additional restriction. A loop has length one; two distinct parallel
edges form a cycle of length two.

Connectedness and uniformity are declared restrictions. The engine does not
silently promote a result to disconnected graphs, unequal inventories,
another marking, or a smaller girth.

For a complete graph, choose rooted path labels `q_v` and kill all closed
graph-path labels in the free group on `x,y,z,w`. This defines the graph group.
The root choice and spanning tree do not affect its normal relation subgroup.

Let `T_i` denote the sum of the vertex potentials of type `i` over F2, and set

```text
U = T1 + T3 + T5
P = T3 + T4 + T5 + T6
Q = T1 + T4 + T6
V = T0 + T5 + T6
S = T2 + T4 + T5.
```

The actual port matchings give

```text
(P+Q)x = Q+V+S
(P+Q)y = P+S
(P+V)z = Q
Vw = S.
```

Writing `B=1+x+y`, elimination yields

```text
V=UB, S=UBw, P=U(y+Bw), Q=U[y+B(1+w)]z
U[x+yz+B(1+w)(1+z)] = 0.
```

The bracket expands to

\[
D=1+y+z+w+xw+yw+xz+wz+xwz+ywz.
\]

Thus `UD=0` in the actual graph group. Since `k` is odd,
`augmentation(U)=3k mod 2=1`, so `U` is nonzero. Its support is at most `3k`,
not necessarily equal to `3k`. The engine does not infer `D≠0`.

The success property whose necessary conditions we use is

\[
\mathcal S(\Gamma)=
  \bigl(G_\Gamma\text{ is torsion-free}\bigr)\land(D\ne0).
\]

Every algebraic rejection proves `not S`. It need not exhibit a specific
nonidentity torsion element: a rejected group could instead be torsion-free
with `D=0`.

## 2. Four universal word-action obstructions

If `h` has infinite order, right multiplication by `1+h` is injective on
finite-support group algebra elements. Indeed, `A(1+h)=0` makes coefficients
constant on each infinite right-cyclic orbit, hence zero. A nonzero binomial
is therefore regular in a torsion-free group algebra.

In a successful odd B graph, none of

\[
z,\quad w,\quad xy^{-1},\quad xz^{-1}y^{-1}
\]

can satisfy `r^e=1` for any positive `e`, including one. Torsion-freeness
would force `r=1`, and:

1. `z=1` gives `D=x+y`, a nonzero regular binomial.
2. `w=1` gives `D=x+yz`, again a nonzero regular binomial.
3. `x=y` gives `D=(1+y+w)(1+z)`. If `z=1`, then `D=0`;
   otherwise cancel the regular right binomial. The preceding product with
   `U` has augmentation one and cannot be zero.
4. `x=yz` gives `D=(1+x+y)(1+w)(1+z)`. A trivial `w` or `z`
   makes `D=0`; otherwise cancel both regular binomials and use augmentation.

Finite free-group-algebra tests check the port-current profiles and these
identities. They supplement the argument; they do not prove the
infinite-order regularity lemma by finite experimentation.

### Incremental detection

For a fixed reduced root word `r`, following its letters defines a partial
injection `f_r` on graph vertices. Any directed cycle of length `e` is an
actual closed path labelled `r^e`.

When one physical graph edge is inserted, a newly defined `r`-path must use
that edge in some position. For each matching letter position and orientation:

1. Walk the inverse of the preceding prefix from the edge's tail.
2. This determines the only possible starting vertex.
3. Follow the entire root to check whether its path is now defined.

This examines at most `|r|` possible starts, rather than all vertices.
Repeated use of the same physical edge is allowed; candidate starts are
deduplicated.

The action graph has indegree and outdegree at most one. Its components are
paths and cycles. A rollback union-find structure detects when a new action
arc closes a cycle. The indegree/outdegree invariant and avoidance of
duplicate action arcs are essential: union-find would not detect directed
cycles correctly in an arbitrary directed graph.

For the four roots, the total word length is seven. Ordinary successful
updates therefore avoid the linear all-vertex scan. Union-by-size uses no
path compression so that rollback is exact. Producing a long cycle witness
can still cost time proportional to the witness length.

## 3. Learning rules, not just physical edge sets

Suppose a checked free-group calculation proves

\[
r_1=1,\ldots,r_m=1\quad\Longrightarrow\quad z^e=1.
\]

If a new B graph contains an `r_i`-labelled closed path for every `i`, it
fails the success property above. The paths can occur at different
vertices. A path based at `v` contributes a conjugate of its word to the
rooted presentation; killing that conjugate also kills the word.

The learned condition is

\[
\neg(L_{r_1}\land\cdots\land L_{r_m}),
\]

not the separate conditions `not L_ri`.

For example, the actual Phase43 pair

```text
r0 = 00124323
r1 = 0012432322222
```

implies `z^5=1` because `r0^-1 r1` freely reduces to `22222`.
The original graph's finite quotient is unnecessary for this universal
B-success exclusion.

### Proof language and trust boundary

`rules.py` proposes finite proof DAGs using premise, inverse, product,
conjugation, cyclic overlap, and one-occurrence generator elimination.
`verify.py` reconstructs each consequence independently. It checks causal
references, exact words, the final power, and membership of the root in the
four admitted universal classes. Input hashes and archive `PASS` labels are
provenance, not proofs.

The independent checker imports neither the graph producer, rule producer,
incremental filters, nor search engine. Validation uses explicit exceptions
and remains active with `python3 -O`.

Premises are normalized under free reduction, cyclic conjugation, and
inversion. A shared dictionary avoids rescanning the same premise for every
rule. Closed-word occurrences use the same dirty-start principle as root
actions. The first valid occurrence is enough on a monotone branch; rollback
removes it when the edge that first completed it is undone.

The database maintains an inclusion-minimal active collection of premise
sets. If one forbidden conjunction is a subset of another, the smaller one
subsumes the larger. Older proofs remain stored because past certificates
can refer to them. An already-running engine can retain redundant admitted
rules without affecting soundness.

Algebraic discovery is bounded and incomplete. Failure to derive a new rule
does not validate the candidate. Arbitrary archived quotient-dependent
clauses are not imported as universal rules.

## 4. Removing vertex-name symmetry by construction

Start at one type-zero root. Select the first unmatched port by vertex
discovery order and then signed-label order. Its target is either:

- an already discovered vertex with the required free inverse port; or
- one newly discovered vertex of an admissible type with remaining quota.

There is only one fresh-vertex choice per type, not a choice among the
names of all remaining copies. A new vertex is always connected to the
discovered component. If its frontier closes before all quotas are filled,
that prefix has no connected completion.

**Coverage argument.** Take any connected rooted graph in the declared
class. Reveal its edges in the stated port order. An unseen target can be
renamed as the next discovered vertex of its type; a seen target already has
its canonical name. This determines a permitted branch at every step.
Conversely, the completed traversal determines the rooted labelled graph.
No connected rooted isomorphism class is lost.

The group of type-preserving permutations that fixes the distinguished
type-zero root has order

\[
(k-1)!\,(k!)^6.
\]

Its action on connected labelled graphs is free: a label-preserving
automorphism fixing the root fixes every endpoint reachable by a word, hence
every vertex. Thus this is the exact naming multiplicity removed from the
unrestricted labelled enumeration when both are restricted to connected
graphs with that distinguished root. At `k=3`, the multiplicity is 93,312.
This is a combinatorial orbit statement, not a measured wall-time speedup.

Different choices of the type-zero root in an unrooted graph can still give
different rooted representatives. The engine does not claim complete
unrooted isomorphism rejection. In particular, it does not impose a graph
automorphism, circulant structure, or a covering projection onto a rejected
seven-vertex base.

## 5. Proof-directed backjumping and exact coverage

A rejection certificate is replayed against the actual partial graph.
Replay returns the physical edges needed by the proof. If their latest
insertion is at depth `d`, the entire subtree rooted at that prefix is
rejected; later unrelated decisions can be undone at once.

Replacing a visited ancestor also supersedes earlier descendant terminals.
The engine reports those prefixes; persistence replaces the covered records
and marks saved descendant candidates rejected by the same checked
certificate. It does not silently forget unresolved leaves.

Every paused dimension is represented by a prefix-free partition:

- rejected subtrees with certificates;
- structural deadends;
- complete unresolved graph leaves; and
- wholly unexplored frontier subtrees.

Independent replay reconstructs the canonical choices and checks that every
child at each internal node occurs exactly once in this partition. Missing,
extra, duplicated, or overlapping addresses are rejected. A solver flag or
work budget cannot substitute for this coverage proof.

Only an empty frontier and no unresolved leaves establish exclusion in the
declared scope. Empty frontier with unresolved leaves establishes finite
enumeration completion, not mathematical nonexistence.

## 6. Size bounds, scheduling, and durable state

Minimum degree is three. The elementary breadth-first-tree Moore bounds are

\[
n\ge1+3(2^h-1)\quad(g=2h+1),\qquad
n\ge2(2^h-1)\quad(g=2h).
\]

For odd girth, expose a breadth-first tree around a vertex. For even girth,
expose two trees around the ends of an edge. A collision before the counted
levels would produce a shorter cycle. Loops and parallel edges are handled
by their girths one and two.

Consequently, `7k` below the relevant bound rules out the **requested girth**
at that size. The program stores an exact interval certificate and skips
the whole interval without constructing its graphs. It never uses such a
bound to exclude unrestricted torsion-free groups.

The scheduler dovetails the remaining `(k,g)` dimensions. Persistent data
include:

- immutable scope/options and source fingerprint;
- admitted size frontier and round cursor;
- each dimension's frame indices and remaining search frontier;
- terminal proof records and complete unresolved graphs;
- all admitted rule proofs and the active antichain.

Updates are transactional per quantum. A process lock prevents concurrent
writers from consuming the same traversal. On resume, saved rule proofs,
snapshot/frontier agreement, and coverage are checked before using a loaded
dimension. The independent database auditor also detects missing dimensions
below the admission frontier and mismatched unresolved-candidate records.

## 7. What the implementation deliberately does not claim

- No positive torsion-freeness, asphericity, or actual-support certificate.
- No complete word-problem or finite-group-completion solver.
- No proof that the four root obstructions characterize failure.
- No guarantee that the bounded algebraic oracle finds every useful clause.
- No claim that finite budgets exclude dimensions.
- No theorem relating exclusion at one `k` to exclusion at a larger `k`.
- No practical complexity bound from the asymptotic existence argument.
- No empirical large-instance advantage from symmetry factors alone.

These are mathematical limits of the selected search and evidence, not
hidden success conditions.
