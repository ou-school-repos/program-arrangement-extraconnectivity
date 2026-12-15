# A computer-assisted route to \(\Phi\_{10,5}(26)=298\)

Status: **not yet a formal proof**. The current slice argument leaves one state,
and the proof of that state is elementary once its recursion residue is
certified. The remaining foundation consists of finite graph calculations and
LP/MILP dual bounds; these have check scripts but are not yet encoded as exact
certificates in Lean.

## Target and witness

The Hamming-ball construction gives an external boundary of 298, so it remains
to prove that every 26-set in \(A(10,5)\) has boundary at least 298. Slice a set
in one coordinate. Let \(\lambda=(a_1,\ldots,a_s)\) be its nonincreasing
slice-size partition and let \(P\) be the number of distinct projections. The
exact slice identity is

```text
|N(S)| = 6P - 26 + sum_i |N(Q_i) \ P|.
```

The plain slice recursion, rooted layer bounds, and degree/label incidence
bounds give a lower bound for each state \((\lambda,P)\). The ordinary combined
bound has nine states below 298. The extra-word symbol budget raises eight of
those; the sole remaining state is

```text
(16,10), P=16, bound 296.
```

These counts are reproduced by `scripts/combined_slice_residue.py` and
independently reimplemented in `scripts/independent_bound_audit.py`; the
state-by-state comparison is `scripts/check_combined_slice_independent.py`. The
independent run compared 30,295 plain calls, 30,295 global-degree calls, 273,464
fixed-degree calls, and all 9 extra-budget calls, with zero mismatches. Its
output leaves exactly the state above.

The separately delicate `(21,1^5), P=21` configuration is included in this state
enumeration and is also covered directly by the rooted identity in
`docs/rooted-profile-analysis.md`.

## Closing `(16,10), P=16`

Here the 16-slice \(Q\) lies in \(A(9,4)\), and the 10-slice \(B\) is contained
in its projection pool. The plain recursion at \(A(9,4)\), size 16, has only one
state with bound at most 131: \((8,8),P=8\), with bound 128. The next possible
bounds are 132 and 133. This is verified by
`python3 scripts/list_low_slice_states.py 5 4 16 133`.

If \(|\partial Q|\le131\), every coordinate has exactly two symbols and \(P=8\).
The 16 points then fill the 4-dimensional binary box. The symbol pairs must be
disjoint: otherwise the box contains fewer than 16 injective words. For this
box,

```text
|N(S)| = 70 + 128 + 4 * sum_p |pi_p(B)|.
```

For a 10-subset of \(Q_4\), the sum of the four projection sizes is 40 minus the
number of induced cube edges. The edge-isoperimetric bound gives at most 15 such
edges, hence the sum is at least 25. Therefore \(|N(S)|\ge298\).

Otherwise \(|\partial Q|\ge132\). The plain recursion gives \(|\partial
B|\ge102\), and at most the six points of \(Q\setminus B\) can absorb points of
\(\partial B\). Thus

```text
|N(S)| >= 70 + 132 + (102 - 6) = 298.
```

The lower profile values used here are independently reproducible with
`scripts/list_low_slice_states.py 5 3 8 49` and
`scripts/list_low_slice_states.py 5 2 4 17`.

## What the finite certificates establish

- `scripts/check_layer_constants.py 9 4` and `... 8 3` enumerate the graph
  distance layers and check the degree, shadow, swap, and codegree facts used by
  the rooted bounds.
- `scripts/check_o3_degree_codegree_lp.py` checks the outward-boundary tables
  for the two outer layers. `scripts/verify_o3_exact_duals.py` verifies 270
  rational dual certificates using exact `Fraction` arithmetic, with no solver
  required. The solver is only needed to regenerate candidate duals.
- `scripts/check_rooted_profile_bound.py` combines those constants with the
  two-layer root count.
- `scripts/check_slice_identity.py` checks the exact slice identity on random
  sets; its proof is the direct partition of external neighbours by slice.
- `scripts/check_combined_slice_independent.py` re-derives the finite state
  arithmetic from the written formulas and compares every state with the
  production implementation.
- `scripts/regress_profile_vs_anneal.py` and
  `scripts/regress_state_bound_a105.py` are bug-finding regressions only. Their
  passing does not prove a universal inequality.

The O3 LP is a relaxation of the graph count. For a chosen set `O3`, separate
the `l` swap vertices from its `h` non-swaps. Each swap has exactly 10
H-neighbors; each non-swap has at least 17. The variables count O3 vertices by
their internal degrees and boundary vertices by how many low/high vertices meet
them. The low-side incidence balance is exact; the high-side balance is the
inequality `total high incidences >= 17*h`, so no truncation or symmetry
assumption about selected internal edges is needed. The number of low-high
internal edges is at most `h`, because swap H-neighbourhoods are disjoint. The
high-high internal edge count is at most `C(h,2)`. Finally, count wedges
centered in O3: every pair of O3-vertices has at most four common H-neighbours,
and a swap pair has none, so the total wedge count is at most
`4*(l*h + C(h,2))`. Any actual O3 and its external H-boundary therefore induce a
feasible integer point of this model. Relaxing its variables to nonnegative
reals can only lower the minimum boundary. The stored dual vectors certify lower
bounds for that relaxation; the verifier checks their signs, all coefficient
inequalities, and their objectives exactly.

## Formalized arithmetic bridge

`proofs/Arrangement/SliceArithmeticResearch.lean` proves the natural-number
arithmetic behind the incidence-allocation relaxation. In particular,
`sum_slice_residual_lower_bound` combines the exact per-slice residual identity
with the global incidence-quota inequality, yielding the sum of the baseline
residuals plus the quota overflow beyond total useful capacity. This isolates
one DP step in Lean; it does not formalize the graph-theoretic absorption
hypotheses or the finite rooted/LP tables above.

For the parameterized theorem schema, the fixed-versus-general ingredient
map, and the formalization roadmap, see `docs/general-slice-roadmap.md`.

## Remaining work before claiming a theorem

1. Audit every hypothesis in the slice and absorption inequalities against the
   written proof, not only against a second implementation.
2. Formalize the slice identity, the plain recursion, the rooted inequalities,
   and the final finite arithmetic in Lean. Until then, the result is a strongly
   checked computer-assisted proof route, not a completed formal capstone.
