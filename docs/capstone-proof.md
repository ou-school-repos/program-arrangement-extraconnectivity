# A computer-assisted route to \(\Phi_{10,5}(26)=298\)

Status: **not yet a formal proof**. The current slice argument leaves one state,
and the proof of that state is elementary once its recursion residue is
certified. The remaining foundation consists of finite graph calculations and
LP/MILP dual bounds; these have check scripts but are not yet encoded as exact
certificates in Lean.

## Target and witness

The Hamming-ball construction gives an external boundary of 298, so it remains
to prove that every 26-set in \(A(10,5)\) has boundary at least 298. Slice a
set in one coordinate. Let \(\lambda=(a_1,\ldots,a_s)\) be its nonincreasing
slice-size partition and let \(P\) be the number of distinct projections.
The exact slice identity is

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
state-by-state comparison is `scripts/check_combined_slice_independent.py`.
The independent run compared 30,295 plain calls, 30,295 global-degree calls,
273,464 fixed-degree calls, and all 9 extra-budget calls, with zero
mismatches. Its output leaves exactly the state above.

The separately delicate `(21,1^5), P=21` configuration is included in this
state enumeration and is also covered directly by the rooted identity in
`docs/rooted-profile-analysis.md`.

## Closing `(16,10), P=16`

Here the 16-slice \(Q\) lies in \(A(9,4)\), and the 10-slice \(B\) is contained
in its projection pool. The plain recursion at \(A(9,4)\), size 16, has only
one state with bound at most 131: \((8,8),P=8\), with bound 128. The next
possible bounds are 132 and 133. This is verified by
`python3 scripts/list_low_slice_states.py 5 4 16 133`.

If \(|\partial Q|\le131\), every coordinate has exactly two symbols and
\(P=8\). The 16 points then fill the 4-dimensional binary box. The symbol
pairs must be disjoint: otherwise the box contains fewer than 16 injective
words. For this box,

```text
|N(S)| = 70 + 128 + 4 * sum_p |pi_p(B)|.
```

For a 10-subset of \(Q_4\), the sum of the four projection sizes is 40 minus
the number of induced cube edges. The edge-isoperimetric bound gives at most
15 such edges, hence the sum is at least 25. Therefore \(|N(S)|\ge298\).

Otherwise \(|\partial Q|\ge132\). The plain recursion gives
\(|\partial B|\ge102\), and at most the six points of \(Q\setminus B\) can
absorb points of \(\partial B\). Thus

```text
|N(S)| >= 70 + 132 + (102 - 6) = 298.
```

The lower profile values used here are independently reproducible with
`scripts/list_low_slice_states.py 5 3 8 49` and
`scripts/list_low_slice_states.py 5 2 4 17`.

## What the finite certificates establish

- `scripts/check_layer_constants.py 9 4` and `... 8 3` enumerate the graph
  distance layers and check the degree, shadow, swap, and codegree facts used
  by the rooted bounds.
- `scripts/check_o3_degree_codegree_lp.py` checks the outward-boundary tables
  for the two outer layers. Its current solver-based dual-bound checks are
  reproducible numerical certificates, not yet exact rational/Lean proofs.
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

## Remaining work before claiming a theorem

1. Turn the rooted-layer LP outputs into exact, checkable dual certificates
   (and make the finite layer calculations part of the proof artifact).
2. Audit every hypothesis in the slice and absorption inequalities against the
   written proof, not only against a second implementation.
3. Formalize the slice identity, the plain recursion, the rooted inequalities,
   and the final finite arithmetic in Lean. Until then, the result is a
   strongly checked computer-assisted proof route, not a completed formal
   capstone.
