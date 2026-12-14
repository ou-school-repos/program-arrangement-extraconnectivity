# Slice induction as a proved recursion

Status 2026-12-14. This note records an analytic lower-bound recursion for
`Φ_{A(n,k)}(R)` and why its size/incidence relaxation does not reach 298 at
`A(10,5), R=26`.

## Exact slice formula

Fix a coordinate `q` of `A(n,k)`, write `m=n-k`, and let `Q_i` be the slice of
projections onto the other `k-1` coordinates at symbol `i∈[n]`:

- `a_i = |Q_i|`, `R = Σ_i a_i`;
- `P = |∪_i Q_i|` is the projection size;
- `Q_i ⊆ A(n-1,k-1)` on the alphabet `[n]∖{i}`, with boundary `∂Q_i` in that
  graph.

Then

```text
|N(S)| = (m+1)P − R + Σ_i |∂Q_i ∖ P|.
```

The first term counts neighbours obtained by changing coordinate `q` (for each
projection word `u∈P`, there are `m+1` available symbols and `r(u)` occupied
ones), and the second counts changes in the other coordinates whose target
projection lies outside `P`.

## Size relaxation and incidence refinement

For each slice, `∂Q_i ∩ P ⊆ (P-words avoiding i) ∖ Q_i`. Let `f_i` be the number
of words of `P` containing symbol `i`. Since projection words are injective
`(k-1)`-tuples,

```text
Σ_i f_i = (k-1)P,      0 ≤ f_i ≤ P-a_i (active i),      f_i ≤ P (inactive i).
```

Therefore

```text
|∂Q_i ∖ P| ≥ max(0, Φ_{n-1,k-1}(a_i) − (P − f_i − a_i)).
```

Minimising over the incidence vector `f` (closed form: fill zero-cost capacity
on inactive symbols and on negative-`c_i` active slices, then pay unit cost for
the remaining quota) gives a valid bound depending only on the slice-size
partition and `P`. The base `k=1` is `A(n,1)=K_n`, with `Φ(R)=n−R`.

`scripts/slice_induction_bound.py` evaluates this recursion.

## Results

- With the recursive bound alone, `L(A(10,5),26) = 244`.
- Even substituting the best known (model/annealing, not proved) `A(9,4)`
  profile for the slice profiles (`R=1..26`:
  `20,34,47,56,68,76,84,88,99,106,113,116,123,126,129,128,139,146, 153,156,163,166,169,168,179,186`)
  gives only **263**.
- The target is **298**, so the gap is **35** even with the best known `A(9,4)`
  values.
- Sanity checks: the recursive bound never exceeds the exact profiles; it is
  tight at `A(6,3), R=7` (25) but loses already at `A(5,3), R=5` (12 vs 14).

## Why the relaxation is not tight at R=26

The bound 263 is attained by the partition `(21,1,1,1,1,1)` with `P=21`: one
21-point slice and five singleton slices whose projections all lie in the big
slice. This configuration is feasible (the multiplicity is `6=m+1`): take a
closed neighbourhood slice `Q_1 = N[u]` in `A(9,4)` and five other slices at the
same projection `u`. Its true boundary is **300**, not 263:

- `|∂Q_1| = 180` because a radius-one ball in `A(9,4)` has boundary
  `C(4,2)·5·6 = 180`, while the best known value `Φ_{9,4}(21)=163`
  (model/annealing, not proved) is attained by a different 21-set;
- each singleton slice contributes 4 external points, not 0, because
  `|N(u) ∩ Q_1| = 16 < 20`.

So the relaxation separately assumes that a slice attains `Φ(a_i)` and that its
boundary is absorbed by `P`. These cannot happen simultaneously: the set that
absorbs a singleton's boundary must contain its closed neighbourhood, while a
minimum-boundary slice does not. Closing the gap requires a **relative
isoperimetric profile** `min |∂Q ∖ P|` over pairs `Q ⊆ P` (including incidence
data), which is richer than slice sizes. In particular, the size-only slice DP
cannot prove 298 and route 1 needs that two-level state or an LP over local
overlap types (route 2).
