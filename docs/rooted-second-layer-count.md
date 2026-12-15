# Exact second-layer shadow count

Fix a root `u` of `A(n,k)`, with `m=n-k`, and identify its `km` neighbors with
cells `(p,a)` of a `k` by `m` array: `p` is the changed coordinate and `a` is
the new symbol, chosen from the `m` symbols absent from `u`. Let `A` be a
`d`-cell subset of this array. Write

```text
r_p = number of selected cells in row p
c_a = number of selected cells in column a.
```

Then the exact size of the second-layer shadow is

```text
|N(A) ∩ L₂| = d (k-1)m - C(d,2) + Σ_p C(r_p,2) + Σ_a C(c_a,2).
```

Here `N(A) ∩ L₂` means the vertices in graph-distance layer two adjacent to at
least one member of `A`.

## Why the identity is exact

Each member of `A` has exactly `(k-1)m` neighbors in `L₂`, so there are
`d(k-1)m` incidences before identifying repeated endpoints. A layer-two vertex
is adjacent to at most two vertices of `L₁`:

- a two-new-symbol endpoint has two such predecessors, in distinct rows and
  distinct columns;
- a symbol-transfer endpoint has one such predecessor.

Thus no endpoint is counted three times. A pair of selected cells has a common
layer-two endpoint exactly when its rows and columns are both different, and
then it has exactly one. The number of such pairs is
`C(d,2) - Σ_p C(r_p,2) - Σ_a C(c_a,2)`: pairs sharing a row and pairs sharing a
column are disjoint categories because `A` is a set. Subtracting this number
from the incidence total gives the identity.

This also explains the correction terms: repeated shadow endpoints occur
precisely for pairs that differ in both coordinate and replacement symbol.

## The uniform arithmetic consequence

For any `r` nonnegative integers with sum `d`, convexity of `C(x,2)` gives
`Σ C(x,2) ≥ f_bal(r,d)`, where

```text
f_bal(r,d) = (d mod r) C(floor(d/r)+1,2)
             + (r-d mod r) C(floor(d/r),2).
```

Applying this independently to rows and columns yields the valid universal bound

```text
|N(A) ∩ L₂| ≥ d(k-1)m - C(d,2) + f_bal(k,d) + f_bal(m,d).
```

`Arrangement.RootedBoundsResearch` formalizes this arithmetic lower bound as
`bMin_le_of_rowcol`, and formalizes the balanced-binomial inequality. This
statement is enough wherever the rooted proof only needs a lower bound.

There is a distinction between this lower bound and calling it the _exact
minimum_ over all cell sets: that stronger wording also needs a proof that one
0-1 `k` by `m` matrix can attain the balanced row and column degree sequences
simultaneously for every `d`. The Lean module proves the arithmetic bound and
that balanced abstract row/column vectors attain its displayed expression; the
graph-pattern realization is a separate combinatorial lemma and is not claimed
there yet.

## Formalization target

The graph-level Lean proof can be split into two independent theorems:

1. Identify each member of `L₁` with a cell `(p,a)` and each `L₂` endpoint with
   either a one-predecessor transfer label or a two-predecessor two-symbol
   label. Prove the exact incidence-minus-overlap identity above.
2. Apply `balPairSum_le_sum_choose2` to the row and column degrees to obtain
   `BMin k m d ≤ |N(A) ∩ L₂|`.

This replaces the earlier rough estimate `d(k-1)m - C(d,2)` with the full
row/column-corrected bound uniformly in `m,k,d`, without relying on a finite
graph table.
