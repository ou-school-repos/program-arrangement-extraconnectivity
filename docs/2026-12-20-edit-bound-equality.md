# Equality in the edge--vertex edit bound

**Status (2026-12-20): classified for `k = 2`, `N >= 3`; open for `k >= 3`.**
Proof: `prop:a2-equality` in `paper3/sections/stability.tex` and
`proofs/Arrangement/A2Equality.lean`. Computer checks: all of `A(3,2)`,
`A(4,2)`, `A(5,2)`, `A(3,3)`, `A(4,3)` with `bin/scan_edit_equality`.

## The reduction

Write `N = n-k+1`, `f_L = |S cap L|` and

```text
D_mid(S) = sum_L [(f_L-1)(N-f_L) - floor(N/2) min(f_L-1, N-f_L)].
```

`Psi(S) = sum_L (f_L-1)(N-f_L)` over occupied lines (`psi_eq_sum_lines`), so

```text
Psi(S) = D_mid(S) + floor(N/2) * sum_L min(f_L-1, N-f_L).
```

This is `Arrangement.Incidence.psi_eq_midlineDeficit_add` in Lean. Hence for
`N >= 2`, equality in

```text
floor(N/2) |S xor (T u I)| + D_mid(S) <= Psi(S)
```

forces `|S xor (T u I)| = sum_L min(f_L-1, N-f_L)`
(`card_symmDiff_eq_sum_min_of_edit_bound_eq`), and with

```text
d(S) = min over T (union of full lines), I (line-independent) of |S xor (T u I)|
L(S) = sum_L min(f_L-1, N-f_L),
```

the bound is attained exactly when `d(S) = L(S)`.

This is equality in the `Psi` bound. The bound
`floor(N/2) d <= |boundary_E| - |boundary_V|`, without `D_mid`, has the stronger
equality condition; its slack is

```text
X(S) + D_mid(S) + floor(N/2) (L(S) - d(S)),
```

where `X = cross_collisions` is the excess of coordinate-wise boundary
incidences over external neighbors. Since all terms are nonnegative, exact
equality needs `X(S) = 0`, `D_mid(S) = 0` and `d(S) = L(S)` simultaneously.

## The family `T u I`

`T u I` is **not** the family of sets meeting every line in `0`, `1` or `N`
words. In `A(4,2)` (`N = 3`), `T` = a full line and `I = {(1,2)}` gives a set
meeting a column in two words. The correct description:

```text
F = T u I  <=>  F minus the union of the full lines contained in F
                is line-independent.
```

(The maximal `T` contains any other, so one direction is immediate from `I`
being line-independent; the other takes `T` maximal.) The scanner checks this
exhaustively: it agrees on all `4096` sets of `A(4,2)` and all `1048576` sets of
`A(5,2)`, with `1245` and `18221` seeds respectively. The BFS seeds `T | I`
directly, so the computed `d(S)` never depended on the wrong wording.

## Data

`bin/scan_edit_equality n k` (exhaustive over all subsets):

| graph    | `N` |     sets | equality | `d < L` | `d > L` |
| -------- | --: | -------: | -------: | ------: | ------: |
| `A(3,2)` |   2 |       64 |       64 |       0 |       0 |
| `A(4,2)` |   3 |     4096 |      523 |    3573 |       0 |
| `A(5,2)` |   4 |  1048576 |    11726 | 1036850 |       0 |
| `A(3,3)` |   1 |       64 |       64 |       0 |       0 |
| `A(4,3)` |   2 | 16777216 |      all |       0 |       0 |

`d > L` never occurs, as the theorem requires. For `N <= 2` every set has
equality: every line has at most two words, so every `S` is admissible and
`L(S) = 0`.

## Exact equality in the edge--vertex theorem

`bin/scan_edit_equality n k --exact-gap` also tests `X(S) = 0` and
`D_mid(S) = 0`:

| graph    | `d = L` | exact (`X = D_mid = 0`) | `d = L` but `X > 0` |
| -------- | ------: | ----------------------: | ------------------: |
| `A(4,2)` |     523 |                      52 |                 471 |
| `A(5,2)` |   11726 |                     142 |               11584 |

So `d(S) = L(S)` is far from exact equality. In both graphs every excluded set
has `X > 0` and `D_mid = 0`; the latter is forced for `N <= 4`, where
`(f-1)(N-f) = floor(N/2) min(f-1, N-f)` for every `1 <= f <= N`. `D_mid` can be
positive only from `N = 5` (`f = 2` gives `3 - 2 = 1`), and no graph with
`N >= 5` has at most 25 vertices, so the scans cannot separate the two terms.
For example the double star `S = {(0,1),(0,2),(0,3),(2,1),(3,1)}` in `A(5,2)`
has `L(S) = d(S) = 2` but `X(S) > 0`.

## Exact locus on `A(n,2)`

For `k = 2` and `N >= 3`, the bound without `D_mid` is attained exactly by:

```text
empty, all of V, singletons, opposite pairs {(i,j),(j,i)},
one full line, one-line midpoint cliques of size floor((N+1)/2) or ceil((N+1)/2).
```

With `D_mid` on the left, as in `thm:edit-sharp`, every subset of one line is
allowed; the two lists agree for `N <= 4`.

`bin/scan_edit_equality n 2 --exact-gap` checks it exhaustively: on `A(4,2)` the
family has `52` sets, the exact locus is the same `52`, and `0` exact sets are
outside it; on `A(5,2)` both are `142` with `0` outside. The counts also match
the direct count: `A(4,2)` gives `1+1+12+6+8+24`, `A(5,2)` gives
`1+1+20+10+10+60+40`. For `N <= 4` (`n <= 5`) `D_mid = 0` identically, so there
the exact locus is just `X = 0` and `d = L`.

## What the data rules out

Throughout this section "equality" means `d(S) = L(S)`.

- **"At most one partial line."** In `A(4,2)`, the profile with one `2`-line is
  all equality, but profiles with two `2`-lines are mixed (for example
  `1,1,1,1,1,1,2,2`: 24 of 108).
- **Star forests.** Interpret `S subset A(n,2)` as a bipartite graph between
  rows and columns. After deleting the edges on full lines, every equality set
  in `A(4,2)` has all components stars, but 1850 such sets are strict; in
  `A(5,2)`, 1740 equality sets are not of this form.
- **Per-line optimality is not enough.** In `A(4,2)` take
  `S = {(0,1),(2,1),(2,3)}` (a path). Row `2` and column `1` both hold two
  words, so `L(S) = 1 + 1 = 2`; choosing `I = {(0,1),(2,3)}` keeps one word on
  each of those lines and removes `(2,1)` once, so `d(S) = 1`. One edit serves
  two lines at once.

The last point is the obstruction: a word lies on `k` lines, so an edit can
count toward several line minima. Equality is a global condition on how the
optimal edit distributes over the lines, not a local one.

## Known sufficient conditions

- `S` admissible (a seed): then `d(S) = L(S) = 0`, but `X(S)` need not vanish,
  so this is not sufficient for exact equality.
- `S` contained in one line: this is the sharpness theorem (`edit_bound_sharp`,
  already in Lean).

## Open

For `k >= 3`, characterize the sets with `d(S) = L(S)` and with exact equality.
For every `k`, describe the near-equality sets (the paper, Section "Questions
for the edge--vertex program").
