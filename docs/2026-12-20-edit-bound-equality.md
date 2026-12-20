# Equality in the edge--vertex edit bound

**Status (2026-12-20): the reduction is proved; the classification is open.**
Computer checks: all of `A(3,2)`, `A(4,2)`, `A(5,2)`, `A(3,3)`, `A(4,3)` with
`bin/scan_edit_equality`.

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

## Admissible sets

`T u I` is exactly a set `F` meeting every line in `0`, `1` or `N` words: `T` is
the set of lines met fully and `I` the remaining words, which are
line-independent. So `d(S)` is the Hamming distance from `S` to this family.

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

## What the data rules out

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

- `S` admissible: then `d(S) = L(S) = 0`.
- `S` contained in one line: this is the sharpness theorem (`edit_bound_sharp`,
  already in Lean).

## Open

Characterize `S` with `d(S) = L(S)` (and the near-equality version asked for in
the paper, Section "Questions for the edge--vertex program"). The scans say the
answer is not any of the simple local conditions above.
