# Does `κ^(h)` already hold at `m = h`?

**Status (2026-12-19): conjecture, small scans only.** Paper 3 proves

    κ^(h)(A(n,k)) = (h+1)(k−1)m + m − h,   m = n−k,

for `m ≥ min{M_Q, M_lin}`, with `M_lin` of order `k³B`, `B = k+(k−1)h`.
Conjecture: it holds for all `m ≥ h`, `k ≥ 3`, `h ≥ 2`.

## Reduction

For a set `C` of `R` words, `|∂_V C| = (m+1)U − kR − X` (`U` occupied lines
summed over directions, `X` cross collisions). So the lower bound needs, for
every non-clique `C` of minimum degree `≥ h`,

    (m+1)(U−B) ≥ X + k(R−h−1).

## Scan

`src/scan_restricted_threshold.cpp`, e.g.
`bin/scan_restricted_threshold 6 3 3 8`.

| `n k h` | sizes | smallest non-clique boundary | formula |
| ------- | ----- | ---------------------------: | ------: |
| 5 3 2   | ≤ 8   |                     12 (tie) |      12 |
| 6 3 2   | ≤ 7   |                           20 |      19 |
| 6 3 3   | ≤ 8   |                     24 (tie) |      24 |
| 6 4 2   | ≤ 7   |                           20 |      18 |
| 7 4 2   | ≤ 6   |                           32 |      28 |
| 7 4 3   | ≤ 8   |                           44 |      36 |
| 7 3 4   | ≤ 8   |                           46 |      40 |

No set went below the formula. Only small connected sets are covered, and the
other side of the cut is not checked.

Both ties have `X = 0`: the 4-cycle `012 412 432 032` in `A(5,3)` (`U = 8`) and
the 3-cube in `A(6,3)` (`U = 12`). So at `m = h` the inequality is tight on
disjoint-symbol boxes, and a better collision bound alone cannot reach `m = h`.
The current proof also uses the size cap, which needs `m ≥ 10B`.
