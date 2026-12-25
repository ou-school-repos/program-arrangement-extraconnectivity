# Coupled slicing at `k = 3`: do the slice bounds reach `m = h`?

**Status (2026-12-19): small scans only; not a proof.**

Target: `κ^(h)(A(m+3,3)) ≥ T = (2h+3)m − h` for `2 ≤ h ≤ m`. Slice along one
coordinate: `Q_s ⊆ A(m+2,2)`, `Π` their union, `P = |Π|`, `R = |S|`. From
`|∂S| = (m+1)P − R + Σ_s |B_s \ Π|`,

    |∂S| ≥ (m+1)P − R + Σ_s max(0, Φ(|Q_s|) − P + |Q_s|),

with `Φ(q)` the minimum vertex boundary of `q` words in `A(m+2,2)`. The bound
may be taken in the best of the three coordinates. It uses only `R`, `P` and the
slice sizes.

`src/scan_coupled_slicing.cpp` (`bin/scan_coupled_slicing m h limit`) checks it
on every connected non-clique set of minimum degree `≥ h` with at most `limit`
words.

| `m h limit` |  sets | sets with bound `< T` |
| ----------- | ----: | --------------------: |
| 2 2 8       |  6310 |                     0 |
| 3 2 7       | 20193 |                     0 |
| 3 3 8       |   291 |                     0 |
| 4 2 6       | 10956 |                     0 |
| 4 3 7       |   744 |                     0 |
| 4 4 8       |    24 |                     0 |

On these small sets the core bound is never needed.

## Larger sets: the slice bound alone fails

`src/scan_level_sets.cpp` (`bin/scan_level_sets m h limit`) also evaluates the
level-set bound

    |∂S| ≥ Σ_{t=2}^{m+1} |∂L_t| + Σ_{y∈Π} (m+1 − max_{N[y]} c),

with `c(y)` the number of slices containing `y` and `L_t = {c ≥ t}`. Each bound
is taken in its best coordinate. With `limit 0` it tests unions of lines,
initial segments, boxes, and the `h`-cores of 20000 random connected sets (seed
1), all with `2|S| ≤ |V|`.

| `m h`, large sets | slice bound `< T` | level bound `< T` | both `< T` |
| ----------------- | ----------------: | ----------------: | ---------: |
| 2 2               |                 4 |               150 |          0 |
| 3 2               |                 0 |                43 |          0 |
| 3 3               |                 0 |                 3 |          0 |
| 4 2               |                 0 |                13 |          0 |
| 4 3               |                 0 |                44 |          0 |
| 4 4               |                 0 |                 0 |          0 |

- The slice bound (with the true `|∂Q_s|`) misses on `A(5,3)`, `h=2`, with a set
  of `R=26`, `P=12`, five slices and `c_max=3` (bound 10, `T=12`, true boundary
  26). So the bound with `Φ` is not `≥ T` for all `S`.
- The level-set bound alone misses the ties (4-cycle, 3-cube).
- The larger of the two never missed, and neither ever exceeded the true
  boundary. A proof along these lines needs both, or something stronger.
- Choosing the coordinate with the largest `P`, or the smallest `c_max`, is not
  enough for the slice bound: both rules miss on some sets.

Small-set runs of the new script (`3 3 10`, `4 4 10`) also miss nothing with the
larger bound.

**Not covered:** `m ≥ 5`, `k ≥ 4`, and every set outside these families.

## Which bound closes each direction, by `c_max`

`c_max` depends on the slicing direction, so these counts are per direction
(three per set), with no maximizing over directions. "Slice" is the slice bound
with the true `|∂Q_s|` (the earlier lane notes call it Engine A). That is
stronger than a size-only `Φ(|Q_s|)`, which is all a proof may be able to use.

- **No direction was left open by both bounds** in any run: large sets for the
  six `m h` above, and small sets for `3 3 10` and `4 4 10`.
- **`3 ≤ c_max ≤ h`:** the slice bound alone closed every direction tested
  (`h = 3`: `c_max = 3`; `h = 4`: `c_max = 3, 4`).
- **The level-set bound was needed only at `c_max = m+1`:** 3594 directions for
  `m h = 2 2` and 130 for `3 3`, all on large sets.

The run output lists the full table (`directions with cmax=…`).

## Size-only profile on large sets

`phi` now uses the closed form of the `A(n,2)` profile
(`Claims.boundary_profile_two_small` and `_large`), so it runs on large families
too. The scanner compares it with its enumeration up to the enumeration limit.
Rerun with `limit = 0` for `(m,h)` = (2,2), (3,2), (3,3), (4,2), (4,3), (4,4):

- `max(phi, level)` misses no set. This uses slice sizes only, no true slice
  boundaries.
- `phi` alone misses 4 sets, all at (2,2) (worst `R=26`, `|dS|=26`, `T-2`
  bound).
- Per direction, not maximized over directions, neither closes 107 directions at
  (4,4) with `c_max = 2`; another direction closes each of those sets.

This is evidence on the tested families, not a proof.

The scanner also counts sets where `phi < T` and no direction has a full line
(`c_max = m+1`). That count is 0 in all six large-family runs. So on these sets
`Claims.full_line_boundary` plus the size-only bound would cover everything (the
Lean theorem states only the last coordinate). The weak spot of `phi` below
`c_max = m+1` is per direction at `c_max = 2`, so a proof cannot take an
arbitrary direction. The closed form also matches enumeration at `3 3 10`.

## Extended runs at `m = 5` (2026-12-20)

`bin/scan_level_sets m h 0` for `(m,h) = (5,2), (5,3), (5,4), (5,5)`
(`T = 33, 42, 51, 60`, 14140--19862 sets each, 0 unsound):

- `max(phi, level)` misses no set, and neither bound alone exceeds the true
  boundary.
- `phi` alone misses no set in any of the four runs.
- `level` alone misses sets at `(5,2)` (11) and `(5,3)` (32), for example
  `R=8, P=4, r=2, c_max=2` with `|dS| = 48` at `(5,3)`.
- `phi missed with no full line: 0` in every run.
- Per direction at `(5,5)`, `phi` is short in 89 directions with `c_max = 2`;
  another direction closes each of those sets.

The four runs are additional evidence for the same missing lemma, not a proof.

## The remaining lemma

Let `k = 3`, `N = m+1`, `2 <= h <= m`, and let `S subset A(m+3,3)` have minimum
degree at least `h` and contain no full line (equivalently `c_max <= m` in every
slicing direction). Then there is a slicing direction in which the size-only
slice bound is at least the target:

```text
(m+1)P - R + sum_s max(0, Phi(q_s) - P + q_s) >= (2h+3)m - h.
```

Together with `Claims.full_line_boundary` (`k=3`, full line, which gives
`|dS| >= 2m(m+1) >= T` for every `h <= m`) this would prove the `m = h` case for
`k = 3`. The scans above say the direction must be chosen; `c_max = 2` is where
an arbitrary direction can fall short. With the level-set and slice-degree
bounds added below, the single-direction bound is now certified for every
`m <= 15` by a finite check over the partition relaxation; the general-`m` lemma
is still open.

## Partition relaxation of the remaining lemma (2026-12-20)

`src/scan_partition_dp.cpp` (`bin/scan_partition_dp M [-v]`) minimizes

```text
phi = (m+1)P - R + sum_s max(0, Phi(q_s) + q_s - P)
```

over every slice-size tuple that one direction of a real set could produce:
`1 <= q_s <= min(P, (m+2)(m+1))`, at most `m+3` slices, `R = sum q_s` with
`P <= R <= mP` (no full line gives `c <= m` on every line), `R <= |V|/2`, and
`R >= 2h`. The last one holds for a non-clique set of minimum degree `>= h`: for
non-adjacent `x, y` in `S`, two words of `A(n,k)` have at most two common
neighbors, so `|S| >= 2 + (h-2) + (h-2) + 2 = 2h`. Cliques are handled
separately: a clique of size `r` lies in a line, `r >= h+1`, and its vertex
boundary is at least `(m+1-r) + 2mr >= (m-h) + 2m(h+1) = (2h+3)m - h = T`. A
fiber clique with `r <= m` has no full line, so that case is real (the scans
skip cliques). The relaxation ignores how the slice images overlap inside the
projection, so a failing `(P,R)` is a candidate shape, not a set.

For every `(P,R)` where `phi < T` the scanner checks two further necessary
conditions.

**(a) Level-set bound.** With `c` the multiplicity on `Omega = A(m+3,2)`,
`L_t = {c >= t}`, `M(y) = max_{x in N[y]} c(x)` and `l_t = |L_t|`,

```text
|dS| >= sum_{t=2}^{m+1} Phi_{m+3,2}(l_t) + sum_{y in Pi} (m+1-M(y))
```

(`docs/2026-12-19-levelset-audit.md`). Without a full line `M(y) <= m`, so the
second sum is at least `P`, and `l_t <= P` sum to `R-P`:

```text
level(P,R) = P + min sum_{t=2}^m Phi_{m+3,2}(l_t).
```

The scanner minimizes over ordered tuples, a superset of the real `l_2 >= ...`,
which only weakens the bound.

**(b) Slice degree.** A word of `Q_s` has at most `min(t-1, m+1)` neighbours
outside its slice, so its internal degree is at least
`h' = max(0, h - min(t-1, m+1))`. If `Q_s` is not a clique, two non-adjacent
words with `h'` neighbours each and at most 2 common neighbours give
`q_s >= 2h'`. Hence `q_s < 2h'` forces `Q_s` to be a line clique:
`h'+1 <= q_s <= m+1` and `|dQ_s| = q_s(m-1)+m+1` instead of `Phi(q_s)`. The
scanner runs the slice DP separately for every `t` with this replacement.

With `M = 15` all `105` rows `2 <= h <= m <= 15` have zero surviving `(P,R)`:
every base failure is closed by (a) or (b). Because the DP ranges over every
`(P,R)` that a real set can have, this is a complete certificate of the
single-direction bound for `m <= 15` (computer check; the general-`m` lemma is
still open). The base-failure windows at `h = m`, all closed, are:

| `m` | `T` | min `phi` | base failures `P` | base failures `R` | surviving |
| --: | --: | --------: | ----------------: | ----------------: | --------: |
|   2 |  12 |         8 |             5--11 |             5--22 |         0 |
|   3 |  24 |        16 |            12--20 |            32--60 |         0 |
|   4 |  40 |        29 |             4--28 |            8--105 |         0 |
|   5 |  60 |        57 |             4--36 |           10--168 |         0 |
|   6 |  84 |        76 |              4--7 |            12--13 |         0 |
|   7 | 112 |       106 |              4--8 |            14--16 |         0 |
|   8 | 144 |       130 |             4--10 |            16--19 |         0 |
|   9 | 180 |       156 |             4--11 |            18--22 |         0 |
|  10 | 220 |       197 |             4--13 |            20--27 |         0 |
|  11 | 264 |       229 |             4--14 |            22--28 |         0 |
|  12 | 312 |       263 |             4--16 |            24--31 |         0 |
|  13 | 364 |       297 |             4--17 |            26--36 |         0 |
|  14 | 420 |       343 |             4--19 |            28--38 |         0 |
|  15 | 480 |       398 |             4--20 |            30--42 |         0 |

For `m >= 6` the base window is small and starts at the degree bound: `2m <= R`,
with `R` within a few of `2m` and `P = O(m)` (at `m = 15`: `30 <= R <= 42`,
`P <= 20`); the prism `K_5 box K_2` at `(5,5)` (`P=5, R=10`, `t=2`) is closed by
(b): `h' = 4`, `q_s = 5 < 8` forces line cliques, and
`6*5 - 10 + 2*(26+5-5) = 72 >= 60`. For `m <= 5` the window reaches `|V|/2` and
is closed as well. What remains for a general proof is to show that the corner
`R = 2h + O(1)`, `P = O(m)` always satisfies (a) or (b) for `m >= 16`.
