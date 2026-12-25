# Stability of the collision maximum above the ternary range

Goal (the last open window of the slope, Problem `prob:p2-uniform-slope`(i)):
for R > 3 \* 2^(K-1) and 1 <= Delta < K log2 K,

```text
X(S) <= C_max(K, R) + C R Delta / K.
```

For larger deficits this is Corollary `cor:uniform-slope`(g). All checks below
are modes of `src/uniform_slope.cpp` or `src/cmax_family.cpp`. Section 3 is
proved (Paper 2, end of the subsection on the uniform slope); the theorem itself
is open.

## 1. The ternary-range route does not lift

Theorem `thm:smalldef` rests on Lemma `lem:u-parts`: a slicing with small excess
has its two largest slices near a power of two, so a near-optimal set is close
to an optimal one slice by slice. Above the ternary range this fails.

`pstab k Rlo Rhi` enumerates all partitions of R into parts x*0 >= x_1 >= ...
with excess t = x_0 + sum sigma_k(x_i) - sigma*(k+1)(R) and measures the l1
distance to the nearest partition with t = 0.

| k   | R      | max dist / t | example       |
| --- | ------ | ------------ | ------------- |
| 1   | 7..45  | 24           | R = 36, t = 1 |
| 2   | 13..45 | 24           | R = 38, t = 1 |
| 3   | 25..45 | 24           | R = 39, t = 1 |
| 4   | 49..56 | 8            | R = 54, t = 6 |

For K = 4 and R = 39 the optimal partitions are (21,18), (20,19), (18,18,3),
(15,12,12), (14,13,12), (13,13,13) and (12,12,12,3). Excess 1 allows
(8,8,8,8,7), at distance 24 from all of them. Near-optimal sets can have a slice
structure that no optimal set has. So a stability proof cannot go through
closeness to an optimal set. It has to bound X along every slicing.

## 2. A recursion that works for every slicing

By (eq:u-rec) and the fact that the boundary of Q_s in G[P] lies in P \ Q_s,

```text
X(S) <= sum_s X(Q_s) + sum_s min(P - a_s, a_s g),   Delta = delta_q + sum_s Delta(Q_s),
```

where g bounds the degrees of G[P]. Define F*g(1, R, D) = 0, and let F_g(K, R,
D) be the maximum over P, parts a_s <= P and D_s >= 0 with P + sum
(sigma*(K-1)(a_s) + D_s) = sigma_K(R) + D of the sum of F_g(K-1, a_s, D_s) +
min(P - a_s, a_s g), capped at R^2. Then X(S) <= F_g(K, R, Delta(S)). For D = 0
and g = infinity this is the recursion behind tau_K(R) (Proposition
`prop:u-tight`).

`frec Kmax Rmax Dmax [g]` computes F by a knapsack over the parts, with the
degree cap g = (argument) \* K. Results for R > 3 \* 2^(K-1), R <= 420, D <= 4:

| K   | no cap | cap K | cap 2K | cap 4K |
| --- | ------ | ----- | ------ | ------ |
| 2   | 1.43   | 0.94  | 1.14   | 1.14   |
| 3   | 1.35   | 0.81  | 1.29   | 1.35   |
| 4   | 1.93   | 0.57  | 1.19   | 1.85   |
| 5   | 2.40   | 0.54  | 0.96   | 1.96   |
| 6   | 2.98   | 0.39  | 0.74   | 1.46   |
| 7   | 3.48   | 0.23  | 0.48   | 1.01   |
| 8   | 3.98   | 0.16  | 0.28   | 0.65   |

The entries are max (F(K,R,D) - F(K,R,0)) K / (R D). For K = 7, 8 the range of R
is short, so those rows are weak.

- Without a degree cap, F(K, R, 1) is about R - 4 while F(K, R, 0) is about R/2.
  So the slope is about R/2, not R/K. The loss comes from small slices, whose
  boundary is charged P - a_s instead of at most a_s times a degree.
- With a cap of order K the ratio stays bounded and falls with K at these sizes.

## 3. What is proved

**Lemma 28 (degree lemma;** paper `lem:u-truedegree`**).** For every P in N^k
with p points, every degree in G[P] is at most 110 k p^(1/k) + 276 Delta(P).

Proof idea. Follow the sections of P through z, always cutting the direction
with the smallest projection. That projection is at most the average U / j, so
by Remark 27 the section sizes satisfy N\_(j-1) <= 1.5 N_j^(1-1/j) + Delta / j.
If the second term is small, u_j = N_j^(1/j) grows by at most 2^(1/(j-1)), so by
at most 2 (k/j)^0.7 in total. Since 0.7 < 1, sum u_j = O(k p^(1/k)). If the
second term is large, u\_(j-1) <= (4 Delta / j)^(1/(j-1)), and these terms sum
to O(Delta). Lemma `lem:u-truelines` turns u_j into a line length.

Check: `uniform_slope degree k 300 seed`, k = 2..7, 1500 points each, no
failures. With both constants 1 the ratio is at most 1.0.

**Lemma 29 (line count;** paper `lem:u-linecount`**).** For Q in P, X(Q) + |dQ|
<= sum_c h_c |pi_c(Q)| - k |Q|, with h_c the number of values of coordinate c on
P. Equality for a slice Q attached to a box with sides h_c.

**Proposition 30 (just above the ternary range;** paper `prop:u-justabove`**).**
Let R = 3 \* 2^(K-1) + x, 1 <= x <= 2^(K-1). Then Delta\* = Delta + x exactly,
so Theorem `thm:smalldef` gives X <= (K-3) x - 2 E(x) + 74000 (K+1)(K+1+Delta+x)
(Delta+x). For x <= 2^(K/2) / K and Delta >= 1 this gives X <= 430000 R Delta /
K. **The window is closed for these R**, and mu\* has order R / K there.

**Corollary 31 (tau is not attained;** paper `prop:u-notsharp`**).** At x = 1,
tau_K(R) = 3 \* 2^(K-2) - 1, but C_max(K, R) = O(K^2).

**The old step 3 fails in the ternary range.** It asked for F_g(K, R, 0) <=
C_max + C R / K. For R = 2^K + x with x about 2^K / K, C_max = O(R log K / K),
while any g >= K - 1 gives F_g >= 2^(K-1) - x. A degree bound charges each point
of a slice the full degree. The true boundary is smaller by the edges inside the
slice. Above the ternary range the capped form is not refuted; only the uncapped
one is (Corollary 31).

## 4. The base case with the line count

`cmax_family KMAX RMAX [K]` computes two quantities.

- fam: the best X over boxes with a slice attached (recursively) and products
  [t] x Q, all with Delta = 0. Six exact values from `cmax_exact` are put in by
  hand, because there the base is [t] x (a non-box). Example R = 20: [2] x
  ([3]^2 minus a corner) plus a [2]^2 slice. fam is a lower bound for C_max.
- sharp: the recursion with boundary term min(P - a, line count). The line count
  is maximized over the family only, over sets that fit in the smallest closed
  box of size >= P. So this is **not** a proved upper bound.

Against the exact C_max (all R from 1; the six seeds do not enter sharp):

| K   | R up to | max tau - C_max | max sharp - C_max | sharp = C_max |
| --- | ------- | --------------- | ----------------- | ------------- |
| 3   | 60      | 9               | 0                 | 60 of 60      |
| 4   | 58      | 20              | 2                 | 54 of 58      |
| 5   | 51      | 18              | 0                 | 51 of 51      |

sharp is never below C_max there. The misses are K = 4, R = 39, 56, 57 (by 1)
and 58 (by 2).

**Why sharp overshoots at R = 58.** Its best partition is (20, 20, 18). It gives
the 20-point slices their maximum X = 6 and also lets an optimal 18-point slice
lie in the same P. The two choices are made separately, although all slices lie
in one P. Exact C_max is 12, sharp is 14.

**The error doubles.** If the partition (R, R) is tight, sharp at (K+1, 2R) is
at least twice sharp at (K, R). From R = 58 this gives 14, 28, 56 at K = 4, 5,
6, while doubling the exact set gives only 12, 24, 48. If C_max also just
doubles there, sharp - C_max is a constant fraction of R, and no bound C R / K
for it can hold. Above the ternary range max (sharp - fam) K / R is 0.03, 0.14,
0.21, 0.28 for K = 3..6 (R <= 600), which is consistent with that.

## 5. The joint recursion over one shared P

**Exact formula.** Let Delta(S) = 0 and slice along the last coordinate. By the
proof of Theorem `thm:cmax`, the projection has as many points as the largest
slice, so the largest slice _is_ P and every other slice T_i lies inside P. With
a fresh symbol for each slice, a word (w, s_i) outside S is reached in the last
direction iff w is in P, and in m_i(w) other directions. Hence, exactly,

```text
X(S) = X(P) + sum_i y_P(T_i),   y_P(T) = X(T) + |boundary of T in G[P]|,
C_max(K, R) = max over P, tight partitions with largest part |P|,
              and maximum-defect T_i in P of X(P) + sum_i y_P(T_i).
```

With symbols that are not fresh some words are not vertices, so the right side
is still an upper bound. `cmax_exact joint K RMIN RMAX` computes C_max this way
and agrees with the full table for K = 3, 4 (R <= 40) and K = 5 (R <= 45).

**The coupling.** `cmax_exact trade 3 20` lists, for each value of X(P), the
best y_P(x). The only 20-point P with X(P) = 6 is two layers of [3]^2 minus a
corner plus a [2]^2 layer. The missing corner is in every layer, so P contains
no 3 x 3 x 2 box and **no maximum-defect 18-point subset at all**. Every P with
X(P) <= 5 has y_P(18) = 2. At R = 58 the partition (20, 20, 18) therefore gives
at most 5 + 5 + 2 = 12 = C_max. The size-only recursion used X(P) = 6 and an
18-point slice at once.

**An upper bound beyond the exact table.** `cmax_exact bound K R LIMIT` runs
over all maximum-defect P with at most 64 points (in dimension K - 1). It uses
y_P(x) exactly when C(|P|, x) <= LIMIT. Otherwise it uses the smaller of
C_max(K-1, x) + |P| - x and the line count of Lemma `lem:u-linecount`, where
sum_c |pi_c(T)| = sigma(x) and x / h_c <= |pi_c(T)| <= x. Larger P use sizes
only.

| K   | R   | tau | size-only recursion | joint bound | best construction |
| --- | --- | --- | ------------------- | ----------- | ----------------- |
| 5   | 116 | 46  | 28                  | **24**      | 24                |

So **C_max(5, 116) = 24**. The size-only overshoot at R = 58 is real at R = 116,
and only the joint form removes it. A recursion in sizes alone cannot give
C_max + C R / K: along R = 58 \* 2^j its error doubles with R.

## 6. What is left

1. **The coupling, correctly stated.** A bound on X(P) + y_P(x) by sizes alone
   is empty: X(P) + y_P(T) is X of the two-slice set P x {0} + T x {1}, which
   has Delta = 0 when (|P|, x) is tight, so it is at most C_max(K, |P| + x) by
   definition. It is also too weak with three slices: at a = 20, max_P [X(P) +
   y_P(18)] = 5 + 2 = 7, so the pairwise bound gives 6 + 7 = 13 at R = 58, not
   12, and that error doubles along 58 \* 2^j. Any proof must keep P (the whole
   sum X(P) + sum_i y_P(T_i)) as its state. For the slope window this is
   avoidable: compare S with a Delta = 0 set S' near it and bound X(S) - X(S'),
   leaving C_max unevaluated.
2. **A proof that the line count depends only on sizes** when Delta(P) =
   Delta(Q) = 0, and then a tight-partition inequality like Proposition
   `prop:u-tight`.
3. **Deficits 1 <= Delta < K log2 K** for R > 3 \* 2^(K-1) + 2^(K/2) / K. There
   Lemma 28 controls slices whose shape is not known.

**A sizes-only test of the stability route.** `partition_slack K RMIN RMAX`
takes partitions of R into at most 4 parts. For each one it computes the slack
sum sigma\_{K-1}(a_i) + max a_i - sigma_K(R) and the number of point moves to
the nearest tight partition. Small slack does **not** force nearby sizes. At K =
5, R = 100, slack 4 occurs 24 moves from every tight partition (R / K^2 = 4).
There 25 + 25 + 25 + 25 has slack 5 and is 23 moves away. For K = 6, 7, 8, slack
at most 2K occurs 10 to 16 moves away, against R / K^2 of 4 to 6. One slicing
therefore cannot carry the stability step. Any proof has to use the fact that
all K slice partitions of a set with Delta >= 1 have slack at most Delta at
once.

**Set-level distances (K = 3).** `cmax_exact near K R DMAX` lists every set of
deficit 1 and 2 up to symmetry, by slicing. If P is a largest slice, each unit
of |pool| - |P| costs one unit of deficit, so the pool is P plus at most 2
words. The tool then gives each set's distance to a maximum-defect set, in moves
(drop a point, add a word), up to DMAX. `cmax_exact nearcheck K R` compares this
with a 2-move breadth-first search (`dist`). For K = 3, R <= 7 and K = 2, R = 6,
9, every deficit <= 2 set the search meets is generated, at the same distance.
(An earlier `dist` let an added word use only one new symbol; its table is
withdrawn.)

| R   | C_max | deficit 1: count at 1 / 2 / 3 / >3 moves (max X) | deficit 2 at >3 moves (max X) |
| --- | ----- | ------------------------------------------------ | ----------------------------- |
| 9   | 2     | 16(4) / 1(3) / 0 / 2(0)                          | 65(3)                         |
| 11  | 2     | 24(5) / 8(4) / 16(3) / 0                         | 54(6)                         |
| 13  | 3     | 50(6) / 9(6) / 3(6) / 4(2)                       | 311(9)                        |
| 14  | 4     | 134(7) / 0 / 0 / 0                               | 69(8)                         |
| 15  | 4     | 232(8) / 25(6) / 8(4) / 17(6)                    | 218(9)                        |
| 16  | 2     | 4(4) / 0 / 0 / 0                                 | 60(8)                         |

In the window (12 < R <= 16), deficit-1 sets more than 3 moves from every
maximum-defect set exist at R = 13 and 15, and at R = 15 one of them has X = 6,
above C_max = 4. In the far examples printed, the smaller slice lies inside the
larger one; the deficit sits in a slice (at R = 15, Delta(P) = 1; at R = 13, a
7-point P of deficit 0 with no 2 x 3 box forces Delta(T) = 1, the shared-P
coupling of section 5) or in the slice sizes (slack 1). The X - C_max figures
for K = 3 are at most 4 at Delta = 1 and at most 7 at Delta = 2, for R = 9, 11,
13, ..., 16 only. K = 4 is not done (R = 8 already exceeds a 400-second limit).

**The move-to-optimum route fails for every K.** Let S be [4] x [3] x [2]^(K-2)
with one point attached to a face, R = 3 \* 2^K + 1. The box has Delta = 0, the
point adds K - 1 projections while sigma_K rises by K - 2, so Delta(S) = 1
(checked for K = 3..12). One move changes the slice sizes in each fixed
direction by one unit moved between parts, and a Delta = 0 set has tight slice
sizes in every direction. So the number of moves from S to any Delta = 0 set is
at least the moves from its slice sizes in the side-4 direction, (3 \* 2^(K-2) +
1, 3 \* 2^(K-2), 3 \* 2^(K-2), 3 \* 2^(K-2)), to a tight partition.
`partition_slack moves K a_1 ...` (any number of parts, exact) gives 6, 12, 24
for K = 3, 4, 5: (R - 1) / 4. A Delta = 1 set can be order R moves from every
Delta = 0 set, so no bound on X(S) - C_max can come from moving S to a Delta = 0
set and paying per move. This S has small X, so it does not threaten the slope
bound itself: for Delta >= 1 any S with X(S) <= C R / K already satisfies it,
and stability is needed only for sets with X(S) > C R / K.
