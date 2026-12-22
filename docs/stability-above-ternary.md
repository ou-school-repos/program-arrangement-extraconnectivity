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
Let R = 3 \* 2^(K-1) + x, 1 <= x <= 2^(K-1). Then Delta\* = Delta + x exactly, so
Theorem `thm:smalldef` gives X <= (K-3) x - 2 E(x) + 74000 (K+1)(K+1+Delta+x)
(Delta+x). For x <= 2^(K/2) / K and Delta >= 1 this gives X <= 430000 R Delta /
K. **The window is closed for these R**, and mu\* has order R / K there.

**Corollary 31 (tau is not attained;** paper `prop:u-notsharp`**).** At x = 1,
tau_K(R) = 3 \* 2^(K-2) - 1, but C_max(K, R) = O(K^2).

**The old step 3 fails in the ternary range.** It asked for F_g(K, R, 0) <= C_max +
C R / K. For R = 2^K + x with x about 2^K / K, C_max = O(R log K / K), while any
g >= K - 1 gives F_g >= 2^(K-1) - x. A degree bound charges each point of a
slice the full degree. The true boundary is smaller by the edges inside the
slice. Above the ternary range the capped form is not refuted; only the uncapped
one is (Corollary 31).

## 4. The base case with the line count

`cmax_family KMAX RMAX [K]` computes two quantities.

- fam: the best X over boxes with a slice attached (recursively) and products
  [t] x Q, all with Delta = 0. Six exact values from `cmax_exact` are put in by
  hand, because there the base is [t] x (a non-box). Example R = 20: [2] x
  ([3]^2 minus a corner) plus a [2]^2 slice. fam is a lower bound for C_max.
- sharp: the recursion with boundary term min(P - a, line count). The line count is
  maximized over the family only, over sets that fit in the smallest closed box
  of size >= P. So this is **not** a proved upper bound.

Against the exact C_max (all R from 1; the six seeds do not enter sharp):

| K | R up to | max tau - C_max | max sharp - C_max | sharp = C_max |
| - | - | - | - | - |
| 3 | 60 | 9 | 0 | 60 of 60 |
| 4 | 58 | 20 | 2 | 54 of 58 |
| 5 | 51 | 18 | 0 | 51 of 51 |

sharp is never below C_max there. The misses are K = 4, R = 39, 56, 57 (by 1) and
58 (by 2).

**Why sharp overshoots at R = 58.** Its best partition is (20, 20, 18). It gives the
20-point slices their maximum X = 6 and also lets an optimal 18-point slice lie in
the same P. The two choices are made separately, although all slices lie in one
P. Exact C_max is 12, sharp is 14.

**The error doubles.** If the partition (R, R) is tight, sharp at (K+1, 2R) is at
least twice sharp at (K, R). From R = 58 this gives 14, 28, 56 at K = 4, 5, 6, while
doubling the exact set gives only 12, 24, 48. If C_max also just doubles there,
sharp - C_max is a constant fraction of R, and no bound C R / K for it can hold.
Above the ternary range max (sharp - fam) K / R is 0.03, 0.14, 0.21, 0.28 for K =
3..6 (R <= 600), which is consistent with that.

## 5. What is left

1. **A recursion that keeps P.** Bound the slices jointly, given one common P,
   instead of maximizing each alone. The case (20, 20, 18) is the test: the bound
   must give 12.
2. **A proof that the line count depends only on sizes** when Delta(P) = Delta(Q) =
   0, and then a tight-partition inequality like Proposition `prop:u-tight`.
3. **Deficits 1 <= Delta < K log2 K** for R > 3 \* 2^(K-1) + 2^(K/2) / K. There
   Lemma 28 controls slices whose shape is not known.
