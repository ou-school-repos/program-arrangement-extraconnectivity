# Stability of the collision maximum above the ternary range

Goal (the last open window of the slope, Problem `prob:p2-uniform-slope`(i)):
for R > 3 \* 2^(K-1) and 1 <= Delta < K log2 K,

```text
X(S) <= C_max(K, R) + C R Delta / K.
```

For larger deficits this is Corollary `cor:uniform-slope`(g). All checks below are
modes of `src/uniform_slope.cpp`; nothing here is proved yet.

## 1. The ternary-range route does not lift

Theorem `thm:smalldef` rests on Lemma `lem:u-parts`: a slicing with small excess
has its two largest slices near a power of two, so a near-optimal set is close to
an optimal one slice by slice. Above the ternary range this fails.

`pstab k Rlo Rhi` enumerates all partitions of R into parts x_0 >= x_1 >= ...
with excess t = x_0 + sum sigma_k(x_i) - sigma_(k+1)(R) and measures the l1
distance to the nearest partition with t = 0.

| k | R | max dist / t | example |
| - | - | - | - |
| 1 | 7..45 | 24 | R = 36, t = 1 |
| 2 | 13..45 | 24 | R = 38, t = 1 |
| 3 | 25..45 | 24 | R = 39, t = 1 |
| 4 | 49..56 | 8 | R = 54, t = 6 |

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

where g bounds the degrees of G[P]. Define F_g(1, R, D) = 0, and let F_g(K, R, D)
be the maximum over P, parts a_s <= P and D_s >= 0 with
P + sum (sigma_(K-1)(a_s) + D_s) = sigma_K(R) + D of the sum of
F_g(K-1, a_s, D_s) + min(P - a_s, a_s g), capped at R^2. Then X(S) <= F_g(K, R,
Delta(S)). For D = 0 and g = infinity this is the recursion behind
tau_K(R) (Proposition `prop:u-tight`).

`frec Kmax Rmax Dmax [g]` computes F by a knapsack over the parts, with the
degree cap g = (argument) \* K. Results for R > 3 \* 2^(K-1), R <= 420, D <= 4:

| K | no cap | cap K | cap 2K | cap 4K |
| - | - | - | - | - |
| 2 | 1.43 | 0.94 | 1.14 | 1.14 |
| 3 | 1.35 | 0.81 | 1.29 | 1.35 |
| 4 | 1.93 | 0.57 | 1.19 | 1.85 |
| 5 | 2.40 | 0.54 | 0.96 | 1.96 |
| 6 | 2.98 | 0.39 | 0.74 | 1.46 |
| 7 | 3.48 | 0.23 | 0.48 | 1.01 |
| 8 | 3.98 | 0.16 | 0.28 | 0.65 |

The entries are max (F(K,R,D) - F(K,R,0)) K / (R D). For K = 7, 8 the range of R
is short, so those rows are weak.

- Without a degree cap, F(K, R, 1) is about R - 4 while F(K, R, 0) is about R/2.
  So the slope is about R/2, not R/K. The loss comes from small slices, whose
  boundary is charged P - a_s instead of at most a_s times a degree.
- With a cap of order K the ratio stays bounded and falls with K at these sizes.

## 3. What has to be proved

1. **Degree lemma.** If Delta(S) < K log2 K and R > 3 \* 2^(K-1), every point of
   P = pi_q(S) has degree O(K s + Delta) in G[P], where s is the side of the
   largest closed box (s = 2 for R < 3^K). Lemma `lem:u-degree` is the starred
   analogue, and Lemma `lem:u-truelines` gives O(K R^(2/K) + Delta) per point.
2. **Recursion estimate.** F_g(K, R, D) - F_g(K, R, 0) <= C R D / K for that g,
   proved by hand from the recursion. The table supports it, but only for K <= 8.
3. **Base comparison.** F_g(K, R, 0) <= C_max(K, R) + C R / K. This is the
   serious gap. With `cmax_exact` (K = 3, R <= 85; K = 4, R <= 64; K = 5, R <=
   51), F(K, R, 0) - C_max(K, R) reaches 12, 20 and 18 without a cap, and 4, 8,
   5 with the cap K. Without a cap, tau_K(R) = C_max(K, R) for only 37 of 73,
   15 of 40 and 0 of 3 values of R. So even at D = 0 the recursion loses a
   constant fraction of R against C_max. Step 3 needs either a sharper boundary
   count for optimal sets, or constructions showing C_max(K, R) >= F_g(K, R, 0)
   - C R / K.

Step 3 is where the real difficulty sits. It is the same question as Problem
`prob:p2-uniform-slope`(ii): is tau_K(R), or a sharpened version of it, attained?
