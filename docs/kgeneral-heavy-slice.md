# Case B for general K: what carries over from K = 3

Setting (any K >= 3). S in A(n,K), coordinate q, P = projection dropping q (a
subset of a (K-1)-dimensional Hamming graph), slices Q_s in P, a_s = |Q_s|, R =
|S|, d = ceil(log2 R), U = sum of the K coordinate-projection sizes, sigma_K(m)
the minimum of U over m-point sets, Delta = U - sigma_K(R). Case B: a_0 = max
a_s

> 2^(d-1); t = R - a_0 < a_0, so R < 2 a_0. L = sum_s |boundary of Q_s in G[P]|,
> delta = Delta(S) - sum_s Delta(Q_s).

## Ingredients that are K-free (proved)

1. **Exact slice identity.** Dropping a coordinate p != q gives U(S) = |P| +
   sum*s U(Q_s), so delta = |P| + sum_s sigma*{K-1}(a_s) - sigma_K(R). (Checked
   by computer for K = 3 only; the derivation is the disjoint-union count and
   does not use K.)
2. **Pool cap.** |boundary Q_s| <= |P| - a_s, hence L <= b|P| - R.
3. **Budget.** Delta = delta + sum Delta(Q_s) with delta >= 0 gives Delta^2 -
   sum Delta(Q_s)^2 >= delta^2.
4. **Neighbors of a light point in the heavy slice.** For K >= 3 put V = U(Q*0)
   = Delta_0 + sigma*{K-1}(a*0). A point x has at most V neighbors in Q_0.
   Proof: its neighbors along coordinate j form a fiber of the map "drop
   coordinate j" over x. Two points of that fiber differ only in coordinate j,
   so dropping any other coordinate i(j) != j keeps them distinct; the fiber has
   at most |pi*{-i(j)} Q_0| points. Choose i(j) = j + 1 (cyclic) so the i(j) are
   distinct; summing over j gives at most U(Q_0). (For K = 3 this is the
   rows/columns statement used before.)

## Theorem (large heavy slice, every K >= 3)

If a_0 >= (11K)^K, then L < 2 a_0^2 <= 4 delta^2, hence 2L <= 2 drop + 8
(Delta^2

- sum Delta(Q_s)^2). So the telescoping step holds at q with C' = 8.

**Proof.**

- L <= b|P| - R <= (t+1)R - R = tR < 2 a_0^2, using b - 1 <= t, |P| <= R, t <
  a_0, R < 2 a_0.
- delta >= |P| - ... more precisely delta = |P| + sum sigma\_{K-1}(a_s) -
  sigma_K(R)
  > = a_0 - sigma_K(R), since |P| >= a_0.
- sigma_K(R) <= K ceil(R^(1/K))^(K-1) (R points inside the box [s]^K, s =
  ceil(R^(1/K)); each projection has at most s^(K-1) points; sigma_K is
  nondecreasing). Put m = a_0^(1/K) >= 11K. R < 2 a_0 gives R^(1/K) < 2^(1/K) m
  <= (1 + 1/K) m, and ceil(x) <= x + 1 <= m (1 + 1/K + 1/(11K)) = m (1 +
  1.091/K). So sigma_K(R) <= K m^(K-1) (1 + 1.091/K)^(K-1) <= K e^1.091 m^(K-1)
  < 2.98 K m^(K-1) <= 0.29 m^K (as m >= 11K > 10.3 K) = 0.29 a_0.
- Hence delta >= 0.71 a_0 > a_0/sqrt 2, so 4 delta^2 > 2 a_0^2 > L.
- drop >= 0, so 2L < 8 delta^2 <= 8 (Delta^2 - sum Delta(Q_s)^2). QED.

For K = 3 the explicit threshold is 33^3 = 35937, much weaker than the measured
5418 (the scan uses the exact sigma_3 and the sharper constants). The point is
the shape, not the number.

## Crude light-slice bound (any K), same shape as K = 3

With p*1 = |P \ Q_0| <= t: L <= p_1 + t (sigma*{K-1}(a*0) + Delta_0 + p_1)
(ingredient 4 plus the pool cap), drop >= t, delta >= max(p_1, a_0 + p_1 +
sigma*{K-1}(a*0) + sigma*{K-1}(t) - sigma_K(a_0 + t)). Not scanned for K >= 4.

## What does not carry over

- **The threshold is superexponential in K.** The argument needs sigma_K(R) <
  a_0, but sigma_K(m) ~ K m^((K-1)/K) is below m only when m is around K^K. For
  R below that, sigma_K(R) is of order R log R (the hypercube regime, up to R =
  2^K), delta >= a_0 - sigma_K(R) is useless, and the proof gives nothing. Each
  K has finitely many remaining sizes, but the range grows like K^K, so a scan
  per K cannot give a theorem for all K. A K-uniform argument for a_0 < (11K)^K
  is the open core of the all-K problem.
- **Case A is not touched** (open even for K = 3; see the pool-form target).
- **No K = 4 numerics yet** for the small regime.
