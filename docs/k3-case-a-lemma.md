# K = 3, case A: Lemma A (goal: L_q <= drop + c delta^2)

Setting: S in A(n,3) (points (a, b, q) of Z^3), P = projection dropping q, Q_s
in P the slices, a_s = |Q_s|, R = |S|, d = ceil(log2 R), case A: max a_s <=
2^(d-1). L = sum_s |boundary of Q_s in G[P]|, drop = CL(R) - sum CL(a_s) (>= R),
delta = |P| + sum sigma_2(a_s) - sigma_3(R) = delta^(q), E = Delta(S) = delta +
sum Delta(Q_s).

**Lemma A (target).** There is an explicit c with L <= drop + c (delta^2 + 2
delta sum Delta(Q_s)) at every case-A coordinate (the weaker target L <= drop +
c delta^2 is also open).

Numerical support (all `src/lq_rook_delta_check.cpp`, exact boundary): the
needed c is at most 0.30 over ~830,000 case-A coordinates (random, cube-like,
nearly planar, climbed); never L > drop with delta <= 0.

## Routes tried (5 failed, 1 open)

1. **Pool bound** |boundary Q_s| <= |P| - a_s. Fails: S = [s]^3 plus r ~ 2 s
   log2 s singleton slices needs c ~ s / (16 log2 s) (`cubeplus`; 0.107 at s = 8
   up to 1.830 at s = 256). Doc: `k3-heavy-slice-large-regime.md`.
2. **Line-length reduction** L <= drop + C delta ell (ell = longest row or
   column of P) plus AM-GM. First half holds (C <= 0.36, `ellchain`) but L > 0
   with delta <= 0 occurs (so no unsubtracted form), and ell^2 <= O(drop) fails
   for long lines (two collinear halves of one row: ell = R, drop = R).
3. **Down-compression** to staircases. Compression lowers the needed c in 10,747
   of ~40,000 random sets and raises it in 2 (`compress`); the worst sets are
   not down-sets.
4. **Split by shape** rho = ell^2/|P|. No band is special: max c = 0.25 (rho in
   4..8), thin sets are easier (`bands`).
5. **Slice induction** Phi = 2 drop + delta^2 - 2 L (>= 0 is the target with c =
   1/2) under deleting the smallest slice. Phi decreases in 613 of 89,303 pairs,
   worst decrease 22 (`sliceind`): not monotone.
6. **Plane-hole decomposition** (open, below).

## Route 6: exact decomposition by plane sections

**Fact 1 (exact).** L = |(W*1 union W_2) minus S| with W_1 = {(a,b,s): (a,b) in
P, (a,s) in pi*{as}(S)}, W*2 = {(a,b,s): (a,b) in P, (b,s) in pi*{bs}(S)}.
Proof: a point (z, s) with z in P minus Q_s is a boundary point of slice s iff z
shares its row or column with a point of Q_s.

**Fact 2 (exact).** Write S_b for the plane section {(a,s) : (a,b,s) in S} and
hole(T) = |pi_1 T| |pi_2 T| - |T| for a planar set. Since pi_a(S_b) is the b-th
column of P and pi_s(S_b) is the set of slices hitting it, |W_2 minus S| = sum_b
hole(S_b) =: H_b; likewise |W_1 minus S| = sum_a hole(S_a) =: H_a. So L <= H_a +
H_b (equality up to the overlap of W_1 and W_2).

**Fact 3 (2D hole bound).** For a planar T with m points and U(T) = sigma_2(m) +
Delta_T: hole(T) <= U(T)^2/4 - m <= Delta_T^2/4 + sigma_2(m) Delta_T / 2 +
sqrt(m) + 1/4 (AM-GM, then sigma_2(m)^2 <= 4m + 4 sqrt(m) + 1).

**Fact 4 (exact).** Slicing along b: E = delta^(b) + sum*b Delta(S_b) with
delta^(b) = |pi*{as}(S)| + sum_b sigma_2(|S_b|) - sigma_3(R) >= 0. Hence sum_b
Delta(S_b) = E - delta^(b) <= E. The same holds for a.

Verified (`planehole`, 119,791 case-A coordinates): L <= H_a + H_b, the Fact 3
inequality, and the Fact 4 identity each have 0 violations.

**Consequence.** L <= sum over c in {a,b} of [ (Sigma_c)^2/4 + sigma_2(m_max)
Sigma_c / 2 + sum_v sqrt(m_v) + beta_c / 4 ], Sigma_c = sum_v Delta(S_v) <= E.
The zero-order sums satisfy sum_v sqrt(m_v) <= sqrt(beta R) <= R <= drop but
their total over both directions (about 2.5 R in the worst case) can exceed
drop >= R, so the constants need a finer treatment when drop is close to R (two
slices of size R/2).

**What blocks it.** The telescoping budget is E^2 - sum Delta(Q_s)^2 = delta
(delta + 2 sum Delta(Q_s)), not E^2. The plane defects Sigma_a, Sigma_b are
controlled by E = delta + sum Delta(Q_s) but not by delta alone: among case-A
coordinates there are 82 with delta^(q) = 0 and max(Sigma_a, Sigma_b) > 0, and
where delta > 0 the ratio max(Sigma_a, Sigma_b)/delta reaches 3.0. At those
coordinates the drop, not the budget, must pay for L; the lemma then needs an
extra input relating sum Delta(Q_s) to drop or to the number of slices.

## Open next steps (routes in sight)

- Use E-form: prove L <= drop + c E^2 (true numerically, c <= 0.30; follows from
  Facts 1-4 up to the zero-order constants), then show the telescoping induction
  can carry E^2 instead of E^2 - sum Delta(Q_s)^2 (check how the K = 3 step is
  consumed).
- Choose the coordinate q to minimize sum Delta(Q_s) (a free choice in the
  step).
