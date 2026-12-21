# K = 3, case B: the large-heavy-slice regime (manual proof)

Setting: S in A(n,3), coordinate q, slices Q_s in P, a_s = |Q_s|, R = |S|, d = ceil(log2 R).
Case B: a_0 = max a_s > 2^(d-1). Put t = R - a_0 (light mass), b = number of slices,
delta = Delta(S) - sum_s Delta(Q_s), L = L_q = sum_s |boundary of Q_s in G[P]|.

**Claim.** If a_0 > 5418 then 2 L <= 2 drop + 8 (Delta(S)^2 - sum_s Delta(Q_s)^2),
i.e. the telescoping step holds with C' = 8 at q. (C' = 6 for a_0 > 20026.)

**Proof.**
1. Heavy means a_0 > R/2, so t < a_0 and R < 2 a_0.
2. Each light slice has at least one point, so b - 1 <= t. Also |P| <= R.
   Per slice, |boundary Q_s| <= |P| - a_s, so L <= b|P| - R <= (t+1)R - R = tR < 2 a_0^2.
3. Lev-Rudnev slack (Lean: `sigma_deficit_decomposition`, `sigma_le_max_add_sum`):
   delta >= a_0 + sum_s sigma_2(a_s) - sigma_3(R) >= a_0 - sigma_3(R)
   (checked numerically on 12,000 (set, coordinate) rows by `src/lq_rook_delta_check.cpp delta`).
4. sigma_3(R) <= 3 ceil(R^(1/3))^2 <= 3 ceil((2 a_0)^(1/3))^2 (a box [s]^3 holds R points).
   So delta >= a_0 - 3 ceil((2a_0)^(1/3))^2 =: delta_lb.
5. `src/k3_heavy_threshold.cpp`: c*delta_lb^2 >= 2 a_0^2 for all a_0 > 5418 with c = 4
   (a_0 > 20026 with c = 3). Hence L < 2 a_0^2 <= 4 delta^2.
6. drop >= 0 and Delta^2 - sum Delta(Q_s)^2 >= delta^2 (since Delta = delta + sum Delta(Q_s)),
   so 2L <= 2 drop + 8 (Delta^2 - sum Delta(Q_s)^2). QED.

**What this does and does not give.**
- It handles every case-B coordinate with a heavy slice above about 5,400 points, with no
  case-A coordinate needed. It uses only the existing slice recursion and the pool cap.
- The threshold depends on K: for general K, sigma_K(R) ~ K R^((K-1)/K), so delta_lb > 0 needs
  a_0 >~ (cK)^K. So this is not K-free; it is the "R large for fixed K" regime.
- The hard regime is a_0 < 5418, where all numerical extremes live (4 to 7 points, constant
  0.5). There the argument above loses a factor of about a_0 in step 2, and the step needs the
  planar line structure (the open lemma). Not proved.
