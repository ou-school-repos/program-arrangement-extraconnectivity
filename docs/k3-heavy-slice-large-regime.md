# K = 3, case B: the large-heavy-slice regime (manual proof)

Setting: S in A(n,3), coordinate q, slices Q_s in P, a_s = |Q_s|, R = |S|, d =
ceil(log2 R). Case B: a_0 = max a_s > 2^(d-1). Put t = R - a_0 (light mass), b =
number of slices, delta = Delta(S) - sum_s Delta(Q_s), L = L_q = sum_s |boundary
of Q_s in G[P]|.

**Claim.** If a_0 > 5418 then 2 L <= 2 drop + 8 (Delta(S)^2 - sum_s
Delta(Q_s)^2), i.e. the telescoping step holds with C' = 8 at q. (C' = 6 for
a_0 > 20026.)

**Proof.**

1. Heavy means a_0 > R/2, so t < a_0 and R < 2 a_0.
2. Each light slice has at least one point, so b - 1 <= t. Also |P| <= R. Per
   slice, |boundary Q_s| <= |P| - a_s, so L <= b|P| - R <= (t+1)R - R = tR < 2
   a_0^2.
3. Lev-Rudnev slack (Lean: `sigma_deficit_decomposition`,
   `sigma_le_max_add_sum`): delta >= a_0 + sum_s sigma_2(a_s) - sigma_3(R) >=
   a_0 - sigma_3(R) (checked numerically on 12,000 (set, coordinate) rows by
   `src/lq_rook_delta_check.cpp delta`).
4. sigma_3(R) <= 3 ceil(R^(1/3))^2 <= 3 ceil((2 a_0)^(1/3))^2 (a box [s]^3 holds
   R points). So delta >= a_0 - 3 ceil((2a_0)^(1/3))^2 =: delta_lb.
5. `src/k3_heavy_threshold.cpp`: c\*delta_lb^2 >= 2 a_0^2 for all a_0 > 5418
   with c = 4 (a_0 > 20026 with c = 3). Hence L < 2 a_0^2 <= 4 delta^2.
6. drop >= 0 and Delta^2 - sum Delta(Q_s)^2 >= delta^2 (since Delta = delta +
   sum Delta(Q_s)), so 2L <= 2 drop + 8 (Delta^2 - sum Delta(Q_s)^2). QED.

**What this does and does not give.**

- It handles every case-B coordinate with a heavy slice above about 5,400
  points, with no case-A coordinate needed. It uses only the existing slice
  recursion and the pool cap.
- The threshold depends on K: for general K, sigma_K(R) ~ K R^((K-1)/K), so
  delta_lb > 0 needs a_0 >~ (cK)^K. So this is not K-free; it is the "R large
  for fixed K" regime.
- The hard regime is a_0 < 5418, where all numerical extremes live (4 to 7
  points, constant 0.5). There the argument above loses a factor of about a_0 in
  step 2, and the step needs the planar line structure (the open lemma). Not
  proved.

## Small regime, first case: one singleton light slice (t = 1)

S = Q_0 x {0} U {(x,1)}, Q_0 a planar set of a_0 >= 2 points, o = [x in Q_0],
|P| = a_0 + 1 - o. Write u_0 = |pi_a Q_0| + |pi_b Q_0| = Delta_0 + sigma_2(a_0),
Delta_0 = Delta(Q_0).

1. **Exact delta.** Delta(Q_1) = 0 and U(S) = |P| + u_0 + 2, so delta = |P| +
   2 + sigma_2(a_0) - sigma_3(a_0 + 1). It depends on a_0 and o only. (Verified
   against the direct computation on 20,000 random sets: 0 mismatches.)
2. **L from line structure.** Points of Q_0 on x's row have distinct column
   values and points on x's column have distinct row values, so l_r + l_c <=
   u_0. Hence L <= 1 + sigma_2(a_0) + Delta_0 (o = 0), L <= sigma_2(a_0) +
   Delta_0 - 2 (o = 1). (0 violations on the same 20,000 sets.)
3. **drop** = ceil(log2(a_0 + 1)) = d (heavy slice has ceil(log2 a_0) = d, the
   singleton has CL = 0).
4. **Arithmetic** (`src/k3_t1_check.cpp`, a_0 = 2..6000): delta = 0 only at
   (a_0, o) = (2,1) and (4,1); there L <= a_0 - 1 <= drop. Otherwise delta >= 1
   and (1 + sigma_2(a_0) - drop)^+ <= 2 delta^2 (max ratio exactly 2, at a_0 =
   2). The Delta_0 term is paid by 4 delta Delta_0 >= Delta_0.
5. **Conclusion.** For every a_0 >= 2, L <= drop + 2 (delta^2 + 2 delta
   Delta_0), i.e. the step holds with C' = 4 for t = 1. For a_0 > 5418 this also
   follows from the large regime. The check in item 4 is finite computation up
   to 6000 (no all-a_0 proof of the arithmetic inequality yet; the large regime
   covers a_0 > 5418).

Still open: t >= 2 light slices with overlap, and all of K >= 4.

## t singleton light slices (distinct points x_1..x_t, symbols 1..t)

S = Q_0 x {0} U {(x_i, i)}, o = #{i : x_i in Q_0}, |P| = a_0 + t - o, Delta(Q_i)
= 0.

- Exact: delta = |P| + 2t + sigma_2(a_0) - sigma_3(a_0 + t) (same counting as t
  = 1; 0 mismatches on 20,000 random sets, `src/k3_tsingle_check.cpp`).
- L <= (t - o) + t u_0 - o + t(t - 1), u_0 = Delta_0 + sigma_2(a_0): the heavy
  boundary is at most |P| - a_0 = t - o, each singleton sees at most u_0 (minus
  itself) points of Q_0 on its two lines (distinct-values argument as before)
  and at most t - 1 other singletons. (0 violations on the same random sets.)
- drop = t d, d = ceil(log2(a_0 + t)).
- Needed constant: c >= max((base - drop)^+ / delta^2, t / (2 delta)), the
  second term paying t Delta_0 through 2 delta Delta_0. Scan over all a_0 in [2,
  5500], all t with a_0 > 2^(d-1), all o in [0, min(t, a_0)]: max c = 1.000 (a_0
  = 3), otherwise <= 0.19; no row with delta = 0 and base > drop. Together with
  the large regime (a_0 > 5418, C' = 8) this covers every a_0, so for singleton
  light slices at distinct points L <= drop + 4 (delta^2 + 2 delta Delta_0) (C'
  = 8 from the large regime; 2 from the scan).

Still open: light slices of size >= 2 (their own boundary and Delta(Q_s) > 0),
light slices that overlap each other, and K >= 4.

## All light slices, a_0 >= 68 (supersedes the singleton cases above for large a_0)

**Exact identity (any K).** Dropping coordinate p != q, the projection of S is
the disjoint union over s of pi*p(Q_s) x {s}, so U(S) = |P| + sum_s U(Q_s) and
delta = Delta(S) - sum_s Delta(Q_s) = |P| + sum_s sigma*{K-1}(a_s) - sigma_K(R).
(K = 3: 0 mismatches on 20,000 random sets, `src/k3_general_light.cpp`.)

**Setting.** Case B, light slices Q*1..Q*{b-1} of any sizes, anywhere in P,
possibly overlapping. t = R - a_0 = sum of light sizes, p_1 = |P \ Q_0| <= t,
u_0 = |pi_a Q_0| + |pi_b Q_0| = Delta_0 + sigma_2(a_0).

1. |boundary Q_0| <= |P| - a_0 = p_1.
2. For x in a light slice, its row-mates in Q_0 have distinct column values and
   its column-mates have distinct row values, so x has <= u_0 neighbors in Q_0,
   and <= p_1 neighbors in P \ Q_0. Summing over the t light points: L <= p_1 +
   t (sigma_2(a_0) + Delta_0 + p_1). (0 violations on the random sets.)
3. drop >= t (each light slice has a_s <= t < 2^(d-1), so ceil(log2 a_s) <= d -
   1).
4. delta >= max(p_1, a_0 + p_1 + sigma_2(a_0) + sigma_2(t) - sigma_3(a_0 + t)),
   using sum sigma_2(a_s) >= sigma_2(t) (sigma_2 is subadditive) and delta >=
   |P| - a_0.
5. Needed constant c = max over p_1 of max((p_1 (t+1) + t sigma_2(a_0) - t)^+ /
   dlb^2, t / (2 dlb)). The ratio is unimodal in p_1, so the maximum is at p_1
   in {0, t, floor p*, ceil p*}; the scan uses exactly those. Scan over a_0 in
   [2, 5500], all case-B t:
   - a_0 >= 301: max c = 0.866; no row with dlb <= 0 and positive numerator.
   - 68 <= a_0 <= 300: c <= 2 (the last row with c > 2 is a_0 = 67).
   - a_0 <= 67: 255 (a_0, t, p_1) rows need c > 2, up to c = 35 (a_0 = 9, t =
     7), and 3 rows (a_0 = 9, t = 6) have dlb <= 0 with positive numerator. The
     crude bounds in items 2 and 4 are too weak there.
6. a_0 > 5418 is also covered by the large-regime argument at the top of this
   file.

**Result.** For K = 3, every case-B coordinate with a_0 >= 68 satisfies L <=
drop + 2 (delta^2 + 2 delta Delta_0), hence 2L <= 2 drop + 4 (Delta^2 - sum
Delta(Q_s)^2). This is a finite arithmetic scan (a_0 <= 5500) plus the
large-regime theorem, not a closed form.

**Open.** a_0 <= 67 (R < 134), where the exact line structure must replace the
crude per-point bounds; K >= 4.

## Small regime a_0 <= 67: per-row refinement closes it (numerically)

`src/k3_small_refined.cpp` replaces the per-point bound by a per-slice one. Let
Q_0 have pia distinct row values and pib distinct column values (pia pib >= a_0,
Delta_0 = pia + pib - sigma_2(a_0)). A light slice of size a hits at most min(a,
pia) occupied rows (each holding <= pib points of Q_0, total <= a_0) and at most
min(a, pib) occupied columns, so |boundary| <= min( min(min(a,pia) pib, a_0) +
min(min(a,pib) pia, a_0) + a p_1 , a_0 + p_1 - a ), the last term being the cap
|P| - a. The CL-drop of that slice is exactly a (d - ceil log2 a), with d =
ceil(log2 a_0) fixed by a_0 (case B forces d = ceil(log2 a_0)). Both the
boundary bound and the drop are additive over slices, and delta >= a_0 + p_1 +
sigma_2(a_0) + S - sigma_3(a_0 + t) with S = sum sigma_2(a_s), so a DP over
partitions (t, S) gives the worst case exactly for every (a_0, pia, pib, p_1,
t): c = (p_1 + sum(boundary - drop)) / (delta^2 + 2 delta Delta_0), delta >=
max(p_1, ...).

Result (all p_1 in 0..64, all pia <= pib with pia pib >= a_0, all case-B t <=
70):

- a_0 in [2, 12]: max c = 2.000 (a_0 = 6, t = 1, pia = 2, pib = 3).
- a_0 in [13, 24]: max c = 0.320 (a_0 = 13).
- a_0 in [25, 67]: max c = 0.225; no row with delta <= 0 and positive numerator
  anywhere. Together with the a_0 >= 68 section, the K = 3 case-B inequality L_q
  <= drop + 2 (delta^2 + 2 delta Delta_0) holds for every case-B coordinate and
  every a_0 >= 2, hence 2L <= 2 drop + 4 (Delta^2 - sum Delta(Q_s)^2): the
  telescoping step with C' = 4 at every case-B coordinate for K = 3.

Caveats: (i) the proof is a finite arithmetic scan (a_0 <= 5500) plus the
large-regime theorem (a_0 > 5418), not a closed form; (ii) the per-slice bounds
are proved by hand (rows/columns of Q_0 have distinct values; cap |P| - a) but
the DP-based scan has only been spot-checked on random sets (the identities and
the crude bound have 0 violations over 20,000 sets); (iii) this is K = 3 case B
only: case-A coordinates and K >= 4 are not covered; (iv) the arithmetic is not
in Lean.

## Case A: the pool bound cannot work (explicit family)

Case A (all a_s <= 2^(d-1)), K = 3, m = |P|, b slices, pool p = b m - R = sum_s
(|P| - a_s). Concavity of sqrt on [1, m] gives sqrt(a) >= 1 + (a-1)/(sqrt(m)+1),
so sum sigma_2(a_s) >= 2b + 2(R-b)/(sqrt(m)+1) and, with delta = m + sum
sigma_2(a_s) - sigma_3(R),

delta + sigma_3(R) >= m + 2R/sqrt(m) + 2p / (sqrt(m)(sqrt(m)+1)).

Since m + 2R/sqrt(m) >= 3R^(2/3) ~ sigma_3(R), this only yields p <~ (m/2)
delta. It is tight for slices that are either all of P or singletons, and it is
not bounded by drop + c delta^2:

**Family.** S = [s]^3 (s full s x s slices) plus r singleton slices at distinct
cells of P = [s]^2. Then delta ~ 2r, pool = r (s^2 - 1), drop ~ s^3 log2 s,
while the exact boundary of a singleton is only 2(s-1).

`src/lq_rook_delta_check.cpp cubeplus s` (closed form, run by the author):

| s   | needed c, pool bound | needed c, exact boundary |
| --- | -------------------- | ------------------------ |
| 8   | 0.107                | 0                        |
| 16  | 0.211                | 0                        |
| 32  | 0.359                | 0                        |
| 64  | 0.606                | 0                        |
| 128 | 1.043                | 0                        |
| 256 | 1.830                | 0                        |

The pool column grows like s / (16 log2 s) (maximum near r = 2 s log2 s); the
exact boundary never exceeds the drop here. So **case A needs the per-slice line
structure, as case B did**; the random and climbed searches at R <= 400 that
suggested c ~ 0.4 for the pool bound only saw sizes too small for this growth.
Any case-A proof must use r_s + c_s - 2 a_s (or the exact boundary), not b|P| -
R.
