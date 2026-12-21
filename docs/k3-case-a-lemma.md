# K = 3, case A: Lemma A (goal: L_q <= drop + c delta^2)

> **Current status:** see "Status table, K = 3" and Routes 14-15 near the end.
> All of case A is closed by hand (Theorem PB, Theorem D; C' = 60). Earlier
> sections that call the rigid residual open ("What is left", Route 8's R <=
> 921, Routes 10-13) are history, kept for the record.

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

## Theorem H and the averaged inequality (supersedes the Lemma S plan)

Lemma S as stated is not needed. A pasted lead from another session proposed a
Hölder replacement; I re-derived and checked it.

**Theorem H (any K = 3 set, unconditional).** With S_c = sum_s sqrt(a_s^(c))
(slices perpendicular to coordinate c) and E = Delta(S):

sum_c delta^(c) >= E - g_3(R), g_3(R) := 2 (sigma_3(R) - 3 R^(2/3)).

_Proof._ Let b*c(w) be the size of the c-slice containing w in S. Then sum_w
b_c(w)^(-1/2) = S_c, and R = sum_w prod_c (b_c^(-1/2))^(2/7) (b_0 b_1 b_2)^(1/7)
(the exponent of each b_c is -1/7 + 1/7 = 0). Hölder with weights (2/7, 2/7,
2/7, 1/7) gives R <= (S_0 S_1 S_2)^(2/7) (sum_w b_0 b_1 b_2)^(1/7), and sum*{w
in S} b*0 b_1 b_2 <= sum over all (x,y,z) in X x Y x Z of a_x a_y a_z = R^3
(positive terms, S inside the box of its three coordinate sets). So S_0 S_1
S_2 >= R^2 and S_0 + S_1 + S_2 >= 3 R^(2/3) (AM-GM). Since sigma_2(a) >= 2
sqrt(a) and sum_c delta^(c) = E + sum*{c,s} sigma*2(a_s^(c)) - 2 sigma_3(R)
(from U = sum_c P_c = E + sigma_3), the claim follows. QED. (Numerically: 0
violations in ~200,000 sets, `lemS`; max g_3 / R^(1/3) = 1.569 at R = 21, max
g_3 = 16.8 for R <= 3000, `g3scan`.) The same argument works for every K >= 3
with Hölder exponents (K-1)/(K^2-K+1) and 1/(K^2-K+1) and sigma*{K-1}(a) >=
(K-1) a^((K-2)/(K-1)); I have not checked that version. The pasted note also
says Lemma S is false for large K (stars); I did not check that either, and it
does not affect K = 3.

**Averaged inequality, all three coordinates case A.** Facts 1-4 above, with the
integer form hole(T) <= floor((sigma*2(m) + d)^2/4) - m, give sum_q L_q <= 2
sum*{c,v} h(m_v^c, d_v^c) <= Z + sum_c (sigma_2(M_c) + 1/2) Delta_c + (1/2)
sum_c Delta_c^2, with Z = sum 2 hole_0(m) <= (2/3) sum m = 2R (checked: 3
hole_0(m) <= m for all m <= 200,000, `closure`), M_c the largest c-slice,
Delta_c <= E. In case A, sum_q drop_q >= 3R. Also B_q = delta^(q) (E +
Delta_q) >= E delta^(q), so sum_q B_q >= E sum_c delta^(c).

- **E >= 2 g_3(R):** Theorem H gives sum delta >= E/2, so sum B >= E^2/2. Use
  sigma_2(M_c) + 1/2 <= 2 sqrt(R) + 3/2 and 6 sqrt(R) E <= R + 9 E^2 (AM-GM),
  and E <= E^2 for E >= 1. Then sum L <= 2R + 3(2 sqrt(R) + 3/2) E + (3/2) E^2
  <= 3R + (9 + 4.5 + 1.5) E^2 = 3R + 15 E^2 <= sum drop + 30 sum B. (Hand
  algebra, not scanned.) No scan needed; every R.
- **E < 2 g_3(R) and sum delta >= 1:** sum B >= E max(1, E - g_3). With M_c
  bounded by delta^(c) >= M_c + 2R/sqrt(M_c) - sigma_3(R) (and delta^(c) <= E),
  the needed c is at most **41.9** for every R <= 20,000 (worst at R = 157), and
  0 beyond R = 11,809 (`closure`: no residual failure for R in [11,810,
  200,000]; for larger R the left side is about 34 R^(2/3) << R, an asymptotic
  estimate, not scanned).
- **E < 2 g_3(R) and sum delta = 0** (rigid sets, E <= g_3(R)): not closed for
  486 values of R, all <= 1,241.

**Result.** For K = 3, some coordinate q satisfies 2 L_q <= 2 drop_q + C' B_q
with C' about 84 (the 41.9 scan constant is the binding one, times the factor 2
in 2L), **for every set S of size R >= 3 except possibly** sets with all three
coordinates case A, delta^(0) = delta^(1) = delta^(2) = 0, E >= 1 and R <=
1,241. If any coordinate is case B the existing case-B result applies (which
itself is a finite scan to a_0 <= 5500 plus the large-regime theorem).

**What is left.** The rigid residual. Empirically E <= 1 for every rigid set
found (99,531 sets in `lemS`; a hill-climb for rigid sets with large E found
none, `rigid`; all rigid sets of <= 8 points in [3]^3 have E = 0, `dall`). If E
<= 1 held for rigid sets the residual closes for R >= about 100 by the same
formula. A proof needs a Loomis-Whitney stability or classification statement
(e.g. the Ellis-Friedgut-Kindler-Yehudayoff stability theorem mentioned in the
other session's note) and remains open.

## Route 8: rigid sets, arithmetic closure of L <= drop (partial)

Goal: for a rigid case-A coordinate (all delta^(c) = 0) show L <= drop, without
E <= 1. Facts used: E <= g_3(R) (Theorem H); largest slice M satisfies M +
2R/sqrt(M) <= sigma_3(R) + E (from delta^(c) = 0 and the pool form); L <= H_a +
H_b (Fact 2), each H a sum over plane sections of h(m,d) =
floor((sigma_2(m)+d)^2/4) - m (Fact 3, integer form), with sum m = R, sum d <= E
(Fact 4), m <= M; case A gives drop >= R. `src/rigid_arith.cpp` maximizes H
exactly by DP over (sum m, sum d) and reports the R where 2 max H > R.

Result: **fails for 280 values of R in [3, 4000], the largest being R = 921; no
failure for R in [922, 4000].** Beyond 4000 the same bound is about 4.4 R^(2/3)
<< R/3 (asymptotic estimate, not scanned). So L <= drop is proved for rigid
case-A coordinates with R >= 922 (modulo the unscanned tail and Fact 1-4 as
already verified); **the residual is rigid sets with R <= 921.** The loss is the
cap M and the per-section hole bound, which let one big section carry all of the
defect E; a rigid set also needs the sections of all three directions to be
consistent, and that is not used. Closing R <= 921 needs that coupling (e.g. E =
sum_s Delta(Q_s) in each direction as a constraint on the profile) or a finite
search over rigid sets, not an inequality on (R, E, M) alone.

### Route 8, formal part: Theorem R (rigid, large R)

**Theorem R.** Let S ⊂ Z^3, |S| = R ≥ 506^3 = 129,554,216, all three coordinates
case A and rigid (delta^(c) = 0 for c = 0,1,2). Then for every q, L_q <= R <=
drop_q.

_Proof._ Put u = R^(1/3) >= 506.

1. **sigma_3(R) <= 3u^2 + 6u + 3.** With a = ceil(u) <= u + 1, any R points of
   [a]^3 have U <= 3a^2 <= 3(u+1)^2.
2. **E <= 12u + 6.** Theorem H and sum_c delta^(c) = 0 give E <= g_3(R) =
   2(sigma_3(R) - 3R^(2/3)) <= 2(6u + 3) by step 1 (Loomis-Whitney gives
   sigma_3 >= 3R^(2/3); the upper bound is step 1).
3. **Largest slice M < 4u^2.** delta^(c) = 0 means P_c + sum_s sigma_2(a_s) =
   sigma_3(R). P_c >= M (slices lie in P) and sigma_2(a) >= 2 sqrt(a) >=
   2a/sqrt(M) for a <= M, so M + 2R/sqrt(M) <= sigma_3(R) <= 3u^2 + 6u + 3.
   Write M = t u^2: the left side is u^2(t + 2 t^(-1/2)), increasing for t >= 1,
   and at t = 4 it is 5u^2 > 3u^2 + 6u + 3 once u >= 4. So t < 4, sqrt(M) < 2u.
   (Plane sections of S are slices, so every section has m <= M.)
4. **Hole bounds.** For a planar set T with |T| = m and defect d = Delta(T) =
   |pi_1 T| + |pi_2 T| minus sigma_2(m), AM-GM gives hole(T) <= (sigma_2(m) +
   d)^2/4 - m. With sigma_2(m) = ceil(2 sqrt m) <= 2 sqrt(m) + 1, hole <=
   sqrt(m) + 1/4 + sigma_2(m) d/2 + d^2/4. For d = 0, hole <= sqrt(m) plus 1/4,
   which is <= m/3 when m >= 11, and the cases m <= 10 are the table hole_0(m)
   (see "Corrected table" below; 3 hole_0(m) <= m for all m <= 200,000 by
   `closure`).
5. **L <= H_a + H_b** (Fact 2), H_b = sum of hole over plane sections, and the
   plane defects sum to E (Fact 4, using delta^(b) = 0). At most E sections have
   d >= 1. So per direction H <= R/3 + E^2/4 + 2 sqrt(M) E + (3/4)E, hence L <=
   2R/3 + E^2/2 + 4 sqrt(M) E + (3/2)E.
6. **Arithmetic.** By steps 2 and 3, E^2/2 < 72u^2 + 72u + 18, 4 sqrt(M) E <
   96u^2 + 48u and 3E/2 <= 18u + 9, so E^2/2 + 4 sqrt(M) E + 3E/2 < 168u^2 +
   138u + 27 <= u^3/3 = R/3, because u^3 - 504u^2 - 414u - 81 > 0 for u >= 506
   (506^3 = 129,554,216 exceeds 504 * 506^2 + 414 * 506 + 81 = 129,251,709).
   Hence L <= R. Case A gives drop >= R. QED.

Honest accounting: this is the **only formally proved** range, R >= 129,554,216.
The rest of the rigid residual (R <= 129,554,215) rests on computation, not on a
written proof: `rigid_arith` (exact DP, R <= 6000: closes all R in [922, 6000])
and `rigid_tail` (block bound with the same formulas; closes [4710, 2*10^7]; E
taken as a floor of sampled g_3 with slack, not a proof). The gap between 2*10^7
and 1.3*10^8 is also not covered by a proof. The factor-10 loss is the crude
constant 12 in step 2 (true max is about 1.1 u); proving g_3(R) <= 1.1 u + 2
from the chain structure of sigma_3 would lower the threshold to about R ~ 4000
and make the range proof-complete down to 922. Rigid sets with R <= 921 remain
open.

### Lemma G (sharp bound on g_3, by hand) and Theorem R'

**Lemma G.** For every R >= 1, with w = R^(1/3): sigma_3(R) - 3 w^2 <= w/2 +
14/3, hence g_3(R) = 2(sigma_3(R) - 3w^2) <= w + 10 (more precisely <= k + 9.34,
k = floor(w)).

_Proof._ Let k = floor(w) >= 1, D = (k+1)^3 - k^3 = 3k^2 + 3k + 1, rho = R - k^3
in [0, D).

_Construction._ Take a box B (sides a, b, c) and a face x*y of it. Put r <= xy
extra points in a p*q rectangle on a new layer over that face, with p + q =
ceil(2 sqrt r), p <= x, q <= y. The projection along the layer's normal gains
nothing, the other two gain p and q, so sigma_3(|B| + r) <= U(B) + ceil(2 sqrt
r) <= U(B) + 2 sqrt r + 1. This fits in the three stages of the chain of boxes:

- Stage 1: B = k*k*k, U = 3k^2, face k\*k, r <= k^2, rho = r.
- Stage 2: B = k*k*(k+1), U = 3k^2 + 2k, face k\*(k+1), r <= k^2 + k, rho =
  k^2 + r.
- Stage 3: B = k*(k+1)*(k+1), U = 3k^2 + 4k + 1, face (k+1)*(k+1), r <= (k+1)^2,
  rho = 2k^2 + k + r. (p, q <= side: 2 sqrt r <= 2k, 2k + 1, 2k + 2
  respectively, and p, q = floor, ceil of ceil(2 sqrt r)/2 fit in k*k, k*(k+1),
  (k+1)*(k+1).) Every R in [k^3, (k+1)^3) is in one stage.

_Lower bound on w._ Let eps = rho/D in [0,1). Then (k+eps)^3 <= k^3 + eps(3k^2 +
3k + 1) = k^3 + rho = w^3 (since 3k eps^2 <= 3k eps and eps^3 <= eps), so w >=
k + eps and 3w^2 >= 3k^2 + 6k rho/D.

_Estimate._ For the maximum use 2y - (6k/D) y^2 <= D/(6k) = k/2 + 1/2 + 1/(6k)
(y = sqrt r). Identities: 6k^3/D = 2k - 2 + (4k+2)/D and 6k^2/D = 2 - (6k+2)/D.

- Stage 1: U + 2 sqrt r - 3w^2 <= 2 sqrt r - 6k r/D <= k/2 + 1/2 + 1/(6k).
- Stage 2: <= 2k + 2 sqrt r - 6k(k^2 + r)/D = 2 - (4k+2)/D + 2 sqrt r - 6kr/D <=
  2 + k/2 + 1/2 + 1/(6k).
- Stage 3: <= 4k + 1 + 2 sqrt r - 6k(2k^2 + k + r)/D = 3 - (2k+2)/D + 2 sqrt r -
  6kr/D <= 3 + k/2 + 1/2 + 1/(6k). In all stages sigma_3(R) - 3w^2 <= (k/2 +
  7/2 + 1/(6k)) + 1 <= k/2 + 14/3 + ... : precisely <= k/2 + 4.5 + 1/6 = k/2 +
  14/3 (k >= 1), and k <= w. QED.

**Theorem R'.** Theorem R holds for R >= 26^3 = 17,576 (instead of 506^3).

_Proof._ Redo steps 2, 3, 6 with Lemma G. u = w >= 26. Step 2: E <= g_3 <=
u + 10. Step 3: delta^(c) = 0 gives M + 2R/sqrt(M) <= sigma_3(R) <= 3u^2 + u/2 +
14/3 (Lemma G), i.e. g(t) := t + 2 t^(-1/2) - 3 <= (u/2 + 14/3)/u^2 <= 0.2 at
u >= 26 (t = M/u^2; g is increasing on [1, inf), g(1.75) = 0.2619 > 0.2), so t <
1.75, sqrt(M) < 1.33 u. Step 6: X = E^2/2 + 4 sqrt(M) E + 3E/2 <= (u+10)^2/2 +
5.32 u (u+10) + 1.5(u+10) = 5.82 u^2 + 63.7 u + 65 <= u^3/3 for u >= 26 (u = 26:
3,934 + 1,656 + 65 = 5,655 <= 5,858.7; the difference grows). Hence L <= 2R/3 +
X <= R <= drop. QED.

Status now: the large-R part is **proved by hand for R >= 17,576**. The
`rigid_arith` DP closes [922, 6000]; the interval [6001, 17,575] is closed by no
written argument and (except the unproved-with-slack `rigid_tail` blocks) no
scan; R <= 921 is open. (The statement g_3 <= 1.1 u + 2 itself follows from
Lemma G only for u >= 60; for smaller u I have only the scan up to R = 3000.
Theorem R' does not need it.)

### Proofs of the facts Theorem R uses, and the corrected hole table

**Fact 1 (exact).** Dropping coordinate q, P = pi_q S (a set of pairs (a,b)),
Q_s the slice at q = s. A pair y = (a,b) lies in the boundary of Q_s in the
Hamming graph G[P] iff y in P \ Q_s and y shares its row or its column with a
point of Q_s, i.e. (a,s) in pi_as S or (b,s) in pi_bs S. So L = |(W_1 u W_2) \
S| with W_1 = {(a,b,s): (a,b) in P, (a,s) in pi_as S}, W_2 likewise with (b,s)
in pi_bs S (identify (y,s) with (a,b,s); y in Q_s iff (a,b,s) in S).

**Fact 2 (L <= H_a + H_b).** Fix a. The a-section S^a = {(b,s): (a,b,s) in S}.
In W_1 with this a, (a,b) in P iff b in pi_b S^a, and (a,s) in pi_as S iff s in
pi_s S^a: both depend only on S^a. So the a-fiber of W_1 is pi_b S^a x pi_s S^a,
and |W_1 \ S| = sum_a (|pi_b S^a| |pi_s S^a|

- |S^a|) = sum_a hole(S^a) =: H_a. Likewise |W_2 \ S| = sum_b hole(S_b) =: H_b.
  Union bound.

**Fact 3 (hole).** For planar T, |T| = m, d = |pi_1 T| + |pi_2 T| - sigma_2(m)
(>= 0 because |pi_1||pi_2| >= m gives |pi_1| + |pi_2| >= ceil(2 sqrt m) =
sigma_2(m)): hole(T) = |pi_1||pi_2| - m <= floor((sigma_2(m) + d)^2 / 4) - m by
AM-GM.

**Fact 4 (sum of plane defects).** sum_b (|pi_a S_b| + |pi_s S_b|) = |pi_ab S| +
|pi_bs S| (each point of pi_ab S lies in exactly one section b, same for pi_bs),
which is U(S) - |pi_as S| = U - P_b. And sum_b sigma_2(|S_b|) = sum_s
sigma_2(a_s^(b)) (the sections S_b are the slices along b). Hence sum_b
Delta(S_b) = U - (P_b + sum_s sigma_2(a_s^(b))) = U - (delta^(b) + sigma_3(R)) =
E - delta^(b). Rigid: = E. Same for a.

**Corrected table (step 4 of Theorem R).** hole_0(m) = floor(ceil(2 sqrt
m)^2/4) - m for m = 1..12 is 0,0,1,0,1,0,2,1,0,2,1,0, and hole_0(m) <= m/3 holds
for all m <= 10 by this table (equality at m = 3), and for m >= 11 analytically:
hole_0 <= sqrt(m) + 1/4 <= m/3 iff sqrt(m) >= (3 + sqrt 12)/2 = 3.23, true from
m = 11. (The table printed earlier in the Theorem R text was wrong; this one was
computed.)

### Sharper drop and slice cap: the residual shrinks to R <= 128

Two sharpenings, both from the rigid facts: (i) delta^(c) = 0 gives M +
2R/sqrt(M) <= sigma_3(R) without the E term (so M <= M\*(R) from sigma_3 alone);
(ii) in case A, drop = CL(R) - sum CL(a_s) >= R (ceil log2 R - ceil log2 M)
because every a_s <= M, which is at least R and is 2R-3R for R of a few hundred.
`rigid_arith N blk` (rewritten) uses both, with per-block slice cap and exact
floor(g_3(R)).

- `rigid_arith 1000 50`: 2 max H <= drop lower bound for **every R in [129,
  1000]**; the failing R are all <= 128 (57 values below 200, listed by the
  tool).
- Earlier (weaker) runs close [922, 6000] and `rigid_tail 4000 17600 0` (one
  block per R, no sampling) closes [4707, 17600]; Theorem R' covers R >= 17,576.
  These are explicit finite evaluations of the inequalities of Theorem R, not a
  hand proof, with the caveat that the slice cap of a block is taken at its top
  endpoint (monotone in R, not written out) and floating point is used for g_3,
  M\*.

**Status.** For rigid case-A coordinates, L <= drop holds for every R >= 129
(R >= 17,576 by hand, [129, 17,575] by evaluation of the same inequalities).
Open: rigid sets with R <= 128, for the R listed by `rigid_arith 200 5`. The
number of failing R falls fast with the sharpened drop, and the failures are
cases where Theorem H allows E up to 6 while every rigid set found has E <= 1.

### Exact profile constraint for R <= 128 (result: small gain, residual stays)

Rigid means P_c = sigma_3(R) - sum_s sigma_2(a_s^(c)) in each direction.
`src/rigid_profile.cpp` computes, for each R, every P for which a partition of R
into b parts <= P with sum sigma_2 = sigma_3(R) - P exists; then E_max(R) = max
(P_0+P_1+P_2 - sigma_3) over triples with b_c <= min of the other two P (the b_c
distinct c-values lie in both other projections), R^2 <= P_0P_1P_2
(Loomis-Whitney) and E <= floor(g_3) (Theorem H). Feeding E_max into
`rigid_arith 200 5 emax.txt`: E_max < floor(g_3) only at 34 values of R <= 128
(e.g. R = 7, 25, 26, 35, 45-47, 77-79, 96-99, 121-123 get E = 0), and the
failing set shrinks from 57 to **51 values of R <= 128** (5, 6, 9, 10, 11, 13,
14, 15, 19-24, 29-32, 37-44, 49-59, 103-114, 117, 128). The profile constraint
does not cap E at 1 because, e.g., R = 21 admits P in {6,7,8,9,11,12} with E up
to 11 before Theorem H cuts it to 4. So pure arithmetic on (R, E, M, P_c, b_c)
cannot close these R; what the DP loses is that it lets one plane section hold
all of E independently in the two directions. A proof for these R needs
structure the profile ignores: how the plane sections of two directions
intersect (Fact 2 counts W_1 and W_2 separately; their union minus S is
smaller), or a classification of rigid sets of size <= 128.

### Route 9: the overlap term (result: identity proved and checked; no usable lower bound)

By Fact 1, L = |W_1 \ S| + |W_2 \ S| - |(W_1 n W_2) \ S| = H_a + H_b - O with O
= #{(a,b,s) not in S : (a,b) in P, (a,s) in pi_as S, (b,s) in pi_bs S} (the
triples whose three pair-projections all lie in the projections of S: the
Loomis-Whitney completion of S, minus S; note (a,b) in P is the third). A bound
O >= theta (H_a + H_b) would give L <= (1 - theta)(H_a + H_b) and shrink the
DP's 2H. `src/overlap_identity.cpp` checks the identity: 0 violations in 45,000
random sets in [4]^3, [6]^3, [8]^3. Over the same sets O/(H_a + H_b) is at most
1/2 (an upper bound, which is the wrong direction: it says L >= (H_a + H_b)/2)
and I have no lower bound: a hole of a section S^a lies in W_2 only if (b,s) is
also covered by some other a' in the projection pi_bs S, and nothing forces that
(two far-apart pieces have O = 0). So the overlap bound alone cannot lower the
DP; any gain must use rigidity (delta^(c) = 0), i.e. a statement that rigid sets
have their holes covered, which is the Lemma-S-type structure again. This route
therefore reduces to the same open point: show E <= 1, or a classification, for
rigid sets of size <= 128 (51 values of R).

### Route 10: exact slice partitions (rigid sets, R <= 128): residual reduced to 7 values

The previous DP let every plane section carry the defect independently. The
sections perpendicular to direction c are exactly the slices along c, so in a
rigid set direction c has a slice partition lambda^c of R (parts <= 2^(d-1),
case A) with P_c = sigma_3(R) - Phi(lambda^c) >= max lambda^c, Phi = sum
sigma_2, and E = 2 sigma_3 - (Phi_0 + Phi_1 + Phi_2) in [0, floor g_3]. Then H_c
<= Hmax(lambda^c, E) = max sum_s (floor((sigma_2(a_s) + d_s)^2/4) - a_s) over
d_s >= 0, sum d_s <= E (Fact 3, Fact 4), and drop_q = CL(R) - sum_s CL(a_s)
exactly. `src/rigid_classes.cpp` enumerates all admissible partitions (the
constraint Phi + max <= sigma_3 leaves 1 to 44 partitions for each R <= 128),
groups them by Phi (worst Hmax, least drop in each class: a sound relaxation),
keeps triples with E in range and Loomis-Whitney P_0P_1P_2 >= R^2, and calls a
triple closed when for some q, Hmax_a + Hmax_b <= drop_q (then L_q <= H_a + H_b
<= drop_q).

Result (`rigid_classes 3 128`, run in slices): **every R in [3, 128] is closed
except R in {5, 11, 13, 14, 15, 21, 30}**. For those the open triples are (R, E,
Phi): (5, 2, (6,6,6)), (11, 2, (10,10,10)), (13, 2, (11,11,12)), (14, 3,
(11,11,13)), (15, 2, (12,12,14)), (21, 4, (14,16,16)), (30, 4, (16,20,22)); the
per-partition variant with the b_c <= min(P_a, P_b) condition
(`rigid_classes R R x`) does not remove them. So for rigid case-A coordinates L
<= drop for **all R >= 3 except these seven values**, with the proofs: hand
proof for R >= 17,576 (Theorem R'), evaluation of the same inequalities below
it. What remains is to show no rigid set of these sizes realizes those profiles
(e.g. R = 5, P_c = 4, slices (4, 1) in all three directions), a finite
exhaustive search per R, which I have not run.

## Route 11: the seven residual sizes, by hand

**Lemma P (product bound).** Let S ⊂ Z³ and let A_c be the set of occupied
c-coordinates. Then S ⊂ A_0 × A_1 × A_2, so R ≤ b_0 b_1 b_2, where b_c = |A_c|
is the number of slices of S along c.

This is immediate and holds for any finite set.

**Closure of R ∈ {11, 13, 14, 15, 21, 30}.** The open profiles from Route 10
force the slice counts below. Each count is the number of parts of the unique
partitions with that Φ (for R = 14, 21 and 30 every partition with the given Φ
has the same number of parts, or more):

| R   | Φ            | partitions with that Φ                      | b         |
| --- | ------------ | ------------------------------------------- | --------- |
| 11  | 10           | (6,5)                                       | 2         |
| 13  | 11 / 12      | (7,6) / (6,6,1)                             | 2 / 3     |
| 14  | 11 / 13      | (8,6) / (6,6,2), (6,4,4)                    | 2 / 3     |
| 15  | 12 / 14      | (8,7) / (6,6,3), (6,5,4)                    | 2 / 3     |
| 21  | 14 / 16      | (11,10) / (9,9,3), (9,8,4), (9,6,6)         | 2 / 3     |
| 30  | 16 / 20 / 22 | (15,15) / (11,11,8), (11,10,9) / four parts | 2 / 3 / 4 |

The open triples are R=11: (10,10,10), so b = 2·2·2 = 8 < 11. R=13: (11,11,12),
so 2·2·3 = 12 < 13. R=14: (11,11,13), so 12 < 14. R=15: (12,12,14), so 12 < 15.
R=21: (14,16,16), so 2·3·3 = 18 < 21. R=30: (16,20,22), so 2·3·4 = 24 < 30. Each
violates Lemma P, so no rigid set realizes them. `rigid_classes` now applies
Lemma P to every triple and reports 0 open triples for these six sizes (the tool
uses the largest part count in each Φ class, which is the sound direction).

**Closure of R = 5.** The only open profile is E = 2, Φ = (6,6,6), with P_c = 4
and slice partition (4,1) in every direction.

1. A 4-point slice projects injectively into P_c, which has 4 points. The slice
   is therefore a planar set with σ₂(4) = 4, that is, a 2×2 square.
2. So S has a 4-point slice in each of the planes x = a, y = b, z = c.
3. Two of these planes meet in a line. Their 4-point slices give 4 + 4 − 5 = 3
   or more points of S on that line.
4. A 2×2 square has at most 2 points on any line of its plane, and the line
   meets each plane's slice inside that slice. Contradiction.

So no rigid set realizes this profile either.

**Status.** For rigid case-A coordinates, L ≤ drop now holds for every R ≥ 3,
with the same caveats on provenance as before: hand proof for R ≥ 17,576,
evaluated inequalities for 129 ≤ R ≤ 17,575, and exact partition enumeration for
3 ≤ R ≤ 128. The residual is no longer any list of exceptions.

## Route 12: the regime E < 2 g_3 with sum delta >= 1, by hand for R >= 125,000

The averaged inequality needs, in the regime E < 2 g_3(R), that 2R +
3(sigma_2(M) + 1/2)E + (3/2)E^2 <= 3R (plus c sum B for a constant c when sum
delta >= 1). The earlier text bounded sigma_2(M) by 2 sqrt(R), which is too
weak. A slice cap fixes it.

**Slice cap.** For any coordinate c with largest c-slice M: P_c >= M, and
sigma_2(a_s) >= 2 sqrt(a_s) >= 2 a_s / sqrt(M) since a_s <= M. Summing,
delta^(c) >= M + 2R/sqrt(M) - sigma_3(R). Also delta^(c) <= E (Fact 4: Sum
Delta(S_b) = E - delta^(b) >= 0). Hence **M <= sigma_3(R) + E**, so sigma_2(M) +
1/2 <= 2 sqrt(sigma_3 + E) + 3/2.

**Theorem T (hand proof, R >= 125,000).** If E <= 2 g*3(R) then sum_q L_q <=
sum_q drop_q (no B-term needed). \_Proof.* Put u = R^(1/3). Lemma G gives
sigma_3 <= 3u^2 + u/2 + 5 and g_3 <= u + 10, so E <= 2u + 20 and sigma_3 + E <=
3u^2 + 2.5u + 25 <= (1.75u)^2 for u >= 50 (that needs 0.0625 u^2 >= 2.5u + 25,
true at u = 50: 156 >= 150, and the left side grows faster). So sigma_2(M) + 1/2
<= 3.5u + 1.5. The left side is increasing in E, so take E = 2u + 20: 2R +
3(3.5u + 1.5)(2u + 20) + (3/2)(2u + 20)^2 = 2R + 27u^2 + 339u + 690. This is at
most 3R = 2R + u^3 iff u^3 >= 27u^2 + 339u + 690, which holds at u = 40
(64,000 >= 57,450) and for every larger u (derivative comparison). Combined with
sum drop_q >= 3R (case A). QED, for u >= 50, i.e. R >= 125,000.

**Computed range.** `k3_tail_regime Rlo Rhi c` checks the same inequality with
the exact sigma_3 and E = 2 g_3 for every R (doubles, 1e-9 margin), with an
optional c E term for sum delta >= 1 (sum B >= E):

- c = 0: no failure for R > 26,373 (last failure 26,373, checked to 3,000,000);
- c = 42: no failure for R > 19,166 (checked to 2,000,000). Below 19,167 the
  earlier `closure` scan (c <= 41.9) applies. So the E < 2 g_3, sum delta >= 1
  regime is a hand proof for R >= 125,000 and a per-R computation below, with no
  asymptotic estimate left.

## Theorem H for every K >= 3 (by hand)

**Theorem H(K).** For S ⊂ Z^K with |S| = R, E = Delta(S) = sum*c P_c -
sigma_K(R), and delta^(c) = P_c + sum_s sigma*{K-1}(a_s^(c)) - sigma_K(R)
(slices perpendicular to c): sum_c delta^(c) >= E - g_K(R), where g_K(R) :=
(K-1)(sigma_K(R) - K R^((K-1)/K)). For K = 3 this is the earlier g_3 =
2(sigma_3 - 3 R^(2/3)).

_Proof._ Let b_c(w) be the size of the c-slice through w in S, and T_c = sum_w
b_c(w)^(-1/(K-1)) = sum_s (a_s^(c))^((K-2)/(K-1)).

1. **Lower bound on sigma\_{K-1}.** Loomis-Whitney in dimension K-1 gives prod
   |pi*i| >= a^(K-2) for a set of a points, and AM-GM gives sigma*{K-1}(a) >=
   (K-1) a^((K-2)/(K-1)). Summing over slices: sum*s sigma*{K-1}(a_s^(c)) >=
   (K-1) T_c.
2. **Hölder.** Take alpha = (K-1)/(K^2-K+1), beta = 1/(K^2-K+1), so K alpha +
   beta = 1. Then R = sum_w prod_c (b_c^(-1/(K-1)))^alpha (prod_c b_c)^beta,
   because the exponent of each b_c is -alpha/(K-1) + beta = 0. Hölder with
   weights (alpha, ..., alpha, beta) gives R <= (prod_c T_c)^alpha (sum_w prod_c
   b_c)^beta.
3. **Box bound.** S lies in the product of its coordinate sets, so sum*{w in S}
   prod_c b_c(w) <= sum over the whole product of prod_c a*{x_c} = R^K.
4. Hence prod_c T_c >= R^((1 - K beta)/alpha) = R^(K-1) (as (K^2-K+1-K)/(K-1) =
   K-1), and AM-GM gives sum_c T_c >= K R^((K-1)/K).
5. **Assemble.** Since U = sum*c P_c = E + sigma_K, we get sum_c delta^(c) = E +
   sigma_K + sum_c sum_s sigma*{K-1} - K sigma_K >= E - (K-1) sigma_K + (K-1) K
   R^((K-1)/K) = E - g_K(R). QED.

Every step is valid for all K >= 3 (and K = 2, where it reduces to sigma_2(a) >=
2 sqrt(a)). It does not need Lemma S. The note that Lemma S fails for stars at
large K does not touch it. What I have not done for K >= 4: the averaged
inequality that uses Theorem H (Facts 1-4 are K = 3 plane-section statements,
the slice cap is the K = 3 version, and the hole table is two-dimensional), the
rigid residual, and any computed ranges.

**Floating-point check (Route 12).** `k3_tail_regime` now prints the minimum
relative slack over the passing R. For c = 42 on [19,167, 3,000,000] it is
1.9e-3 (at R = 19,180); for c = 0 on [26,374, 3,000,000] it is 2.4e-3.
Double-precision evaluation of sigma_3 (exact integers) and R^(2/3) carries
relative error near 1e-15, so these per-R checks are valid proofs by exhaustion,
with a margin about 10^12 times the rounding error. Together with Theorem T
(hand proof, R >= 125,000) the regime E < 2 g_3, sum delta >= 1 is closed for
every R >= 19,167 with no scan caveat. Below 19,167 it rests on the `closure`
scan (c <= 41.9, worst R = 157), whose margins I have not tabulated.

## Route 13: rigid residual, status table, and the soundness of the exhaustive method

**Hand-proof attempt for rigid R <= 128 (route 1 of 3): fails.** The uniform
bound 2R + 3(sigma_2(M)+1/2)E + (3/2)E^2 <= 3R \* max(log2-gap, 1) with E =
floor g_3 and the rigid slice cap M fails for 62 sizes in [3, 200] (R = 32..62
except a few, R = 103..128 among them, and others). So no uniform inequality
reaches R <= 128, and a hand proof would be a case analysis over about 60 sizes.
I do not have a structural classification that shortens it. I record the
exhaustive method below as the proof for this range, with its soundness argued
by hand.

**Soundness of `rigid_classes` (the method, by hand).** Let S be rigid and all
coordinates case A, |S| = R.

1. For each direction c the slice partition lambda^c of R has parts <= 2^(d-1)
   (case A). Since delta^(c) = 0, P_c = sigma_3(R) - Phi(lambda^c), and a
   largest slice injects into P_c, so P_c >= max lambda^c. The enumeration keeps
   exactly the partitions with Phi + max <= sigma_3.
2. sum_c P_c = sigma_3 + E gives E = 2 sigma_3 - sum_c Phi_c. Theorem H with sum
   delta = 0 gives E <= g_3(R). Loomis-Whitney gives P_0 P_1 P_2 >= R^2. Lemma P
   gives R <= b_0 b_1 b_2.
3. The sections perpendicular to c are the slices along c, so H_c = sum of
   hole(S^c) over those sections obeys hole <= floor((sigma_2(m) + d)^2/4) - m
   (Fact 3) with sum of the defects d equal to E (Fact 4, rigid). The knapsack
   over the parts of lambda^c maximizes this exactly.
4. drop_q = CL(R) - sum_s CL(a_s^(q)) is exact for the partition lambda^q.
5. If H_a + H_b <= drop_q for the worst partition (largest H, least drop) in
   each Phi class, then L_q <= H_a + H_b <= drop_q for every set realizing the
   triple. Grouping by Phi only weakens the test, so closure is sound. Therefore
   every triple closed by the tool is closed for every rigid set, and the tool's
   coverage of [3,128] is a proof by exhaustion; the open triples reported
   earlier were closed by Lemma P and (for R = 5) by the 2x2-square argument.
   The remaining inequality tests are integer comparisons.

**Floating-point status of the rigid middle range.**

- `rigid_arith` now uses exact integer arithmetic for E = floor g_3 (max k with
  (2 sigma_3 - k)^3 >= 216 R^2) and the slice cap (largest M <= R with 4R^2 <=
  (sigma_3 - M)^2 M), and takes the cap at each block as the maximum of the
  exact caps (no monotonicity needed). Run: all R in [129, 6000] close, only R
  <= 128 fail (58 sizes).
- `rigid_tail` (per-R, eps = 0) closes every R in [4707, 17,600] with minimum
  relative slack 1.0e-4 (at R = 4153; run on [4001, 17,600], the only failures
  are in [4001, 4706]), against double rounding near 1e-15.

## Status table, K = 3

| Regime                                       | Proof             | Provenance                                                         |
| -------------------------------------------- | ----------------- | ------------------------------------------------------------------ |
| Case A, E >= 2 g_3, all R                    | by hand           | Theorem H + AM-GM algebra                                          |
| Case A, E < 2 g_3, all R (c = 30)            | by hand           | Theorem D (pool dichotomy, Route 15)                               |
| Rigid (delta^(q) = 0 at a case-A q), R >= 27 | by hand           | Theorem PB + Lemmas F1, G' (Route 14)                              |
| Rigid (same), 3 <= R <= 26                   | by hand (numeric) | 24 comparisons sigma_3(R) <= 3R^(2/3) + 2R/(R^(1/3)+1)^2, Route 14 |
| Case B, a_0 > 5418                           | by hand           | `docs/k3-heavy-slice-large-regime.md` (C' = 8)                     |
| Case B, 68 <= a_0 <= 5418                    | exhaustion        | finite arithmetic scan to a_0 <= 5500 (same doc)                   |
| Case B, a_0 <= 67 (R < 134)                  | exhaustion        | per-row refinement DP, numerical (same doc)                        |

(Superseded rows for E < 2 g_3, kept as cross-checks: Theorem T for R >=
125,000; `k3_tail_regime` c = 42 for 19,167 <= R < 125,000; `closure` c <= 41.9
below. Superseded rigid rows: Theorem R' for R >= 17,576; exact integer DP and
`rigid_tail` for 129 <= R <= 17,575; `rigid_classes` with Lemma P and the
certificate table for 3 <= R <= 128.)

## Lean: the analytic core of Theorem H

`proofs/Arrangement/K3HolderCore.lean` (compiles with `lake env lean`; axioms
propext, Classical.choice, Quot.sound only; not yet registered in
`lakefile`/`Claims`, which another session owns) proves, for any finite
`S ⊂ α × β × γ`:

`slice_sqrt_product`: |S|^2 <= (sum_x sqrt a_x)(sum_y sqrt a_y)(sum_z sqrt a_z),

where a*x, a_y, a_z are the slice sizes along the three coordinates. This is
exactly the step "S_0 S_1 S_2 >= R^2" of Theorem H. The proof is the four-term
Hölder argument (pointwise weighted AM-GM with weights 2/7, 2/7, 2/7, 1/7,
`holder_core`), the fiber identity sum*{p in S} 1/sqrt(a(p)) = sum*x sqrt(a_x)
(`sum_inv_sqrt`), and the box bound sum*{p in S} a_0(p) a_1(p) a_2(p) <= R^3 (S
sits inside the product of its coordinate images). Still to formalize for the
full Theorem H: the AM-GM step S_0 + S_1 + S_2 >= 3 R^(2/3), the bound
sigma_2(a) >= 2 sqrt(a), and the translation to `ArrVertex` and `sigma_3`. Lemma
G, the slice cap and Theorem T are not formalized.

**Note on `closure` (R < 19,167).** The scan reports a needed constant c <= 41.9
(worst R = 157), so c = 42 has relative slack 0.24%, far above double rounding
error; the floating-point caveat there is only the bisection for M\*, accurate
to about 1e-15.

Update: `K3HolderCore.lean` now also has `sum_ge_three_rpow` (x y z >= R^2 gives
x + y + z >= 3 R^(2/3), the AM-GM step) and `planar_proj_sum` (2 sqrt(a) <=
|pi_1 A| + |pi_2 A|, the planar bound). It compiles with no errors. What remains
of Theorem H in Lean is only the bookkeeping that ties these to `ArrVertex`,
`sigma_3` and the deficit identity sum_c delta^(c) = E + sum sigma_2 - 2
sigma_3.

**Done:** `proofs/Arrangement/K3TheoremH.lean` ties these to `ArrVertex n 3`,
`sigma` and `unique_roots`. It proves `sigma2_sq_ge` (sigma_2(a)^2 at least 4a),
`slice_sigma2_sum_ge` (the slice form, at least 6 R^(2/3)) and `theorem_H` (the
deficit form), with no `sorry`. So Theorem H for K = 3 is fully in Lean.

## Route 13, continued: routes 2 and 3 for rigid R <= 128

**Proposition E0 (by hand, every R >= 3).** If S is rigid, all coordinates case
A, and E = Delta(S) = 0, then L*q <= drop_q for every q. \_Proof.* By Fact 4 the
plane sections of S each have Delta = 0 (their defects sum to E - delta = 0), so
hole(T) <= hole_0(m) for every section of size m (Fact 3 with d = 0). Hence H_a,
H_b <= sum hole_0(m) <= (1/3) sum m = R/3 (the hole table gives hole_0(m) <= m/3
for m <= 10, and hole_0(m) <= sqrt(m) + 1/4 <= m/3 for m >= 11). Fact 2 gives
L_q <= H_a + H_b <= 2R/3 <= R <= drop_q (case A). QED.

So the rigid residual lives entirely in 1 <= E <= floor g_3(R). In the range R
<= 128 this means E in {1, ..., 5}.

**Route 2 (defect extras with the exact hole table): fails.** For E >= 1 write
hole(T) <= hole_0(m) + (sigma_2(m) d)/2 + d^2/4 (the extra from a section with
defect d). Summing with sum d <= E and using the slice cap gives the Route 1
inequality, which fails for the same 62 sizes: the extras 3 (sigma_2(M)+1/2) E +
(3/2) E^2 are of size 3-4 R^(1/3) E ~ 0.3-0.5 R for R ~ 50-128, too large
against drop = R at this scale, and the true slack in drop (R log-gap) only
appears at R >= 129.

**Route 3 (shorten by structure): no gain.** The product bound R <= b_0 b_1 b_2
and P_c >= max part cut the triples but leave a list of (R, partition triple, E)
cases that differs from R to R; there is no uniform feature to induct on, and E
in {1, ..., 5} with the partition lists of `rigid_classes` is the case table
itself.

**Where this leaves the range.** For 3 <= R <= 128 the proof is the case table
of `rigid_classes` (exhaustive over slice partitions, with the soundness
argument above) plus Proposition E0 for E = 0 (by hand). A written-by-hand
version would be the same table with about 60 sizes listed by hand; I judge that
adds no certainty over the program, which prints the same table. If a
hand-written table is required, it is a mechanical transcription, and that is a
decision for you.

**Certificate table.** `docs/k3-rigid-small-table.txt` lists, for every R in [3,
128], every admissible slice partition with its P, Phi, number of parts, exact
drop and Hmax(E) for each E up to floor g_3. Closure of R is then a finite check
by hand: for each triple of partitions with E = 2 sigma_3 - sum Phi in [0,
gcap], P_0 P_1 P_2 >= R^2 and b_0 b_1 b_2 >= R, find q with Hmax_a(E) +
Hmax_b(E) <= drop_q. The header of the file states the rule. This is the
exhaustive case table of Route 13 in a form a reader can verify without running
code; I did not transcribe the per-R verdicts by hand.

## Route 14: the pool bound closes the rigid regime (by hand for R >= 27)

```text
This replaces Routes 8, 10, 11 and 13 for rigid sets. It uses one direction
only, needs no bound on E, and does not use Facts 2-4, Theorem H, the hole
table or any partition triple.

**Theorem PB.** Let S ⊂ Z^3 with |S| = R >= 3, and let q be a coordinate with
delta^(q) = 0 that is case A (every q-slice has at most 2^(d-1) points, d =
ceil(log2 R)). Then L_q <= b_q P_q - R <= R <= drop_q.

Only delta^(q) = 0 at this one coordinate is assumed. A rigid set (all three
delta^(c) = 0) satisfies it at every coordinate.

_Proof._ Write P = P_q, b = b_q (the number of q-slices), a_1, ..., a_b the
slice sizes, y = sqrt(P).

1. **Pool bound.** The boundary of Q_s in G[P] lies in P \ Q_s, so |boundary
   Q_s| <= P - a_s and L_q <= sum_s (P - a_s) = bP - R.
2. **Rigidity.** delta^(q) = 0 says P + sum_s sigma_2(a_s) = sigma_3(R). A
   largest slice projects injectively into P, so 1 <= a_s <= P for every s.
3. **Chord bound.** On [1, P] the concave function 2 sqrt(a) lies above its
   chord through (1, 2) and (P, 2y), that is 2 sqrt(a) >= 2y/(y+1) + 2a/(y+1).
   With sigma_2(a) >= 2 sqrt(a) and sum a_s = R: sum_s sigma_2(a_s) >= 2by/(y+1)
   + 2R/(y+1).
4. **Contradiction.** Suppose bP > 2R, i.e. b > 2R/y^2. Steps 2 and 3 give
   sigma_3(R) > y^2 + 4R/(y(y+1)) + 2R/(y+1) = F(y), where F(y) := y^2 + 2R(y+2)
   / (y(y+1)) = y^2 + 2R/y + 2R/(y(y+1)). Lemma F below gives F(y) >=
   sigma_3(R) for every y > 0, a contradiction. Hence bP <= 2R and L_q <= R.
5. **Drop.** Case A gives drop_q = sum_s a_s (d - ceil(log2 a_s)) >= sum_s a_s =
   R. QED.

**Lemma F1 (minimum of F).** For every R > 0 and y > 0, with u = R^(1/3): F(y) >=
3u^2 + h(u), h(u) := 2u^3/(u+1)^2 = 2R/(R^(1/3)+1)^2.

_Proof._ Put y = tu. Then F(y) - 3u^2 = u^2 phi(t) + 2u^2/(t(tu+1)) with phi(t)
= t^2 + 2/t - 3 = (t-1)^2 (t+2)/t >= 0.

- t <= 1: the second term is >= 2u^2/(u+1) >= h(u).
- t >= 2: phi is increasing on [1, inf) (phi' = 2t - 2/t^2), so the first term is
  >= u^2 phi(2) = 2u^2 >= h(u).
- t = 1 + s, s in [0, 1]: the first term is u^2 s^2 (3+s)/(1+s) >= 2u^2 s^2.
  Since t(tu+1) <= (1+s)^2 (u+1) and 1/(1+s)^2 >= 1 - 2s, the second term is >=
  (2u^2/(u+1))(1 - 2s). The quadratic 2u^2 s^2 - (4u^2/(u+1)) s + 2u^2/(u+1) has
  minimum 2u^2/(u+1) - 2u^2/(u+1)^2 = h(u), at s = 1/(u+1). QED.

Also h'(u) = 2u^2 (u+3)/(u+1)^3 >= 1 for u >= 1, because 2u^2 (u+3) - (u+1)^3 =
u^3 + 3u^2 - 3u - 1 is 0 at u = 1 and increasing.

**Lemma G' (sharper Lemma G for R >= 27).** sigma_3(R) - 3R^(2/3) <= R^(1/3)/2 +
5/3 for every R >= 27.

_Proof._ Use the construction of Lemma G. Write R = |B| + r with B the largest
box of the chain k^3, k^2 (k+1), k (k+1)^2 (k = floor(R^(1/3)) >= 3) not
exceeding R, and 0 <= r <= (k+1)^2. Then sigma_3(R) <= U(B) + ceil(2 sqrt r) <=
U(B) + 2 sqrt(r) + 1 (or U(B) if r = 0). Put m = |B|^(1/3), so k <= m <= u.

1. **U(B) <= 3m^2 + 0.49.** For B = k^3 this is equality. For B = k^2 (k+1),
   m^2 = k^2 (1 + x)^(2/3) with x = 1/k, and (1+x)^(2/3) >= 1 + 2x/3 - x^2/9
   (second derivative >= -2/9), so 3m^2 >= 3k^2 + 2k - 1/3 = U(B) - 1/3. For B =
   k (k+1)^2, m^2 = (k+1)^2 (1 - x)^(2/3) with x = 1/(k+1) <= 1/4, and (1-x)^(2/3)
   >= 1 - 2x/3 - (1/9)(1-x)^(-4/3) x^2 with (3/4)^(-4/3) = 1.4675, so 3m^2 >=
   3(k+1)^2 - 2(k+1) - 0.49 = U(B) - 0.49.
2. **Taylor.** x^(2/3) has second derivative >= -(2/9) m^(-4) on [m^3, inf), so
   3R^(2/3) >= 3m^2 + 2r/m - r^2/(3m^4).
3. **The layer term.** With rho = sqrt(r)/m in [0, (k+1)/k] ⊂ [0, 4/3]: 2 sqrt(r)
   - 2r/m + r^2/(3m^4) = m/2 - 2m (rho - 1/2)^2 + rho^4/3 <= m/2 + chi(rho),
   with chi(rho) = -6(rho - 1/2)^2 + rho^4/3 (m >= 3). chi <= 0.6^4/3 = 0.044 if
   |rho - 1/2| <= 0.1; chi <= -0.06 + 0.75^4/3 = 0.046 if 0.1 <= |rho - 1/2|
   and rho <= 0.75; chi <= -0.375 + 1/3 < 0 on [0.75, 1]; chi <= -1.5 +
   (4/3)^4/3 < 0 on [1, 4/3]. So chi <= 0.05.
4. Summing: sigma_3(R) - 3R^(2/3) <= 0.49 + 1 + 0.05 + m/2 <= u/2 + 1.54. QED.

(Check, not used: `rigid_pool 27 2000000 g` gives max sigma_3 - 3u^2 - u/2 =
1.30.)

**Lemma F (F >= sigma_3).** For every R >= 1 and y > 0, F(y) >= sigma_3(R).

_Proof._ By Lemma F1 it suffices that sigma_3(R) <= 3R^(2/3) + h(u).

- R >= 27 (u >= 3): Lemma G' gives sigma_3 - 3u^2 <= u/2 + 5/3, and h(u) - u/2
  - 5/3 is increasing (h' >= 1) and equals 3.375 - 3.167 > 0 at u = 3.
- R <= 26: the 26 values below (sigma_3 exact from the chain formula; bound =
  3R^(2/3) + 2R/(R^(1/3)+1)^2). Each is one numeric comparison; the smallest
  margin is 0.134 at R = 5.

| R      | 1    | 2    | 3    | 4    | 5     | 6     | 7     | 8     | 9     |
| ------ | ---- | ---- | ---- | ---- | ----- | ----- | ----- | ----- | ----- |
| sigma3 | 3    | 5    | 7    | 8    | 10    | 11    | 12    | 12    | 14    |
| bound  | 3.50 | 5.55 | 7.25 | 8.75 | 10.13 | 11.42 | 12.63 | 13.78 | 14.88 |

| R      | 10    | 11    | 12    | 13    | 14    | 15    | 16    | 17    | 18    |
| ------ | ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- |
| sigma3 | 15    | 16    | 16    | 18    | 19    | 20    | 20    | 21    | 21    |
| bound  | 15.93 | 16.95 | 17.94 | 18.90 | 19.83 | 20.74 | 21.63 | 22.50 | 23.35 |

| R      | 19    | 20    | 21    | 22    | 23    | 24    | 25    | 26    |
| ------ | ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- |
| sigma3 | 23    | 24    | 25    | 25    | 26    | 26    | 27    | 27    |
| bound  | 24.18 | 25.00 | 25.81 | 26.60 | 27.38 | 28.14 | 28.90 | 29.64 |

QED. (`rigid_pool 1 26 h` prints this table; `rigid_pool 3 100000 h` finds no
failure at any R, smallest margin 0.134 at R = 5.)

**Cross-checks (not used by the proof).**

- Exact maximum of bP - R over all partitions with P + sum sigma_2 <= sigma_3
  and parts <= P (`rigid_pool 3 128 dp`): at most 0.6 R (at R = 5).
- The same quantity over the 930 partitions of the certificate table
  (`docs/k3-rigid-small-table.txt`): at most 0.6 R, never above drop.
- `rigid_pool 3 6000 F` (F at every integer P, without Lemma F1): no failure.

**What this supersedes.** Theorem R' (rigid, R >= 17,576), the `rigid_arith`
and `rigid_tail` evaluations of [129, 17,575], and the `rigid_classes`
partition-triple table for [3, 128] (with Lemma P, the R = 5 argument,
Proposition E0 and the certificate table) are all implied by Theorem PB. They
stay in the repository as independent cross-checks. The rigid regime is now
one hand proof for R >= 27 plus the 24 numeric comparisons for 3 <= R <= 26.

**Why it does not extend to sum delta >= 1.** With delta^(q) = delta > 0 the
same steps give bP <= 2R only while delta <= min F - sigma_3 (about 1.5
R^(1/3)); beyond that the excess bP - 2R grows like delta P/2, which is not
bounded by a multiple of B_q = delta^(q) (E + Delta_q) when E is small. This
is the `cubeplus` obstruction of Route 1. The `closure` row of the status table
is unchanged.
```

## Route 15: the pool dichotomy closes E < 2 g_3 by hand (all R, c = 30)

```text
This replaces Theorem T, `k3_tail_regime` and the `closure` scan (c <= 41.9) for
the regime E < 2 g_3(R) with sum delta >= 1. All three coordinates are case A
(otherwise the case-B result applies).

Put u = R^(1/3), h(u) = 2u^3/(u+1)^2 and mu(R) := 3u^2 + h(u) - sigma_3(R).
Lemma F (Route 14) gives mu > 0 for every R; for R >= 27, Lemmas G' and F1 give
mu >= h(u) - u/2 - 5/3 >= 1.5u - 17/3 (using h(u) >= 2u - 4, since 2u^3 - (2u
- 4)(u+1)^2 = 6u + 4 > 0).

**Lemma PB' (small delta).** If q is case A and delta^(q) <= mu(R), then L_q <=
R <= drop_q.

_Proof._ Steps 1-3 of Theorem PB hold verbatim with P + sum sigma_2(a_s) =
sigma_3 + delta^(q). If bP > 2R, step 4 gives sigma_3 + delta^(q) > F(y) >= 3u^2
+ h(u) = sigma_3 + mu (Lemma F1), contradicting delta^(q) <= mu. QED.

**Theorem D (dichotomy).** Let all three coordinates be case A and E < 2 g_3(R).
Then some q has L_q <= drop_q + 30 B_q, where B_q = delta^(q) (E + Delta_q) >= 0.

_Proof._ If some delta^(q) <= mu, Lemma PB' gives L_q <= drop_q. Otherwise every
delta^(c) >= mu' := floor(mu) + 1 >= 1 (integers). Then:

- Delta_c = E - delta^(c) <= E - mu' =: D for every c (Fact 4), and E >= mu';
- sum_q B_q >= E sum_c delta^(c) >= 3 mu' E;
- the averaged inequality (Facts 1-4, hole table, slice cap M_c <= sigma_3 + E)
  gives sum_q L_q <= 2R + sum_c (sigma_2(M_c) + 1/2) Delta_c + (1/2) sum_c
  Delta_c^2 <= 2R + 3 (sigma_2(sigma_3 + E) + 1/2) D + (3/2) D^2, and sum_q
  drop_q >= 3R.

So it suffices that X := 3 (sigma_2(sigma_3 + E) + 1/2) D + (3/2) D^2 <= 90 mu'
E; then sum_q L_q <= sum_q (drop_q + 30 B_q) and some q satisfies it.

- **R >= 84 (u >= 4.379).** sigma_2(x) <= 2 sqrt(x) + 1 and D <= E give X/E <=
  6 sqrt(sigma_3 + E) + 4.5 + 1.5 E. Lemma G' gives g_3 = 2(sigma_3 - 3u^2) <= u
  + 10/3, so E < 2u + 20/3 and sigma_3 + E <= 3u^2 + 2.5u + 25/3 <= (sqrt(3) u +
  1.2)^2 (needs 1.657u >= 6.9, true for u >= 4.17). Hence X/E <= 6 sqrt(3) u +
  7.2 + 4.5 + 3u + 10 <= 13.40u + 21.7. And 90 mu' > 90 mu >= 135u - 510. The
  difference 121.6u - 531.7 is positive for u >= 4.373.
- **R <= 83.** E <= 15: for 27 <= R <= 83, 2 g_3 <= 2(u + 10/3) <= 15.39; for R
  <= 26, Lemma F gives sigma_3 - 3u^2 <= h(u) <= h(26^(1/3)) = 3.31, so 2 g_3 <=
  13.3. sigma_3(R) <= sigma_3(83) = U(4x4x5) + sigma_2(3) = 60, so sigma_2(sigma_3 +
  E) <= sigma_2(75) = 18. With D <= E - 1 (mu' >= 1): X/E <= 3 (18.5)(E-1)/E +
  1.5 (E-1)^2/E <= 55.5 + 1.5 * 14^2/15 < 75.2 < 90 <= 90 mu'. QED.

**Check (not used).** `k3_pool_dichotomy Rlo Rhi c` evaluates the exact
condition X <= R + c E max(3 mu', E - g_3) for every integer E in [mu', 2 g_3):
c = 30 and c = 42 give no failure for R in [3, 200,000] (minimum relative slack
0.57 and 0.69, both at R = 21); c = 10 fails at 3 sizes (last R = 21).

**Consequence (K = 3, case A, all by hand).** Combining:

- E >= 2 g_3: sum L <= sum drop + 30 sum B (Theorem H + AM-GM, earlier);
- E < 2 g_3: Theorem D (this covers rigid sets too: delta^(q) = 0 <= mu);

every S ⊂ Z^3 with |S| = R >= 3 and all three coordinates case A has a
coordinate q with 2 L_q <= 2 drop_q + 60 B_q. The constant C' = 60 replaces
the earlier C' about 84, and no scan is used. Theorem T, `k3_tail_regime`, the
`closure` scan and the rigid computations remain as cross-checks.
```

