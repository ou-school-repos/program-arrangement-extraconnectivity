# K = 4: Facts 1-4, the slice cap, and where the averaged inequality stops

Companion to `docs/k3-case-a-lemma.md` (K = 3, closed by hand in Routes 14-15).
Setting: S ⊂ Z^4, |S| = R, coordinates 0..3. For a coordinate q, P = P_q =
pi_{-q}(S) ⊂ Z^3, Q_s ⊂ P the slice at q = s, a_s = |Q_s|, b_q the number of
slices. G[P] is the Hamming graph on P (two points adjacent when they differ in
exactly one coordinate). L_q = sum_s |boundary of Q_s in G[P]|, drop_q = CL(R) -
sum_s CL(a_s), case A: every a_s <= 2^(d-1), d = ceil(log2 R). U = sum_c P_c, E =
U - sigma_4(R), delta^(c) = P_c + sum_s sigma_3(a_s^(c)) - sigma_4(R) >= 0.

## By hand: Facts 1-4 and the slice cap

**Fact 1 (exact).** L_q = |(W_1 ∪ W_2 ∪ W_3) \ S|, where for each coordinate i
≠ q, W_i = {(y, s) : y in P, (y_{-i}, s) in pi_{-i}(S)} (y_{-i} drops coordinate
i of y).

_Proof._ y in P \ Q_s is a boundary point of Q_s iff some z in Q_s differs from
y in exactly one coordinate i, i.e. z_{-i} = y_{-i} with (z, s) in S, i.e.
(y_{-i}, s) in pi_{-i}(S). Identify (y, s) with a point of Z^4; it lies in S iff
y in Q_s. QED.

**Fact 2.** For i ≠ q let j, k be the other two coordinates. For fixed (y_j,
y_k) let T be the 2D section {(y_i, s) : (y, s) in S} in the (i, q)-plane. Then
|W_i \ S| = sum_T hole(T) =: H_{iq}, hole(T) = |pi_i T| |pi_q T| - |T|. Hence L_q
<= sum_{i ≠ q} H_{iq}.

_Proof._ With (y_j, y_k) fixed, y in P iff y_i in pi_i(T), and (y_{-i}, s) =
(y_j, y_k, s) in pi_{-i}(S) iff s in pi_q(T). So the fiber of W_i over (y_j, y_k)
is pi_i(T) x pi_q(T), and its points outside S number hole(T). Union bound. QED.

H_{iq} depends only on the unordered pair {i, q} (hole is symmetric), so
summing over q: sum_q L_q <= 2 sum over the 6 pairs of H_pair.

**Fact 3 (unchanged).** hole(T) <= floor((sigma_2(m) + d_T)^2 / 4) - m with m =
|T|, d_T = Delta(T) = |pi_i T| + |pi_q T| - sigma_2(m) >= 0. Hence hole(T) <=
hole_0(m) + sigma_2(m) d_T / 2 + d_T^2/4 + [d_T >= 1]/4.

**Fact 4 (two-step identity).** For the pair (i, q) with other coordinates j, k:

sum_T Delta(T) = E - delta^(j) - sum_{y_j} delta^(k)(S^{y_j}) <= E,

where S^{y_j} is the 3D slice at y_j and delta^(k)(S') = |pi_{iq} S'| + sum_{y_k}
sigma_2(|T|) - sigma_3(|S'|) >= 0 is its K = 3 deficit along k.

_Proof._ sum_T |pi_i T| = P_q and sum_T |pi_q T| = P_i (each point of
pi_{-q}S, resp. pi_{-i}S, lies over exactly one (y_j, y_k)). The 2D projections
of the slices S' = S^{y_j} add up: sum_{y_j} |pi_{-c}(S')| = P_c for c in {i, k,
q}. Slicing S' along k: sum_{y_k} sigma_2(|T|) = sigma_3(|S'|) + delta^(k)(S') -
|pi_{iq} S'|. Slicing S along j: sum_{y_j} sigma_3(|S'|) = sigma_4(R) +
delta^(j) - P_j. Combining, sum_T sigma_2(|T|) = sigma_4 + delta^(j) - P_j +
sum delta^(k)(S') - P_k, so sum_T Delta(T) = P_q + P_i + P_j + P_k - sigma_4 -
delta^(j) - sum delta^(k)(S') = E - delta^(j) - sum delta^(k)(S'). QED.

**Slice cap.** For any coordinate c with largest c-slice M: M <= sigma_4(R) + E;
for delta^(c) = 0, M + 3R/M^(1/3) <= sigma_4(R).

_Proof._ U = P_c + sum_s U(Q_s) (each other projection splits over the
c-slices), and U(Q_s) = sigma_3(a_s) + Delta(Q_s) with Delta(Q_s) >= 0, so E =
delta^(c) + sum_s Delta(Q_s) >= delta^(c). Also P_c >= M (a slice projects
injectively) and sigma_3(a) >= 3a^(2/3) >= 3a/M^(1/3) for a <= M (Loomis-Whitney
and AM-GM). So E >= delta^(c) >= M + 3R/M^(1/3) - sigma_4 >= M - sigma_4. QED.

## The averaged inequality at K = 4: three obstructions to the K = 3 proof

Facts 1-4 give, as at K = 3,

sum_q L_q <= Z + sum over 6 pairs [ (sigma_2(M_2) + 1/2) Delta_pair + Delta_pair^2 / 2 ],
Z = 2 sum_pairs sum_T hole_0(|T|), Delta_pair <= E,

with M_2 the largest 2D section, and case A gives sum_q drop_q >= 4R.

1. **Zero-order slack is 0.** hole_0(m) <= m/3 gives Z <= 2 * 6 * R/3 = 4R,
   exactly the case-A drop (at K = 3 it was 2R against 3R; in general K(K-1)R/3
   against KR, negative for K >= 5). _Recovery (by hand):_ hole_0(m) <= sqrt(m)
   + 1/4 <= sigma_2(m)/2 + 1/4 <= (|pi_i T| + |pi_q T|)/2 + 1/4, and the number of
   sections of a pair is at most min(P_i, P_q). So sum_T hole_0 <= (5/8)(P_i +
   P_q), and summing over the 6 pairs Z <= 2 * (5/8) * 3U = 3.75 U = 3.75 (sigma_4
   + E). This is O(R^(3/4)) and removes the obstruction for large R.
2. **The defect budget is of order sqrt(R).** g_4(R) = 3(sigma_4(R) - 4R^(3/4))
   is the Theorem H(K) cap on E for rigid sets. `k4_scale 16 2000000` gives max
   g_4/sqrt(R) = 2.43 (at R = 41), and on R = m^4 + 8m^3/27 the ratio rises to
   1.3317 at m = 60, consistent with g_4 ~ (4/3) sqrt(R) (a partial layer of
   (2m/3)^3 points costs 3(2m/3)^2 = (4/3) m^2 against the 3r/m = (8/9) m^2 of
   the power estimate). So the term 3E^2 can reach (16/3) R > 4R. At K = 3 the
   same term was O(R^(2/3)). Using only E <= g_4, the K = 3 argument therefore
   fails unless drop exceeds 4R by a constant factor.
3. **The pool route (Route 14) does not carry over with the chord bound.** The
   K = 4 analog uses the chord of 3a^(2/3) on [1, P]: if bP > 2R then sigma_4 +
   delta^(q) > F_4 = P + (6R/z + 3R(z+1))/(z^2+z+1), z = P^(1/3). Its margin min
   F_4 - 4R^(3/4) is about 3R^(1/4), below sigma_4 - 4R^(3/4) ~ (4/9) sqrt(R).
   `k4_scale Rlo Rhi pool`: mu_4 = min_P F_4 - sigma_4 < 0 already at R = 11, at
   1591 sizes in [4, 3000] and 28,649 sizes in [3001, 40,000] (min -57.25 at R =
   36,503).

## What survives (numerical, not proved)

- **The pool inequality itself looks true at K = 4.** The exact maximum of bP -
  R over partitions with parts <= P <= 2^(d-1) and P + sum sigma_3(a_s) <=
  sigma_4(R) (`k4_scale Rlo Rhi pooldp`, exact sigma_3 costs) is at most 0.78
  times the case-A drop lower bound R max(1, d - ceil(log2 P)) for every R <=
  400, and at most 0.04 times it at R = 1000, 1360, 2000, 2851 (0 at R = 625,
  1296, 2401). The chord bound is what fails. A proof needs a lower bound for
  sum_s sigma_3(a_s) that sees the integer structure of sigma_3 (its partial
  layers), not the power bound 3a^(2/3).
- **The log gain in drop rescues the averaged inequality for large R.** In case
  A with the rigid slice cap, drop_q >= R (d - ceil(log2 M)) with M ~ R^(3/4), a
  gain of about (1/4) log2 R. `k4_scale 16 2^41 avg` evaluates Z + 6(sigma_2(M) +
  1/2) E + 3E^2 <= 4R max(1, d - ceil(log2 M)) at E = floor(g_4) on the grid R =
  2^k (1 + j/8): 62 of 295 grid points fail, the last at R = 16,384; none fail
  above. A hand proof would need a K = 4 Lemma G (g_4 <= (4/3) sqrt(R) +
  O(R^(1/4))) and the sum delta >= 1 regime; neither is written.

## Status (Part 2)

| Item                                       | Status                                         |
| ------------------------------------------ | ---------------------------------------------- |
| Theorem H(K), every K >= 3                 | by hand (`k3-case-a-lemma.md`)                 |
| Facts 1-4 at K = 4                         | by hand (above)                                |
| Slice cap at K = 4                         | by hand (above)                                |
| Zero-order term Z <= 3.75 U                | by hand (above)                                |
| Averaged inequality at K = 4               | open: obstruction 2 (E^2 ~ R), see above       |
| Pool route at K = 4                        | open: chord margin too small (obstruction 3)   |
| Rigid K = 4, R > 16,384 (grid)             | numerical only (`k4_scale avg`)                |
