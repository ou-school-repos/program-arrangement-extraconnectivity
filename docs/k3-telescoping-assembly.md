# K = 3: the complete telescoping theorem (assembly)

**See also** `docs/all-k-telescoping.md`: a scan-free hand proof for every K,
but with a very large constant. The case-B scan below is needed only for the
constant 60 at K = 3.

**Theorem K3.** For every finite S ⊂ A(n, 3) with |S| = R >= 1,

2 X(S) <= 2 CL(R) + 60 Delta(S)^2, CL(R) = R ceil(log2 R).

Provenance, in one line: every ingredient is a hand proof or Lean, **except case
B with heavy slice a_0 <= 5418**, which rests on the finite scan of
`docs/k3-heavy-slice-large-regime.md`. Without that row the theorem holds for
every S at which some coordinate is case A or the heavy slice exceeds 5418.

## Ingredients

1. **Slice recurrence (Lean, exact).** `cross_collisions_slice_recurrence`
   (`HullSliceRecurrence.lean`): X(S) = sum_s X(Q_s) + L_q, where the Q_s are
   the restricted slices along coordinate q (sets in A(n-1, 2)) and L_q = sum_s
   |boundary Q_s ∩ P|. The Lean statement slices along the last coordinate;
   permuting coordinates is an automorphism of A(n, 3) preserving X, U and
   sigma_3, so any q may be used. L_q is the quantity bounded in
   `docs/k3-case-a-lemma.md` (Fact 1 there identifies it with the slice
   boundaries in G[P]).
2. **K = 2 (Lean, C = 2).** `k2_telescope_exists` (`K2TelescopeGlue.lean`): for
   |Q| >= 2 some coordinate gives 2 L <= 2 drop + 2 Delta(Q)^2. The children are
   K = 1 sets, with X = 0 and Delta = 0 (one-point projection), so the
   recurrence gives 2 X(Q) <= 2 CL(|Q|) + 2 Delta(Q)^2 for every K = 2 set (for
   |Q| = 1 both sides are 0).
3. **The K = 3 step (C' = 60).** For every S with R >= 2 there is a coordinate q
   with

   2 L_q <= 2 drop_q + 60 (Delta(S)^2 - sum_s Delta(Q_s)^2), drop_q = CL(R) -
   sum_s CL(a_s).

   Proof by cases below.

## The K = 3 step, case by case

Write delta = delta^(q), Delta_q = sum_s Delta(Q_s). Since Delta(S) = delta +
Delta_q (Lev-Rudnev decomposition, `sigma_deficit_decomposition` in Lean) and
sum_s Delta(Q_s)^2 <= Delta_q^2,

Delta(S)^2 - sum_s Delta(Q_s)^2 >= (delta + Delta_q)^2 - Delta_q^2 = delta (E +
Delta_q) = B_q,

so a bound 2 L_q <= 2 drop_q + C' B_q implies the step.

- **R = 2.** Let the two points differ in k coordinates and take q among them.
  The slices are singletons, drop_q = 2. If k = 1 or 3 the two points of P are
  equal or non-adjacent, so L_q = 0. If k = 2, L_q = 2 <= drop_q. By hand.
- **Some coordinate q is case B** (a slice a_0 > 2^(d-1)). The case-B result
  gives 2 L_q <= 2 drop_q + C' (Delta^2 - sum Delta(Q_s)^2) at q with C' <= 8
  <= 60.
  - a_0 > 5418: by hand, C' = 8 (`k3-heavy-slice-large-regime.md`, Claim).
  - a_0 <= 5418: finite scan, C' = 4 (arithmetic scan to a_0 <= 5500 and the
    per-row refinement DP for a_0 <= 67), same doc. **Not a hand proof.**
  - A constant coordinate is the case t = 0: one slice, L_q = 0, drop_q = 0.
- **All three coordinates case A, R >= 3.** Let mu(R) = 3u^2 + 2u^3/(u+1)^2 -
  sigma_3(R) > 0 (u = R^(1/3); Lemma F of Route 14).
  - Some delta^(q) <= mu: Lemma PB' (Route 15) gives L_q <= R <= drop_q.
  - Otherwise every delta^(c) >= floor(mu) + 1 >= 1, so E >= 1 and:
    - E >= 2 g_3(R): Theorem H gives sum delta >= E/2, and the averaged
      inequality gives sum_q L_q <= 3R + 15 E^2 <= sum_q (drop_q + 30 B_q)
      ("Theorem H and the averaged inequality" in `k3-case-a-lemma.md`).
    - E < 2 g_3(R): Theorem D (Route 15) gives sum_q L_q <= sum_q (drop_q + 30
      B_q). In both sub-cases some q has L_q <= drop_q + 30 B_q, i.e. 2 L_q <= 2
      drop_q + 60 B_q. All by hand (the only numeric input is the 24-row table
      of Lemma F for R <= 26).

## Assembly

Fix S with R >= 2 and the coordinate q of the step. By the recurrence and the K
= 2 bound on each child:

2 X(S) = sum_s 2 X(Q_s) + 2 L_q <= sum_s (2 CL(a_s) + 2 Delta(Q_s)^2) + 2
(CL(R) - sum_s CL(a_s)) + 60 (Delta(S)^2 - sum_s Delta(Q_s)^2) <= 2 CL(R) + 60
Delta(S)^2,

using 2 <= 60 on the child terms. For R = 1 both sides are 0. QED.

## Status of the pieces

| Piece                             | Status                                       |
| --------------------------------- | -------------------------------------------- |
| Slice recurrence                  | Lean                                         |
| K = 2 step, C = 2                 | Lean                                         |
| Delta = delta + sum Delta(Q_s)    | Lean (`sigma_deficit_decomposition`)         |
| K = 3 case A, all R >= 3, C' = 60 | by hand (Routes 14-15; 24-row table R <= 26) |
| K = 3 case B, a_0 > 5418          | by hand                                      |
| K = 3 case B, a_0 <= 5418         | finite scan                                  |
| R = 2                             | by hand                                      |

## Does the pool dichotomy remove the case-B scan? Not directly.

- Lemma PB' needs only one case-A coordinate with delta^(q) <= mu, whatever the
  other coordinates are. So case B is needed only when every case-A coordinate
  has delta > mu.
- Theorem D also works one coordinate at a time when E < 2 g_3: for one case-A
  q, L_q <= H_a + H_b <= 2R/3 + (sigma_2(M) + 1/2) E + E^2/2, and the condition
  (sigma_2(M) + 1/2) + E/2 <= 30 mu' is the same as Theorem D's after dividing
  by 3. So a set with at least one case-A coordinate and E < 2 g_3 never needs
  the case-B row.
- What is left uncovered by hand: (i) sets with every coordinate case B, and
  (ii) sets with E >= 2 g_3 whose case-A coordinates all have delta^(q) > mu but
  too small for a single-coordinate B_q (Theorem H only bounds the sum of the
  three delta^(c)). At the case-B coordinate itself the pool bound L_q <= bP - R
  would need delta >~ sqrt(tR), and the available bound delta >= a_0 +
  sigma_2(a_0) + 2(b-1) - sigma_3(R) is vacuous for R below about 1,700. So the
  case-B small regime stays a scan for now.
