import Arrangement.EventualProfile
import Arrangement.SliceBasic
import Arrangement.FractureDefs
import Arrangement.FractureArith
import Arrangement.HullSliceRecurrence
import Arrangement.FractureGap
import Arrangement.FractureLadder
import Arrangement.EseqAttainmentResearch
import Arrangement.MaxDefectCollisions
import Arrangement.SliceBoxFiber
import Arrangement.CollisionBoundClosed
import Arrangement.KappaRangeClosed
import Arrangement.KappaTernaryClosed
import Arrangement.MixedBoxFiberExact
import Arrangement.MixedBoxErase
import Arrangement.LevRudnevThm24
import Arrangement.LevRudnevAttain
import Arrangement.LevRudnevSlope
import Arrangement.LevRudnevDeficit
import Arrangement.LevRudnevSlopeLinear
import Arrangement.LevRudnevSlopeSharp
import Arrangement.SemicubePlateau
import Arrangement.GeneralKappa
import Arrangement.GeneralKappaUpper
import Arrangement.StarPhaseTransition
import Arrangement.SliceCascade
import Arrangement.A94ProfileCascade
import Arrangement.A105WindowBootstrap
import Arrangement.A105BootstrapWalk
import Arrangement.A105SymbolExclusion
import Arrangement.DiagnosabilityBridge
import Arrangement.DiagnosabilityInstances
import Arrangement.SemicubeKappa
import Arrangement.SemicubeKappaTwo
import Arrangement.XiTwoThirds
import Arrangement.KappaAllG
import Arrangement.DefectRecursionBound
import Arrangement.StarCut
import Arrangement.ExtraConnectivity
import Arrangement.FullStarBasic
import Arrangement.PartialStarLinearUpper
import Arrangement.A43ExtraConnectivity
import Arrangement.A105HammingCut
import Arrangement.PenaltyExact
import Arrangement.Phase
import Arrangement.AlphabetLocalization
import Arrangement.AlphabetFreeze
import Arrangement.DefectCollisionHull
import Arrangement.HullSymbolDisjoint
import Arrangement.HullTailGluing
import Arrangement.SliceCodim2
import Arrangement.HullFixedK
import Arrangement.HullK2
import Arrangement.EdgeCollision
import Arrangement.HullK2General
import Arrangement.HullK2All
import Arrangement.HullK2Rect
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
Date: 2026-12-15
-/

/-!
# Claims: the statements this project proves

A reader-facing digest of the default `Proofs` library. Every theorem here
restates a result *by its full type* and discharges it with the existing
declaration, so the compiler checks that the digest says what the proofs prove.
Nothing is assumed: there are no axioms and no `sorry`, and `ProofAudit.lean`
re-checks that each claim here has no `sorryAx` in its dependency closure.

Companion file `ClaimsResearch.lean` covers the remaining `Research` library
(exact slice/profile arithmetic behind `A(10,5)` and shellability inputs) and the
`Refuted` library (statements shown false).

## Vocabulary (defined elsewhere; read these first)

| Name | Meaning |
| --- | --- |
| `ArrVertex n k` | injective `k`-sequences over `n` symbols: vertices of `A(n,k)` |
| `arr_adjacent` | two vertices differ in exactly one position |
| `Ank n k` | the arrangement graph `A(n,k)`: `ArrVertex n k` with adjacency `arr_adjacent` |
| `external_neighbors V` | vertices outside `V` adjacent to some member (vertex boundary) |
| `boundary_profile R n k` | `Φ_{n,k}(R)`: least `external_neighbors` over `R`-subsets |
| `E_seq R` | `E(R)`, cumulative popcount (OEIS A000788): max defect of `R` vertices |
| `sum_unique_roots V` | `Σ_p |π_p(V)|`, distinct roots after dropping coordinate `p` |
| `C_constant R` | internal collision constant of the Hamming ball |
| `can_embed_hypercube R n k` | embedding gate `k + ⌈log₂ R⌉ ≤ n ∧ ⌈log₂ R⌉ ≤ k` |
| `hamming_profile R n k` | `(R·k − E(R))(n−k) − C(R)`: boundary of the embedded Hamming ball |
| `sandwich_error R` | `E(R) + R² − R`, volume-only additive error |
| `ExtraConnectivity.IsGExtraCut F g` | `F` disconnects the graph and every surviving component has `≥ g+1` vertices |
| `ExtraConnectivity.kappa g n k` | `κ_g(A(n,k))`: least size of a `g`-extra cut (`ℕ∞`) |

## Headline findings (read this as the abstract)

Items 1–4, 6, 7 are **general theory** (Part I); 5 and 8 are finite instances
(Part II).

1. **Defect bound.** `R` vertices lose at most `E(R)` roots; this is tight and
   `E` is superadditive (§1).
2. **Boundary sandwich.** The least `R`-vertex boundary lies within an explicit
   volume-only error of the Hamming-ball value, which is attained (§2). The
   *exact* Hamming claim is **false** (see `ClaimsResearch.lean`, §R4).
3. **Eventual regime.** When `R² − R < n − k + 1`, minimizers have maximum
   defect and the profile is an exact formula in their collision count (§3).
4. **Extra-connectivity upper bounds** from stars: linear in `g`, and an exact
   closed form for the full star (§4).
5. **Exact value** `κ₀(A(4,3)) = 3` (§7) and `κ_g(A(10,5)) ≤ 298`, where the
   Hamming ball beats the full star (300) (§8).
6. **Reductions.** `κ_g` lower bounds follow from boundary-profile lower
   bounds, or from fault-resilience statements (§5).
7. **Penalty / phase comparison.** An exact identity prices a defect deficit at
   `ΔD·(n−k+1)` of boundary, giving the paper's asymptotic penalty theorem and
   a large-alphabet dominance result (§6).
8. **Star–slice crossover** at `A(10,5)`: 300 vs 298 (§9), and **failure of
   geometric compression** in `A(4,2)`: 5 → 7 (§10).
9. **Paper-level claims** (fracture gap, A000788 asymptotics, conjectures)
   stated as unasserted `Prop`s with a status table (`PaperLevel`).
10. **Conditional theorems** (Part III): `d`-boxes have zero cross-collisions
    (proved), and a power-of-two ladder giving the exact profile at `R = 2^d`
    once the alphabet slack exceeds `R² − R`, *assuming*
    `PowerOfTwoFractureGap`.
-/

namespace Arrangement.Claims

open Arrangement

/-- The arrangement graph `A(n,k)`: vertices are `ArrVertex n k` and two
vertices are adjacent exactly when they differ in one coordinate. This is the
same graph as `Arrangement.Ank` in `ArrDefs.lean`. -/
abbrev Ank (n k : ℕ) : SimpleGraph (ArrVertex n k) :=
  _root_.Ank n k

/-- **Paper adjacency characterization.** For injective tuples, differing in
exactly one coordinate is equivalent to agreeing away from some coordinate `p`
and replacing `u`'s symbol at `p` by one unused by `u`. -/
theorem ank_adj_iff_replace {n k : ℕ} (u v : ArrVertex n k) :
    (Ank n k).Adj u v ↔ arr_adjacent_replace u v :=
  _root_.Ank_adj_iff_replace u v

/-! # Part I. General theory (all `n`, `k`, `R`)

Every statement in this part is quantified over arbitrary `n`, `k`, and volume
`R` (subject only to the stated gates). -/

/-! ## §1 Defect framework -/

/-- **Superadditivity of A000788.** Splitting `x + y` into two parts loses at
least `min x y` defect to the interface. -/
theorem E_superadditive (x y : ℕ) :
    E_seq x + E_seq y + min x y ≤ E_seq (x + y) :=
  E_add_min_le x y

/-- **Defect bound.** Any `R` vertices of `A(n,k)` retain at least
`R·k − E(R)` distinct coordinate roots in total. -/
theorem defect_bound {n k : ℕ} (R : ℕ) (V : Finset (ArrVertex n k))
    (hR : V.card = R) :
    sum_unique_roots V ≥ R * k - E_seq R :=
  sum_unique_roots_lower_bound R V hR

/-- **Coordinate-fiber identity.** Boundary-edge count plus `|V|k` equals the
root count times `n − k + 1`. -/
theorem coordinate_fiber_identity {n k : ℕ} (V : Finset (ArrVertex n k))
    (hnk : k ≤ n) :
    total_coord_edges V + V.card * k =
      sum_unique_roots V * (n - k) + sum_unique_roots V :=
  total_coord_edges_eq V hnk

/-- **Collision charging.** Cross-collisions never exceed `R² − R`. -/
theorem collision_charging {n k : ℕ} (V : Finset (ArrVertex n k)) :
    cross_collisions V ≤ V.card * V.card - V.card :=
  cross_collision_bound_factor_one V

/-- **Exact defect–collision score identity.** With defect
`D(V) = R·k − Σ_p |π_p(V)|`, every `R`-set satisfies
`|∂V| + (n−k+1)·D(V) + X(V) = R·k·(n−k)`. Hence
`Φ = R·k·m − max_V ((m+1)·D(V) + X(V))`: the profile is a baseline minus the
best defect–collision score. -/
theorem score_identity {n k R : ℕ} (V : Finset (ArrVertex n k))
    (hV : V.card = R) (hnk : k ≤ n) :
    external_neighbors V + (n - k + 1) * (R * k - sum_unique_roots V) +
        cross_collisions V = R * k * (n - k) :=
  _root_.Arrangement.score_identity V hV hnk

/-- **Certified-bound interface.** Any upper bound `B` on the defect–collision
score of all `R`-sets gives the profile lower bound `R·k·m ≤ Φ + B`. Defect-
and collision-budget theorems plug in here; no extremizer needs to be known. -/
theorem profile_lower_of_score_bound {n k R B : ℕ} (hnk : k ≤ n)
    (hex : ∃ V : Finset (ArrVertex n k), V.card = R)
    (hB : ∀ V : Finset (ArrVertex n k), V.card = R →
      (n - k + 1) * (R * k - sum_unique_roots V) + cross_collisions V ≤ B) :
    R * k * (n - k) ≤ boundary_profile R n k + B :=
  _root_.Arrangement.profile_lower_of_score_bound hnk hex hB

/-- **Root–collision suppression.** Every set satisfies
`2·X(V) ≤ (sum_unique_roots V)²`. -/
theorem root_collision_suppression {n k : ℕ} (V : Finset (ArrVertex n k)) :
    2 * cross_collisions V ≤ sum_unique_roots V * sum_unique_roots V :=
  two_mul_cross_collisions_le_sq_roots V

/-- **Universal diagonal lower bound.** For `k ≥ 2`, the frozen defect-0
diagonal matching forces
`R² − R ≤ X_max + μ*·D_max`. -/
theorem slopeThreshold_diagonal_lower {k R : ℕ} (hk : 2 ≤ k) :
    R * R - R ≤
      collisionMax k R (maxRealizedDefect k R) +
        slopeThreshold k R * maxRealizedDefect k R :=
  charging_le_top_add_slopeThreshold_mul hk

/-- Along perfect-power volumes `R=a^k`, the finite-hull slope is at least a
constant multiple of `R/k` once the product box has enough symbols. -/
theorem slopeThreshold_linear_lower_on_powers {k a : ℕ}
    (hk : 2 ≤ k) (ha : 2 * k ≤ a) :
    3 * a ^ k ≤ 4 * k * slopeThreshold k (a ^ k) :=
  three_mul_pow_le_four_mul_slopeThreshold hk ha

/-- **Adjacent pairs never collide.** Counting ordered adjacent pairs inside `V`
(`adjOrdered V = 2·e₁(V)` by symmetry), `X(V) + a(V) ≤ R² − R`. -/
theorem collisions_avoid_adjacent_pairs {n k : ℕ} (V : Finset (ArrVertex n k)) :
    cross_collisions V + adjOrdered V ≤ V.card * V.card - V.card :=
  cross_collisions_add_adjOrdered_le V

/-- **Defect is dominated by induced edges.** `2·D(V) ≤ a(V)`: vertices sharing a
coordinate root are pairwise adjacent, and the coordinate fibers are disjoint. -/
theorem defect_le_induced_edges {n k R : ℕ} (V : Finset (ArrVertex n k))
    (hV : V.card = R) : 2 * DefectVal R V ≤ adjOrdered V :=
  two_mul_defect_le_adjOrdered V R hV

/-- **Defect and collisions share the quadratic budget.** `X + 2D ≤ R² − R`. -/
theorem collisions_add_two_defect_le {n k R : ℕ} (V : Finset (ArrVertex n k))
    (hV : V.card = R) :
    cross_collisions V + 2 * DefectVal R V ≤ R * R - R :=
  cross_collisions_add_two_mul_defect_le V R hV

/-- **Symbol-disjoint additivity (`k ≥ 3`).**  If two subsets of `A(n,k)` use
disjoint symbol alphabets, then their union has additive root total, additive
cross-collision count, additive cardinality, and additive defect. -/
theorem symbol_disjoint_additive {n k : ℕ} (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hdisj : Disjoint (usedSymbols V1) (usedSymbols V2)) :
    sum_unique_roots (V1 ∪ V2) =
        sum_unique_roots V1 + sum_unique_roots V2 ∧
      cross_collisions (V1 ∪ V2) =
        cross_collisions V1 + cross_collisions V2 ∧
      (V1 ∪ V2).card = V1.card + V2.card ∧
      DefectVal (V1.card + V2.card) (V1 ∪ V2) =
        DefectVal V1.card V1 + DefectVal V2.card V2 :=
  _root_.Arrangement.symbol_disjoint_additive hk hdisj

/-- **Strict `+2` tail gluing (`k ≥ 3`).** Gluing two finite-hull `R`-sets along
`k−2` shared tail symbols preserves their defects additively and gains two
cross-collisions: `C(k,r₁+r₂,d₁+d₂) ≥ C(k,r₁,d₁)+C(k,r₂,d₂)+2`. -/
theorem tail_gluing_collision_gain {k r1 r2 d1 d2 : ℕ} (hk : 3 ≤ k)
    (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2)
    (h1 : FeasibleDefect k r1 d1) (h2 : FeasibleDefect k r2 d2) :
    collisionMax k r1 d1 + collisionMax k r2 d2 + 2 ≤
      collisionMax k (r1 + r2) (d1 + d2) :=
  _root_.Arrangement.tail_gluing_collisionMax hk hr1 hr2 h1 h2

/-- **Collision maximizers are symbol-connected (`k ≥ 3`).** At any realized
defect `d`, an `R`-set maximizing cross-collisions cannot split into two
nonempty symbol-disjoint pieces. (Symbol sharing is weaker than graph
connectivity.) -/
theorem collision_max_symbol_connected {k R d : ℕ} (hk : 3 ≤ k)
    {H : Finset (ArrVertex (k * R) k)} (hHcard : H.card = R)
    (hHdef : DefectVal R H = d)
    (hHcoll : cross_collisions H = collisionMax k R d) :
    SymbolConnected H :=
  _root_.Arrangement.collisionMax_symbolConnected hk hHcard hHdef hHcoll

/-- **Connected-hull corollary.** A maximum-defect, collision-maximizing
frozen-hull set is symbol-connected. -/
theorem max_defect_collisionMax_symbol_connected {k R : ℕ} (hk : 3 ≤ k)
    (hR : 2 ≤ R)
    (hex : ∃ V : Finset (ArrVertex (k * R) k), V.card = R)
    {H : Finset (ArrVertex (k * R) k)} (hHcard : H.card = R)
    (hHdef : DefectVal R H = maxRealizedDefect k R)
    (hHcoll : cross_collisions H =
      collisionMax k R (maxRealizedDefect k R)) :
    SymbolConnected H :=
  _root_.Arrangement.maxDefect_collisionMax_symbolConnected hk hR hex
    hHcard hHdef hHcoll


/-! ### Codimension-2 slice identities (`k ≥ 3` structural input) -/

/-- **Codimension-2 boundary overlap identity (a).** For `p ≠ q`, the overlap
of the two coordinate boundaries is the slice sum of
`|P_zp|·|P_zq| − |P_zp ∩ P_zq| − |V_z|`. -/
theorem codim2_boundary_overlap_identity {n k : ℕ}
    (V : Finset (ArrVertex n k)) {p q : Fin k} (hpq : p ≠ q) :
    (coord_boundary V p ∩ coord_boundary V q).card =
      ∑ z ∈ V.image (fun v => drop2 v p q),
        ((slice2P V p q z).card * (slice2Q V p q z).card -
          (slice2P V p q z ∩ slice2Q V p q z).card -
          (slice2 V p q z).card) :=
  _root_.Arrangement.codim2_boundary_overlap_identity V hpq

/-- **Codimension-2 defect-pair identity (b).** The two coordinate defects sum
to the slice sum of `2|V_z| − |P_zp| − |P_zq|`. -/
theorem codim2_defect_pair_identity {n k : ℕ}
    (V : Finset (ArrVertex n k)) {p q : Fin k} (hpq : p ≠ q) :
    coordDefect V p + coordDefect V q =
      ∑ z ∈ V.image (fun v => drop2 v p q),
        (2 * (slice2 V p q z).card -
          (slice2P V p q z).card - (slice2Q V p q z).card) :=
  _root_.Arrangement.codim2_defect_pair_identity V hpq

/-- **Codimension-2 remaining-defect identity (c).** Coordinate defects away
from `p,q` decompose over the `(p,q)`-fibers. -/
theorem codim2_remaining_defect_identity {n k : ℕ}
    (V : Finset (ArrVertex n k)) {p q : Fin k} (hpq : p ≠ q) :
    ∑ r ∈ (Finset.univ.erase p).erase q, coordDefect V r =
      ∑ xy ∈ pairImage V p q,
        ∑ r ∈ (Finset.univ.erase p).erase q,
          coordDefect (slicePair V p q xy) r :=
  _root_.Arrangement.codim2_remaining_defect_identity V hpq

/-- **Codimension-2 score remainder identity (d).** The collision excess equals
`|V|·k·(n−k) − |∂V| − (n−k+1)·D(V)`. -/
theorem codim2_score_remainder_identity {n k : ℕ}
    (V : Finset (ArrVertex n k)) (hnk : k ≤ n) :
    V.card * k * (n - k) - external_neighbors V -
        (n - k + 1) * (V.card * k - sum_unique_roots V) =
      cross_collisions V :=
  _root_.Arrangement.codim2_score_remainder_identity V hnk

/-- **Codimension-2 multiplicity excess identity (d').** The collision excess
is `∑_w (mult V w − 1)`. -/
theorem codim2_collision_excess_identity {n k : ℕ}
    (V : Finset (ArrVertex n k)) :
    cross_collisions V = ∑ w : ArrVertex n k, (mult V w - 1) :=
  _root_.Arrangement.codim2_collision_excess_identity V

/-- **Codimension-2 overlap lower bound (e, left).** Every two-coordinate
boundary overlap is at most the collision excess. -/
theorem pair_overlap_le_cross_collisions {n k : ℕ}
    (V : Finset (ArrVertex n k)) {p q : Fin k} (hpq : p ≠ q) :
    (coord_boundary V p ∩ coord_boundary V q).card ≤ cross_collisions V :=
  _root_.Arrangement.pair_overlap_le_cross_collisions V hpq

/-- **Codimension-2 overlap upper bound (e, right).** The collision excess is at
most the sum of two-coordinate overlaps over unordered coordinate pairs. -/
theorem cross_collisions_le_pairOverlap_sum {n k : ℕ}
    (V : Finset (ArrVertex n k)) :
    cross_collisions V ≤ pairOverlapSum V :=
  _root_.Arrangement.cross_collisions_le_pairOverlap_sum V

/-- **Pair-sum upper bound from identities (a), (b).** For `p ≠ q`,
`I_pq + D_p + D_q ≤ Σ_z(|V_z|² − |V_z|)`. -/
theorem codim2_pair_overlap_defect_bound {n k : ℕ}
    (V : Finset (ArrVertex n k)) {p q : Fin k} (hpq : p ≠ q) :
    (coord_boundary V p ∩ coord_boundary V q).card +
        (coordDefect V p + coordDefect V q) ≤
      ∑ z ∈ V.image (fun v => drop2 v p q),
        ((slice2 V p q z).card * (slice2 V p q z).card -
          (slice2 V p q z).card) :=
  _root_.Arrangement.codim2_pair_overlap_defect_bound V hpq

/-- **Unconditional boundary lower bound with a quadratic error.**
`R·k·m ≤ |∂V| + (m−1)·D(V) + (R²−R)` in every `A(n,k)`. -/
theorem boundary_lower_edge_collision {n k R : ℕ} (V : Finset (ArrVertex n k))
    (hV : V.card = R) (hnk : k ≤ n) :
    R * k * (n - k) ≤
      external_neighbors V + (n - k - 1) * DefectVal R V + (R * R - R) :=
  boundary_lower_of_edge_collision V R hV hnk

/-- **Sharp `k = 2` root–collision envelope.** Every `W ⊆ A(n,2)` satisfies
`4·X(W) + 4·|W| ≤ (sum_unique_roots W)²`. -/
theorem k2_root_collision_envelope {n : ℕ} (W : Finset (ArrVertex n 2)) :
    4 * cross_collisions W + 4 * W.card ≤
      sum_unique_roots W * sum_unique_roots W :=
  four_mul_collisions_add_card_le_sq_roots_k2 W

/-- **Exact square-volume top defect at `k = 2`.** For `a ≥ 2`,
`D_max(2,a²) = 2a² − 2a`. -/
theorem maxRealizedDefect_two_square {a : ℕ} (ha : 2 ≤ a) :
    maxRealizedDefect 2 (a * a) = 2 * (a * a) - 2 * a :=
  maxRealizedDefect_two_sq ha

/-- **Exact square-volume maximum-defect collisions at `k = 2`.** For `a ≥ 2`,
`collisionMax(2,a²,2a²−2a) = 0`. -/
theorem collisionMax_two_square {a : ℕ} (ha : 2 ≤ a) :
    collisionMax 2 (a * a) (2 * (a * a) - 2 * a) = 0 :=
  collisionMax_two_sq ha

/-- **Exact square-volume slope threshold at `k = 2`.** For `a ≥ 2`,
`μ*(2,a²) = a(a+1)/2`. -/
theorem slopeThreshold_two_square {a : ℕ} (ha : 2 ≤ a) :
    slopeThreshold 2 (a * a) = a * (a + 1) / 2 :=
  slopeThreshold_two_sq ha

/-- **General `k = 2` hull, every volume `R ≥ 2`.** With `s*` the least integer
such that `4R ≤ s*²` (`s* = ⌈2√R⌉`): the maximum defect is `2R − s*`, the
collision count at that defect is `⌊s*²/4⌋ − R`, and the slope threshold is the
diagonal value `⌈(R²−R−C_max)/D_max⌉`. No assumption that `R` is a square. -/
theorem slopeThreshold_two_general {R : ℕ} (hR : 2 ≤ R) :
    slopeThreshold 2 R =
      (R * R - R - (G (sStar R) - R) + (2 * R - sStar R) - 1) /
        (2 * R - sStar R) :=
  slopeThreshold_two hR

theorem maxRealizedDefect_two_general {R : ℕ} (hR : 1 ≤ R) :
    maxRealizedDefect 2 R = 2 * R - sStar R :=
  maxRealizedDefect_two hR

theorem collisionMax_two_general {R : ℕ} (hR : 1 ≤ R) :
    collisionMax 2 R (2 * R - sStar R) = G (sStar R) - R :=
  collisionMax_two_top hR

/-- **Exact `k = 2` boundary profile, small volumes `R ≤ ⌊n²/4⌋`:**
`Φ_{n,2}(R) + R + G(s*(R)) = (n−1)·s*(R)`. -/
theorem boundary_profile_two_small {n R : ℕ} (hn : 2 ≤ n)
    (hRn : R ≤ G n) :
    boundary_profile R n 2 + R + G (sStar R) = (n - 1) * sStar R :=
  _root_.Arrangement.boundary_profile_two_small hn hRn

/-- **Exact `k = 2` boundary profile, large volumes `⌊n²/4⌋ < R ≤ n(n−1)`:**
with `R' = R + 1 − n`, `Φ_{n,2}(R) + R + G(s*(R')) = (n−1)·(s*(R') + 1)`. -/
theorem boundary_profile_two_large {n R : ℕ} (hn : 2 ≤ n) (hRG : G n < R)
    (hRn : R ≤ n * (n - 1)) :
    boundary_profile R n 2 + R + G (sStar (R + 1 - n)) =
      (n - 1) * (sStar (R + 1 - n) + 1) :=
  _root_.Arrangement.boundary_profile_two_large hn hRG hRn

/-- **Exact `g`-extra connectivity of `A(n,2)` for `g + 1 ≤ ⌊n²/4⌋`:**
the better of the smallest admissible rectangle boundary and the full-alphabet
rectangle boundary. -/
theorem kappa_two_formula {n g : ℕ} (hn : 2 ≤ n) (hgn : g + 1 ≤ G n) :
    ExtraConnectivity.kappa g n 2 =
      ((min (ExtraConnectivity.rectBoundary n (sStar (g + 1)))
          (ExtraConnectivity.rectBoundary n n) : ℕ) : ℕ∞) :=
  _root_.Arrangement.ExtraConnectivity.kappa_two_formula hn hgn

/-- **Top `g` range for `A(n,2)`:** for `g ≥ ⌊n²/4⌋`, no `g`-extra cut exists,
so `κ_g(A(n,2)) = ⊤`. -/
theorem kappa_two_top {n g : ℕ} (hg : G n ≤ g) :
    ExtraConnectivity.kappa g n 2 = ⊤ :=
  _root_.Arrangement.ExtraConnectivity.kappa_two_top hg

/-- **Alphabet localization.** Embedding a set into a larger alphabet
(`A(n,k) ↪ A(n',k)`, `n ≤ n'`) leaves both the root count (hence the defect) and
the cross-collision count unchanged. A vertex reached from `V` through two
coordinates only uses symbols already in `V`. So `D` and `X` are intrinsic to the
set, and the defect–collision hull `C_{n,k,R}(d)` is nondecreasing in `n`.
Stabilization for `n ≥ k·R` is `alphabet_freezing` below. -/
theorem alphabet_localization {n n' k : ℕ} (h : n ≤ n')
    (V : Finset (ArrVertex n k)) :
    sum_unique_roots (V.image (embedVertex h)) = sum_unique_roots V ∧
    cross_collisions (V.image (embedVertex h)) = cross_collisions V :=
  _root_.Arrangement.alphabet_localization h V

/-- **Alphabet freezing.** Every `R`-set of `A(n,k)`, for any `n`, is realized in
`A(k·R,k)` with the same root count (hence defect) and cross-collision count.
With `alphabet_localization` (the converse inclusion), the defect–collision hull
`C_{n,k,R}` is independent of `n` for `n ≥ k·R`. -/
theorem alphabet_freezing {n k R : ℕ} (hk : 0 < k)
    (V : Finset (ArrVertex n k)) (hcard : V.card = R) :
    ∃ W : Finset (ArrVertex (k * R) k), W.card = R ∧
      sum_unique_roots W = sum_unique_roots V ∧
      cross_collisions W = cross_collisions V :=
  _root_.Arrangement.alphabet_freezing hk V hcard

/-- **Frozen-hull profile bound.** A score bound `(m+1)·D + X ≤ B` checked only on
`R`-sets of the *fixed* alphabet `A(k·R,k)` (with the actual `m = n − k` as a
parameter) already bounds the profile in every `A(n,k)`:
`R·k·m ≤ Φ_{n,k}(R) + B`. This is the interface through which a finite
defect–collision hull `C_{k,R}` controls all large alphabets at once. -/
theorem profile_lower_of_frozen_bound {n k R B : ℕ} (hk : 0 < k) (hnk : k ≤ n)
    (hex : ∃ V : Finset (ArrVertex n k), V.card = R)
    (hB : ∀ W : Finset (ArrVertex (k * R) k), W.card = R →
      (n - k + 1) * (R * k - sum_unique_roots W) + cross_collisions W ≤ B) :
    R * k * (n - k) ≤ boundary_profile R n k + B :=
  _root_.Arrangement.profile_lower_of_frozen_bound hk hnk hex hB

/-! ## §2 Unconditional boundary sandwich -/

/-- **Global lower bound** for every vertex set, no embedding gate needed. -/
theorem global_boundary_lower_bound {n k : ℕ} (V : Finset (ArrVertex n k))
    (hnk : k ≤ n) :
    (V.card * k - E_seq V.card) * (n - k + 1) - V.card * k -
        2 * (V.card * V.card - V.card) ≤ external_neighbors V :=
  external_neighbors_lower_bound_global V hnk

/-- **Hamming witness.** On the embedding range some `R`-set has boundary
exactly `hamming_profile R n k`. -/
theorem hamming_witness_exists (R n k : ℕ) (h : can_embed_hypercube R n k) :
    ∃ V : Finset (ArrVertex n k), V.card = R ∧
      external_neighbors V = hamming_profile R n k :=
  hamming_witness R n k h

/-- **Capstone: the Hamming sandwich.** On the embedding range,
`Φ ≤ H ≤ Φ + E(R) + R² − R`, and `H` is attained. This is *not* an exact
isoperimetric theorem. -/
theorem boundary_sandwich (R n k : ℕ) (h : can_embed_hypercube R n k) :
    boundary_profile R n k ≤ hamming_profile R n k ∧
    hamming_profile R n k ≤ boundary_profile R n k + sandwich_error R ∧
    (∃ V : Finset (ArrVertex n k), V.card = R ∧
      external_neighbors V = hamming_profile R n k) :=
  arrangement_boundary_sandwich R n k h

/-- **First-order profile.** `Φ` is within `sandwich_error R` of the linear
Hamming term `(R·k − E(R))(n−k)`. -/
theorem boundary_first_order (R n k : ℕ) (h : can_embed_hypercube R n k) :
    boundary_profile R n k ≤ (R * k - E_seq R) * (n - k) ∧
    (R * k - E_seq R) * (n - k) ≤ boundary_profile R n k + sandwich_error R :=
  boundary_profile_first_order R n k h

/-! ## §3 Eventual regime (`R² − R < n − k + 1`) -/

/-- In the eventual regime every boundary minimizer has **maximum defect**. -/
theorem eventual_minimizer_has_max_defect {n k : ℕ} (R : ℕ)
    (h : can_embed_hypercube R n k) (hlarge : R * R - R < n - k + 1)
    (V : Finset (ArrVertex n k)) (hV : V.card = R)
    (hmin : external_neighbors V = boundary_profile R n k) :
    sum_unique_roots V = R * k - E_seq R :=
  eventual_max_defect R h hlarge V hV hmin

/-- **Exact profile identity** in the eventual regime. -/
theorem eventual_profile_identity {n k : ℕ} (R : ℕ)
    (h : can_embed_hypercube R n k) (hlarge : R * R - R < n - k + 1)
    (V : Finset (ArrVertex n k)) (hV : V.card = R)
    (hmin : external_neighbors V = boundary_profile R n k) :
    boundary_profile R n k + R * k + cross_collisions V =
      (R * k - E_seq R) * (n - k + 1) :=
  eventual_profile_formula R h hlarge V hV hmin

/-- **Characterization of Hamming exactness**: the Hamming ball is optimal iff no
maximum-defect set has *more* cross-collisions than a Hamming-valued one
(collisions are subtracted from the boundary, so the minimizer maximizes them
among maximum-defect sets). -/
theorem eventual_hamming_exact_iff_collisions {n k : ℕ} (R : ℕ)
    (h : can_embed_hypercube R n k) (hlarge : R * R - R < n - k + 1) :
    boundary_profile R n k = hamming_profile R n k ↔
      ∀ V : Finset (ArrVertex n k), V.card = R →
        sum_unique_roots V = R * k - E_seq R →
        ∀ W : Finset (ArrVertex n k), W.card = R →
          external_neighbors W = hamming_profile R n k →
          sum_unique_roots W = R * k - E_seq R →
          cross_collisions V ≤ cross_collisions W :=
  eventual_hamming_exact_iff R h hlarge

/-- **Conditional exact eventual threshold.** Suppose `H` is a reference
`R`-set with maximum defect `Dmax`, `H` maximizes collisions among all
maximum-defect `R`-sets, and the collision gain of every lower-defect set is
bounded by `μ` per unit of defect lost:
`X(S) ≤ X(H) + μ·(Dmax − D(S))`. Then once `μ ≤ m+1`, `H` minimizes the
boundary. No classification of extremizers is assumed. -/
theorem max_defect_minimizer_of_slope_bound {n k R Dmax μ : ℕ}
    (hnk : k ≤ n) {H : Finset (ArrVertex n k)} (hHcard : H.card = R)
    (hHdef : R * k - sum_unique_roots H = Dmax)
    (hDmax : ∀ S : Finset (ArrVertex n k), S.card = R →
      R * k - sum_unique_roots S ≤ Dmax)
    (hcoll : ∀ S : Finset (ArrVertex n k), S.card = R →
      R * k - sum_unique_roots S = Dmax →
      cross_collisions S ≤ cross_collisions H)
    (hslope : ∀ S : Finset (ArrVertex n k), S.card = R →
      R * k - sum_unique_roots S < Dmax →
      cross_collisions S ≤ cross_collisions H +
        μ * (Dmax - (R * k - sum_unique_roots S)))
    (hμ : μ ≤ n - k + 1) :
    ∀ S : Finset (ArrVertex n k), S.card = R →
      external_neighbors H ≤ external_neighbors S := by
  intro S hS
  have hHid := score_identity H hHcard hnk
  have hSid := score_identity S hS hnk
  by_cases hmax : R * k - sum_unique_roots S = Dmax
  · have hXle := hcoll S hS hmax
    rw [hHdef] at hHid
    have hSid' : external_neighbors S + (n - k + 1) * Dmax +
        cross_collisions S = R * k * (n - k) := by
      simpa [hmax] using hSid
    omega
  · have hDSle := hDmax S hS
    have hlt : R * k - sum_unique_roots S < Dmax := by omega
    have hXle := hslope S hS hlt
    let dS := R * k - sum_unique_roots S
    let Δ := Dmax - dS
    have hdadd : dS + Δ = Dmax := Nat.add_sub_of_le hDSle
    have hΔmul : μ * Δ ≤ (n - k + 1) * Δ := Nat.mul_le_mul_right Δ hμ
    have hscore : (n - k + 1) * dS + cross_collisions S ≤
        (n - k + 1) * Dmax + cross_collisions H := by
      have h1 : (n - k + 1) * dS + cross_collisions S ≤
          (n - k + 1) * dS + (cross_collisions H + μ * Δ) :=
        Nat.add_le_add_left hXle _
      have h2 : (n - k + 1) * dS + (cross_collisions H + μ * Δ) ≤
          (n - k + 1) * Dmax + cross_collisions H := by
        have hmul : (n - k + 1) * dS + (n - k + 1) * Δ =
            (n - k + 1) * Dmax := by
          rw [← Nat.mul_add, hdadd]
        omega
      exact le_trans h1 h2
    rw [hHdef] at hHid
    dsimp [dS] at hscore
    omega

/-- **Strict version.** If the slope threshold is strict, `μ < m+1`, then every
strictly lower-defect `R`-set has strictly larger boundary than `H`. -/
theorem max_defect_strict_of_slope_bound {n k R Dmax μ : ℕ}
    (hnk : k ≤ n) {H : Finset (ArrVertex n k)} (hHcard : H.card = R)
    (hHdef : R * k - sum_unique_roots H = Dmax)
    (hDmax : ∀ S : Finset (ArrVertex n k), S.card = R →
      R * k - sum_unique_roots S ≤ Dmax)
    (hslope : ∀ S : Finset (ArrVertex n k), S.card = R →
      R * k - sum_unique_roots S < Dmax →
      cross_collisions S ≤ cross_collisions H +
        μ * (Dmax - (R * k - sum_unique_roots S)))
    (hμ : μ < n - k + 1) :
    ∀ S : Finset (ArrVertex n k), S.card = R →
      R * k - sum_unique_roots S < Dmax →
      external_neighbors H < external_neighbors S := by
  intro S hS hlt
  have hHid := score_identity H hHcard hnk
  have hSid := score_identity S hS hnk
  have hDSle := hDmax S hS
  have hXle := hslope S hS hlt
  let dS := R * k - sum_unique_roots S
  let Δ := Dmax - dS
  have hdadd : dS + Δ = Dmax := Nat.add_sub_of_le hDSle
  have hΔpos : 0 < Δ := by
    dsimp [Δ, dS]
    omega
  have hμle : μ + 1 ≤ n - k + 1 := by omega
  have hΔmul : μ * Δ + Δ ≤ (n - k + 1) * Δ := by
    have h := Nat.mul_le_mul_right Δ hμle
    rw [Nat.add_mul, Nat.one_mul] at h
    exact h
  have hscore : (n - k + 1) * dS + cross_collisions S <
      (n - k + 1) * Dmax + cross_collisions H := by
    have h1 : (n - k + 1) * dS + cross_collisions S ≤
        (n - k + 1) * dS + (cross_collisions H + μ * Δ) :=
      Nat.add_le_add_left hXle _
    have h2 : (n - k + 1) * dS + (cross_collisions H + μ * Δ) <
        (n - k + 1) * Dmax + cross_collisions H := by
      have hmul : (n - k + 1) * dS + (n - k + 1) * Δ =
          (n - k + 1) * Dmax := by
        rw [← Nat.mul_add, hdadd]
      omega
    exact lt_of_le_of_lt h1 h2
  rw [hHdef] at hHid
  dsimp [dS] at hscore
  omega

/-- **Finite-hull threshold theorem.** For `n ≥ k·R` (`k > 0`), let `H` be an
embedding of a maximum-defect, collision-maximizing `R`-set in the frozen
alphabet `A(k·R,k)`. If the least finite-hull slope `μ*(k,R)` is at most
`n−k+1`, then `H` minimizes the boundary in `A(n,k)`. If the inequality is
strict, every strictly lower-defect `R`-set has strictly larger boundary. -/
theorem max_defect_minimizer_at_slopeThreshold {n k R : ℕ}
    (hk : 0 < k) (hnk : k ≤ n) (hkR : k * R ≤ n)
    (hexN : ∃ V : Finset (ArrVertex n k), V.card = R)
    (hμ : slopeThreshold k R ≤ n - k + 1) :
    ∃ H : Finset (ArrVertex n k),
      H.card = R ∧
      DefectVal R H = maxRealizedDefect k R ∧
      cross_collisions H = collisionMax k R (maxRealizedDefect k R) ∧
      (∀ S : Finset (ArrVertex n k), S.card = R →
        external_neighbors H ≤ external_neighbors S) ∧
      (slopeThreshold k R < n - k + 1 →
        ∀ S : Finset (ArrVertex n k), S.card = R →
          DefectVal R S < maxRealizedDefect k R →
          external_neighbors H < external_neighbors S) := by
  classical
  obtain ⟨V, hV⟩ := hexN
  obtain ⟨W0, hW0card, -, -⟩ := alphabet_freezing hk V hV
  obtain ⟨H0, hH0card, hH0def, hH0X⟩ :=
    exists_maxDefect_collisionMax (k := k) (R := R) ⟨W0, hW0card⟩
  let H : Finset (ArrVertex n k) := H0.image (embedVertex hkR)
  have hHcard : H.card = R := by
    dsimp [H]
    rw [Finset.card_image_of_injective _ (embedVertex_injective hkR)]
    exact hH0card
  have hHroots : sum_unique_roots H = sum_unique_roots H0 :=
    sum_unique_roots_embed hkR H0
  have hHX : cross_collisions H = cross_collisions H0 :=
    cross_collisions_embed hkR H0
  have hHdefVal : DefectVal R H = maxRealizedDefect k R := by
    unfold DefectVal
    rw [hHroots]
    exact hH0def
  have hHXeq : cross_collisions H = collisionMax k R (maxRealizedDefect k R) := by
    rw [hHX, hH0X]
  -- Defect of a set is unchanged by freezing/relabeling.
  have hDmax : ∀ S : Finset (ArrVertex n k), S.card = R →
      DefectVal R S ≤ maxRealizedDefect k R := by
    intro S hS
    obtain ⟨W, hWcard, hWroots, -⟩ := alphabet_freezing hk S hS
    have hD : DefectVal R S = DefectVal R W := by
      unfold DefectVal
      rw [hWroots]
    rw [hD]
    exact maxRealizedDefect_upper W hWcard
  have hcoll : ∀ S : Finset (ArrVertex n k), S.card = R →
      DefectVal R S = maxRealizedDefect k R →
      cross_collisions S ≤ cross_collisions H := by
    intro S hS hSdef
    obtain ⟨W, hWcard, hWroots, hWX⟩ := alphabet_freezing hk S hS
    have hD : DefectVal R S = DefectVal R W := by
      unfold DefectVal
      rw [hWroots]
    have hWdef : DefectVal R W = maxRealizedDefect k R := hD.symm.trans hSdef
    have hWle : cross_collisions W ≤
        collisionMax k R (maxRealizedDefect k R) := by
      unfold collisionMax
      apply Finset.le_sup
      simp [hWcard, hWdef]
    calc
      cross_collisions S = cross_collisions W := hWX.symm
      _ ≤ collisionMax k R (maxRealizedDefect k R) := hWle
      _ = cross_collisions H := hHXeq.symm
  have hslope : ∀ S : Finset (ArrVertex n k), S.card = R →
      DefectVal R S < maxRealizedDefect k R →
      cross_collisions S ≤ cross_collisions H +
        slopeThreshold k R *
          (maxRealizedDefect k R - DefectVal R S) := by
    intro S hS hlt
    obtain ⟨W, hWcard, hWroots, hWX⟩ := alphabet_freezing hk S hS
    have hD : DefectVal R S = DefectVal R W := by
      unfold DefectVal
      rw [hWroots]
    have hfeas : FeasibleDefect k R (DefectVal R S) :=
      ⟨W, hWcard, hD.symm⟩
    have hspec := slopeThreshold_spec k R (DefectVal R S) hfeas hlt
    have hWle : cross_collisions W ≤ collisionMax k R (DefectVal R S) := by
      unfold collisionMax
      apply Finset.le_sup
      simp [hWcard, hD.symm]
    calc
      cross_collisions S = cross_collisions W := hWX.symm
      _ ≤ collisionMax k R (DefectVal R S) := hWle
      _ ≤ collisionMax k R (maxRealizedDefect k R) +
            slopeThreshold k R *
              (maxRealizedDefect k R - DefectVal R S) := hspec
      _ = cross_collisions H +
            slopeThreshold k R *
              (maxRealizedDefect k R - DefectVal R S) := by rw [hHXeq]
  refine ⟨H, hHcard, hHdefVal, hHXeq, ?_, ?_⟩
  · exact max_defect_minimizer_of_slope_bound hnk hHcard hHdefVal
      hDmax hcoll hslope hμ
  · intro hltμ S hS hlt
    exact max_defect_strict_of_slope_bound hnk hHcard hHdefVal
      hDmax hslope hltμ S hS hlt

/-- **Unconditional existence form of the finite-hull threshold theorem.**
For `n ≥ k·R`, no separate existence hypothesis is needed. -/
theorem max_defect_minimizer_at_slopeThreshold_unconditional {n k R : ℕ}
    (hk : 0 < k) (hnk : k ≤ n) (hkR : k * R ≤ n)
    (hμ : slopeThreshold k R ≤ n - k + 1) :
    ∃ H : Finset (ArrVertex n k),
      H.card = R ∧
      DefectVal R H = maxRealizedDefect k R ∧
      cross_collisions H = collisionMax k R (maxRealizedDefect k R) ∧
      (∀ S : Finset (ArrVertex n k), S.card = R →
        external_neighbors H ≤ external_neighbors S) := by
  obtain ⟨W, hW⟩ := exists_finset_card_kR hk R
  have hexN : ∃ V : Finset (ArrVertex n k), V.card = R := by
    refine ⟨W.image (embedVertex hkR), ?_⟩
    rw [Finset.card_image_of_injective _ (embedVertex_injective hkR), hW]
  obtain ⟨H, hHcard, hHdef, hHX, hmin, -⟩ :=
    max_defect_minimizer_at_slopeThreshold hk hnk hkR hexN hμ
  exact ⟨H, hHcard, hHdef, hHX, hmin⟩

/-- **Exact frozen-hull reduction.** For `n ≥ max(k, k·R)` (`0 < k`), the
boundary profile is determined with equality by the single finite support
function `frozenMaxScore` on `R`-sets in `A(k·R,k)`. No witness or slope
hypothesis is needed. -/
theorem frozen_hull_exact {n k R : ℕ} (hk : 0 < k) (hnk : k ≤ n)
    (hkR : k * R ≤ n) :
    boundary_profile R n k + frozenMaxScore k R (n - k + 1) =
      R * k * (n - k) := by
  classical
  obtain ⟨W₀, hW₀⟩ := exists_finset_card_kR hk R
  have hne : (Finset.univ.powersetCard R :
      Finset (Finset (ArrVertex (k * R) k))).Nonempty :=
    ⟨W₀, Finset.mem_powersetCard_univ.mpr hW₀⟩
  obtain ⟨W, hWmem, hWsup⟩ := Finset.exists_mem_eq_sup _ hne
    (fun W : Finset (ArrVertex (k * R) k) =>
      (n - k + 1) * (R * k - sum_unique_roots W) + cross_collisions W)
  have hWcard : W.card = R := Finset.mem_powersetCard_univ.mp hWmem
  let V := W.image (embedVertex hkR)
  have hVcard : V.card = R := by
    rw [Finset.card_image_of_injective _ (embedVertex_injective hkR), hWcard]
  have hloc := alphabet_localization hkR W
  have hVid := score_identity V hVcard hnk
  have hup : boundary_profile R n k ≤ external_neighbors V :=
    boundary_profile_le V hVcard
  have hlow := profile_lower_of_frozen_bound hk hnk ⟨V, hVcard⟩
    (B := frozenMaxScore k R (n - k + 1)) (fun U hU => by
      unfold frozenMaxScore
      exact Finset.le_sup
        (f := fun W : Finset (ArrVertex (k * R) k) =>
          (n - k + 1) * (R * k - sum_unique_roots W) + cross_collisions W)
        (Finset.mem_powersetCard_univ.mpr hU))
  rw [hloc.1, hloc.2] at hVid
  change frozenMaxScore k R (n - k + 1) = _ at hWsup
  omega

/-- **Conditional witness-and-slope exactness for small alphabets.** If
`V₀ ⊆ A(n,k)` is an `R`-set with minimal root count over the frozen universe
`A(k·R,k)` and satisfies the coupled division-free slope bound
`X(W) ≤ X(V₀) + μ·(U(W) − U(V₀))`, then `μ ≤ n−k+1` gives exactness
`Φ_{n,k}(R) = |∂V₀|`. This applies even when `n < k·R` and does not require
`E(R)` to be attained. -/
theorem exact_profile_of_frozen_slope {n k R μ : ℕ} (hk : 0 < k) (hnk : k ≤ n)
    (V₀ : Finset (ArrVertex n k)) (hV₀ : V₀.card = R)
    (hroots : ∀ W : Finset (ArrVertex (k * R) k), W.card = R →
      sum_unique_roots V₀ ≤ sum_unique_roots W)
    (hslope : ∀ W : Finset (ArrVertex (k * R) k), W.card = R →
      cross_collisions W ≤
        cross_collisions V₀ + μ * (sum_unique_roots W - sum_unique_roots V₀))
    (hμ : μ ≤ n - k + 1) :
    boundary_profile R n k = external_neighbors V₀  :=
  _root_.Arrangement.exact_profile_of_frozen_slope hk hnk V₀ hV₀ hroots hslope hμ

/-- **Small-alphabet hull-threshold bridge (`n < k·R` allowed).** If an `R`-set
`V₀ ⊆ A(n,k)` already attains the frozen hull's top defect and top collision
count, then `slopeThreshold k R ≤ n − k + 1` gives `Φ_{n,k}(R) = |∂V₀|` without
requiring `k·R ≤ n`. -/
theorem exact_profile_at_slopeThreshold_of_witness {n k R : ℕ}
    (hk : 0 < k) (hnk : k ≤ n)
    (V₀ : Finset (ArrVertex n k)) (hV₀ : V₀.card = R)
    (hdef : DefectVal R V₀ = maxRealizedDefect k R)
    (hcoll : cross_collisions V₀ = collisionMax k R (maxRealizedDefect k R))
    (hμ : slopeThreshold k R ≤ n - k + 1) :
    boundary_profile R n k = external_neighbors V₀  :=
  _root_.Arrangement.exact_profile_at_slopeThreshold_of_witness hk hnk V₀ hV₀ hdef hcoll hμ

/-! ## §4 Extra-connectivity: star upper bounds -/

open ExtraConnectivity StarCut

/-- **Star residual structure.** Deleting the boundary of a partial star leaves
two connected pieces with no edges between them and `|S| ≤ |far S|`. -/
theorem star_residual_two_components {n k : ℕ} {v : ArrVertex n k}
    {S : Finset (ArrVertex n k)} (hk : 3 ≤ k) (hkn : k < n)
    (hS : PartialStar v S) :
    (∀ x ∈ S, ∀ y ∈ S, ReachIn S x y) ∧
    (∀ x ∈ far S, ∀ y ∈ far S, ReachIn (far S) x y) ∧
    (∀ x ∈ S, ∀ y ∈ far S, ¬ arr_adjacent x y) ∧
    Disjoint S (far S) ∧
    S ∪ far S = Finset.univ \ boundary S ∧
    S.Nonempty ∧
    S.card ≤ (far S).card :=
  star_cut_two_components hk hkn hS

/-- **A partial-star boundary is a `g`-extra cut** whenever `g + 1 ≤ |S|`. -/
theorem star_boundary_is_extra_cut {n k : ℕ} {v : ArrVertex n k}
    {S : Finset (ArrVertex n k)} (hk : 3 ≤ k) (hkn : k < n)
    (hS : PartialStar v S) (g : ℕ) (hg : g + 1 ≤ S.card) :
    IsGExtraCut (boundary S) g :=
  star_boundary_isGExtraCut hk hkn hS g hg

/-- **Linear-in-`g` upper bound:** `κ_g(A(n,k)) ≤ (g+1)·k·(n−k)`. -/
theorem kappa_linear_upper {n k : ℕ} (v : ArrVertex n k) (hk : 3 ≤ k)
    (hkn : k < n) (g : ℕ) (hg : g + 1 ≤ k * (n - k) + 1) :
    kappa g n k ≤ ((g + 1) * k * (n - k) : ℕ∞) :=
  PartialStarLinearUpper.kappa_le_linear_partial_star v hk hkn g hg

/-- **Full-star boundary formula:** `|∂ star(v)| = C(k,2)·(n−k)·(n−k+1)`. -/
theorem full_star_boundary_card {n k : ℕ} (hk : 3 ≤ k) (hkn : k < n)
    (v : ArrVertex n k) :
    (boundary (FullStar.fullStar v)).card =
      Nat.choose k 2 * (n - k) * (n - k + 1) :=
  FullStar.card_boundary_fullStar hk hkn v

/-- **Full-star upper bound:** `κ_g ≤ C(k,2)(n−k)(n−k+1)` for `g ≤ k(n−k)`. -/
theorem kappa_full_star_upper {n k : ℕ} (hk : 3 ≤ k) (hkn : k < n)
    (v : ArrVertex n k) (g : ℕ) (hg : g ≤ k * (n - k)) :
    kappa g n k ≤ ((Nat.choose k 2 * (n - k) * (n - k + 1) : ℕ) : ℕ∞) :=
  FullStar.kappa_le_fullStar_formula hk hkn v g hg

/-! ## §5 Reductions: lower bounds on `κ_g` -/

/-- **Profile ⇒ `κ_g` lower bound.** A uniform lower bound `LB` on
`boundary_profile r` for all admissible component sizes `r` bounds `κ_g`. -/
theorem kappa_lower_of_profile {n k g LB : ℕ}
    (hprof : ∀ r : ℕ, g + 1 ≤ r → 2 * r ≤ Fintype.card (ArrVertex n k) →
      LB ≤ boundary_profile r n k) :
    (LB : ℕ∞) ≤ kappa g n k :=
  kappa_ge_of_profile_lower hprof

/-- **Exactness schema.** A `g`-extra cut `F` whose size is below every
admissible profile value realizes `κ_g`. -/
theorem kappa_exact_of_cut_and_profile {n k g : ℕ}
    {F : Finset (ArrVertex n k)} (hcut : IsGExtraCut F g)
    (hprof : ∀ r : ℕ, g + 1 ≤ r → 2 * r ≤ Fintype.card (ArrVertex n k) →
      F.card ≤ boundary_profile r n k) :
    kappa g n k = (F.card : ℕ∞) :=
  kappa_eq_of_cut_of_profile_lower hcut hprof

/-- **Unconditional lower bound** on `κ_g` from the Hamming sandwich. -/
theorem kappa_lower_from_sandwich (g n k : ℕ) (hnk : k ≤ n) :
    (⨅ r : {r : ℕ // g + 1 ≤ r ∧ 2 * r ≤ Fintype.card (ArrVertex n k)},
        (max 0 (((r.1 * k - E_seq r.1) * (n - k)) -
          sandwich_error r.1) : ℕ∞)) ≤ kappa g n k :=
  kappa_ge_hamming_sandwich_lower g n k hnk

/-- **Fault-resilience ⇒ `κ_g` lower bound.** If every fault set of size `≤ B`
leaves a connected remainder or one containing all but `≤ g` survivors, then
`κ_g ≥ B + 1`. -/
theorem kappa_lower_of_fault_resilience {n k g B : ℕ}
    (hres : ∀ F : Finset (ArrVertex n k), F.card ≤ B →
      HasLargeComponentRemainder F g) :
    ((B + 1 : ℕ) : ℕ∞) ≤ kappa g n k :=
  kappa_ge_of_fault_resilience hres

/-! ## §6 Penalty and phase comparison (paper Theorem "asymptotic penalty") -/

/-- **Exact penalty identity.** If `V₁` has `ΔD` more distinct roots than `V₂`,
then `|∂V₁| + X(V₁) = |∂V₂| + X(V₂) + ΔD·(n−k+1)`. This is the unconditional
core of the paper's fixed-configuration asymptotic penalty theorem: no
dimension-independence of `X` is needed. -/
theorem penalty_identity {n k R ΔD : ℕ} (V₁ V₂ : Finset (ArrVertex n k))
    (h₁ : V₁.card = R) (h₂ : V₂.card = R) (hnk : k ≤ n)
    (hU : sum_unique_roots V₁ = sum_unique_roots V₂ + ΔD) :
    external_neighbors V₁ + cross_collisions V₁ =
      external_neighbors V₂ + cross_collisions V₂ + ΔD * (n - k + 1) :=
  penalty_exact V₁ V₂ h₁ h₂ hnk hU

/-- **Penalty in defect form**, matching the paper's `eq:penalty-expansion`:
`|∂V₁| + (X₁ + D₁) = |∂V₂| + (X₂ + D₂) + ΔD·(n−k)` with `D = R·k − U`. The
asymptotic statement `ΔD·(n−k) + O_R(1)` follows when `X₁+D₁` and `X₂+D₂` are
constant along the family. -/
theorem penalty_defect_form {n k R ΔD : ℕ} (V₁ V₂ : Finset (ArrVertex n k))
    (h₁ : V₁.card = R) (h₂ : V₂.card = R) (hnk : k ≤ n)
    (hU : sum_unique_roots V₁ = sum_unique_roots V₂ + ΔD) :
    external_neighbors V₁ + (cross_collisions V₁ + (R * k - sum_unique_roots V₁))
      = external_neighbors V₂ + (cross_collisions V₂ + (R * k - sum_unique_roots V₂))
        + ΔD * (n - k) :=
  penalty_defect V₁ V₂ h₁ h₂ hnk hU

/-- **Phase threshold.** A higher-defect set has no larger boundary iff its
collision advantage pays for the defect gap. -/
theorem higher_defect_wins_threshold {n k R ΔD : ℕ}
    (V₁ V₂ : Finset (ArrVertex n k))
    (h₁ : V₁.card = R) (h₂ : V₂.card = R) (hnk : k ≤ n)
    (hU : sum_unique_roots V₁ = sum_unique_roots V₂ + ΔD) :
    external_neighbors V₂ ≤ external_neighbors V₁ ↔
      cross_collisions V₁ ≤ cross_collisions V₂ + ΔD * (n - k + 1) :=
  higher_defect_wins_iff V₁ V₂ h₁ h₂ hnk hU

/-- **Large-alphabet dominance.** Once `R² − R < n − k + 1`, any set with strictly
more distinct roots than `V₂` has strictly larger boundary. -/
theorem large_alphabet_defect_dominates {n k R ΔD : ℕ}
    (V₁ V₂ : Finset (ArrVertex n k))
    (h₁ : V₁.card = R) (h₂ : V₂.card = R) (hnk : k ≤ n)
    (hU : sum_unique_roots V₁ = sum_unique_roots V₂ + ΔD)
    (hpos : 1 ≤ ΔD) (hlarge : R * R - R < n - k + 1) :
    external_neighbors V₂ < external_neighbors V₁ :=
  higher_defect_strictly_wins_global V₁ V₂ h₁ h₂ hnk hU hpos hlarge

/-- **Equal defect:** more cross-collisions means no larger boundary. -/
theorem equal_defect_more_collisions_wins {n k R : ℕ}
    (V₁ V₂ : Finset (ArrVertex n k))
    (h₁ : V₁.card = R) (h₂ : V₂.card = R) (hnk : k ≤ n)
    (hU : sum_unique_roots V₁ = sum_unique_roots V₂) :
    external_neighbors V₂ ≤ external_neighbors V₁ ↔
      cross_collisions V₁ ≤ cross_collisions V₂ :=
  equal_defect_collision_order V₁ V₂ h₁ h₂ hnk hU

/-! # Part II. Finite instances

Results about specific `A(n,k)`: certificates and worked examples of the general
theory, not general theorems. -/

/-! ## §7 First unconditional exact value -/

/-- **`κ₀(A(4,3)) = 3`.** Upper bound from a star; lower bound from a
kernel-checked certificate that deleting any ≤ 2 vertices leaves `A(4,3)`
connected. -/
theorem kappa_zero_A_4_3 : kappa 0 4 3 = (3 : ℕ∞) :=
  A43.kappa_zero_A43

/-! ## §8 `A(10,5)`: the Hamming ball beats the full star -/

/-- **The size-26 Hamming-ball boundary is a valid `g`-extra cut** in `A(10,5)`
for every `g ≤ 25`. -/
theorem A_10_5_hamming_is_extra_cut (g : ℕ) (hg : g ≤ 25) :
    IsGExtraCut (boundary A105.W) g :=
  A105.hamming_boundary_isGExtraCut g hg

/-- **`κ_g(A(10,5)) ≤ 298` for `g ≤ 25`**; the full-star bound is
`C(5,2)·5·6 = 300`. Exactness at 298 is *not* claimed (see `OpenProblems`). -/
theorem kappa_A_10_5_le_298 (g : ℕ) (hg : g ≤ 25) :
    kappa g 10 5 ≤ (298 : ℕ∞) :=
  A105.kappa_le_hamming_cut g hg

/-! ## §9 Star–slice crossover at `A(10,5)`, `R = 26` -/

/-- **Crossover.** The full star (26 vertices) has boundary 300, while the
26-vertex Hamming ball ("slice") has boundary 298: the star is not minimal. -/
theorem A_10_5_star_slice_crossover (v : ArrVertex 10 5) :
    (boundary (FullStar.fullStar v)).card = 300 ∧
    (boundary A105.W).card = 298 := by
  refine ⟨?_, (StarCut.card_boundary A105.W).trans A105.W_eval⟩
  rw [FullStar.card_boundary_fullStar (by norm_num) (by norm_num) v]
  decide

/-! ## §10 Failure of geometric compression (paper Theorem `nogo`) -/

/-- The vertex `[a, b]` of `A(4,2)` (symbols `0..3`). -/
def v42 (a b : Fin 4) (h : a ≠ b) : ArrVertex 4 2 :=
  ⟨![a, b], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- **Shifting symbol `3 → 1` can increase the boundary.** In `A(4,2)`, with
symbols renamed `1..4 ↦ 0..3`: `V' = {[4,3],[1,3]}` has boundary 5, and the
compressed set `{[4,1],[1,3]}` has boundary 7. -/
theorem compression_can_increase_boundary :
    ∃ V W : Finset (ArrVertex 4 2),
      external_neighbors V = 5 ∧ external_neighbors W = 7 := by
  refine ⟨{v42 3 2 (by decide), v42 0 2 (by decide)},
          {v42 3 0 (by decide), v42 0 2 (by decide)}, ?_, ?_⟩ <;> decide

/-! ## Paper-level claims (stated, not asserted)

Results the paper proves on paper, or conjectures, or cites, that have no Lean
proof here. Each is a `Prop` so that its exact meaning is machine-checked
(it typechecks against the real definitions) but **nothing is assumed**:
none of the theorems above depends on them. Statuses:

| Claim | Paper | Status |
| --- | --- | --- |
| `PowerOfTwoFractureGap` | Thm `fracture` | proved in `FractureGap.lean` (`Arrangement.power_of_two_fracture_gap`) |
| `PartitionGapArithmetic` | Lem `fracture-arith` | proved in `FractureArith.lean` (`Arrangement.partition_gap_arith`) |
| `SecondaryFractureGap` | Conj `secondary-gap` | **conjecture** |
| `EDelange` | Thm `delange` (Trollope, Delange) | cited classical result |
| `ENoLinearRecurrence` | Cor `transcend` | paper-proved; Lean: open |
| `ETwoRegular` | Prop `mahler` (consequence) | paper-proved; checked `m < 2048`; Lean: open |
| `CrossCollisionDensityBound` | Prop `sup-density` | paper-proved; checked `R < 4096`; Lean: open |
| `StarVsHammingClassification` | full-star vs embedded Hamming ball at `R = k·m+1` | checked `k ≤ 40`, `m ≤ 400` (11,711 embeddable pairs) by `scripts/check_star_vs_hamming.py`; Lean: open |

Not formalized at all (need definitions absent from Lean): the multiplicity
conjecture (needs isomorphism classes of connected subgraphs), defect continuity
(shape class unspecified in the paper), partial defect classification, the
full OGF/Mahler identities as power-series statements. The generic PMC bridge
from `κ_g` to `t_g = κ_g + g` is formalized in
`Arrangement/DiagnosabilityBridge.lean`; its arrangement-graph hypotheses have
not been instantiated here, and the boundary sandwich alone does not determine
`κ_g`.
-/

namespace PaperLevel

/-- **Trollope–Delange formula** (paper Thm `delange`): a continuous,
nowhere-differentiable, 1-periodic `Φ` with
`E(R) = ½·R·log₂R + R·Φ(log₂R)` for all `R ≥ 1`. Cited, not reproved. -/
def EDelange : Prop :=
  ∃ Φ : ℝ → ℝ, Continuous Φ ∧ Function.Periodic Φ 1 ∧
    (∀ x, ¬ DifferentiableAt ℝ Φ x) ∧
    ∀ R : ℕ, 1 ≤ R →
      (E_seq R : ℝ) = (1 / 2) * R * Real.logb 2 R + R * Φ (Real.logb 2 R)

/-- **No linear recurrence** (paper Cor `transcend`): `E` satisfies no linear
recurrence with constant coefficients, even eventually. -/
def ENoLinearRecurrence : Prop :=
  ¬ ∃ (r : ℕ) (c : Fin r → ℚ) (N : ℕ), 1 ≤ r ∧ ∀ m ≥ N,
    (E_seq (m + r) : ℚ) = ∑ i : Fin r, c i * E_seq (m + i)

/-- **Two-regular recursion** underlying the Mahler equation (paper Prop
`mahler`): `E(2m) = 2E(m) + m` and `E(2m+1) = 2E(m) + m + popcount m`. -/
def ETwoRegular : Prop :=
  ∀ m : ℕ, E_seq (2 * m) = 2 * E_seq m + m ∧
    E_seq (2 * m + 1) = 2 * E_seq m + m + popcount m

/-- **Cross-collision density bound** (paper Prop `sup-density`): with
`d = ⌈log₂ R⌉`, `f(R) = 4E(R) − R(2d+1) + 2^(d+1) ≥ 1`, hence
`X(HB_R) = (R − f(R))/2 < R/2`. -/
def CrossCollisionDensityBound : Prop :=
  ∀ R : ℕ, 1 ≤ R →
    1 ≤ (4 * E_seq R : ℤ) - R * (2 * bit_length (R - 1) + 1)
      + 2 ^ (bit_length (R - 1) + 1)

/-- **Full-star versus embedded Hamming ball at volume `R = k·(n−k)+1`.**
Among all `A(n,k)` where the Hamming ball of volume `k·(n−k)+1` embeds, its
boundary is at most the full-star boundary exactly at `A(10,5)` and `A(11,5)`.
The closed forms are `|∂star| = C(k,2)·m·(m+1)` and
`hamming_profile R n k`; this is a certified scan target, not yet a paper
theorem or Lean proof. -/
def StarVsHammingClassification : Prop :=
  ∀ n k : ℕ, 3 ≤ k → k < n →
    can_embed_hypercube (k * (n - k) + 1) n k →
      (hamming_profile (k * (n - k) + 1) n k ≤
          Nat.choose k 2 * (n - k) * (n - k + 1) ↔
        (n = 10 ∧ k = 5) ∨ (n = 11 ∧ k = 5))

end PaperLevel

/-! # Part III. Conditional theorems (proved from stated paper-level hypotheses)

Unlike `PaperLevel`, these *are* theorems. Their hypotheses name exactly what
remains unproved. -/

namespace Conditional

open PaperLevel

/-- **Power-of-two ladder (conditional).** Assume the power-of-two fracture gap
(`PowerOfTwoFractureGap`, paper-proved, not yet in Lean). If `B` is a `d`-box with
`2^d` vertices and the alphabet slack satisfies
`R² − R < max(1, d−1)·(n−k+1)` for `R = 2^d`, then `B` minimizes the boundary over all `2^d`-sets and
`Φ + (n−k+1)·E(2^d) = R·k·(n−k)`. -/
theorem power_of_two_ladder (hgap : PowerOfTwoFractureGap)
    {n k d : ℕ} (hnk : k ≤ n) {B : Finset (ArrVertex n k)}
    (hB : IsBox d B) (hcard : B.card = 2 ^ d)
    (hslack : 2 ^ d * 2 ^ d - 2 ^ d < max 1 (d - 1) * (n - k + 1)) :
    (∀ S : Finset (ArrVertex n k), S.card = 2 ^ d →
        external_neighbors B ≤ external_neighbors S) ∧
      boundary_profile (2 ^ d) n k = external_neighbors B ∧
      boundary_profile (2 ^ d) n k + (n - k + 1) * E_seq (2 ^ d) =
        2 ^ d * k * (n - k) := by
  have hBdef : defect B = E_seq (2 ^ d) := ((hgap n k d B hcard).1).2 hB
  have hBid := score_identity B hcard hnk
  have hX0 := IsBox.cross_collisions_eq_zero hB
  have hBdef' : 2 ^ d * k - sum_unique_roots B = E_seq (2 ^ d) := by
    unfold defect at hBdef
    rwa [hcard] at hBdef
  have hmin : ∀ S : Finset (ArrVertex n k), S.card = 2 ^ d →
      external_neighbors B ≤ external_neighbors S := by
    intro S hS
    have hSid := score_identity S hS hnk
    have hXS := cross_collision_bound_factor_one S
    rw [hS] at hXS
    by_cases hbox : IsBox d S
    · have hSdef : defect S = E_seq (2 ^ d) := ((hgap n k d S hS).1).2 hbox
      have hSX0 := IsBox.cross_collisions_eq_zero hbox
      have hSdef' : 2 ^ d * k - sum_unique_roots S = E_seq (2 ^ d) := by
        unfold defect at hSdef
        rwa [hS] at hSdef
      rw [hSdef', hSX0] at hSid
      rw [hBdef', hX0] at hBid
      omega
    · have hgp := (hgap n k d S hS).2 hbox
      have hne : 2 ^ d * k - sum_unique_roots S ≠ E_seq (2 ^ d) := by
        intro h
        apply hbox
        refine ((hgap n k d S hS).1).1 ?_
        unfold defect
        rwa [hS]
      have hlow := defect_bound (2 ^ d) S hS
      have hgp' : (2 ^ d * k - sum_unique_roots S) + max 1 (d - 1) ≤
          E_seq (2 ^ d) := by
        unfold defect at hgp
        rw [hS] at hgp
        omega
      rw [hBdef', hX0] at hBid
      have hmul : (n - k + 1) * ((2 ^ d * k - sum_unique_roots S) + max 1 (d - 1)) ≤
          (n - k + 1) * E_seq (2 ^ d) := Nat.mul_le_mul_left _ hgp'
      have hexp : (n - k + 1) * ((2 ^ d * k - sum_unique_roots S) + max 1 (d - 1)) =
          (n - k + 1) * (2 ^ d * k - sum_unique_roots S) +
            (n - k + 1) * max 1 (d - 1) := by ring
      have hcomm : (n - k + 1) * max 1 (d - 1) = max 1 (d - 1) * (n - k + 1) := by
        ring
      omega
  have hex : ∃ V : Finset (ArrVertex n k), V.card = 2 ^ d := ⟨B, hcard⟩
  have hprof : boundary_profile (2 ^ d) n k = external_neighbors B := by
    apply le_antisymm (boundary_profile_le B hcard)
    obtain ⟨S, hS, hSeq⟩ := boundary_profile_attained hex
    rw [← hSeq]
    exact hmin S hS
  refine ⟨hmin, hprof, ?_⟩
  rw [hprof]
  rw [hBdef', hX0] at hBid
  omega

end Conditional


/-! ## Promoted Research spine

Public restatements of the completed fracture, attainment, collision and
large-slack connectivity spine now compiled in the default `Proofs` library.
-/

/-- **Power-of-two fracture gap and equality.** -/
theorem power_of_two_fracture_gap_holds : PaperLevel.PowerOfTwoFractureGap :=
  Arrangement.power_of_two_fracture_gap

/-- **Power-of-two partition gap.** -/
theorem partition_gap_arithmetic_holds : PaperLevel.PartitionGapArithmetic :=
  Arrangement.partition_gap_arith

/-- **Slice-recursion upper bound on the maximum defect.** -/
theorem defect_le_Fk {K : ℕ} {n : ℕ} (S : Finset (ArrVertex n K)) :
    PaperLevel.defect S ≤ Fk K S.card :=
  Arrangement.defect_le_Fk K S

/-- **Lev–Rudnev Theorem 2.4** (list form, unconditionally in every dimension). -/
theorem T24_all (N : ℕ) (hN : 1 ≤ N) : T24 N :=
  Arrangement.T24_all N hN

/-- **Exact all-volume cube-order defect** in every dimension `K ≥ 1`. -/
theorem Fk_eq_cube : ∀ K R, Fk K R = cube K R :=
  Arrangement.Fk_eq_cube

/-- **All-`K` attainment.** In `A(K R, K)` the maximum realized defect of an
`R`-set is `K R − σ_K(R)`. -/
theorem maxRealizedDefect_eq_cube {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    maxRealizedDefect K R = cube K R :=
  Arrangement.maxRealizedDefect_eq_cube hK hR

/-- **All-volume root lower bound.** Every `R`-set has at least the cube-order
projection sum `σ_K(R)` distinct coordinate roots. -/
theorem sigma_le_sum_unique_roots {n K : ℕ} (W : Finset (ArrVertex n K)) :
    sigma K W.card ≤ sum_unique_roots W :=
  Arrangement.sigma_le_sum_unique_roots W

/-- **All-volume slicing deficit decomposition.** The global excess over
`σ_{k+1}` splits into pool excess, Theorem 2.4 slack, and child excesses. -/
theorem sigma_deficit_decomposition {n k : ℕ} (S : Finset (ArrVertex n (k + 1)))
    (s0 : Fin n) (hmax : ∀ s, (sliceAt S s).card ≤ (sliceAt S s0).card) :
    sum_unique_roots S - sigma (k + 1) S.card =
      ((projectionPool S).card - (sliceAt S s0).card) +
      ((sliceAt S s0).card + ∑ s : Fin n, sigma k (sliceAt S s).card -
        sigma (k + 1) S.card) +
      ∑ s : Fin n, (sum_unique_roots (sliceAt S s) - sigma k (sliceAt S s).card) :=
  Arrangement.sigma_deficit_decomposition S s0 hmax

/-- **Exact mixed-box fiber identity.** For a full product box with
pairwise-disjoint coordinate pools, any avoiding subset satisfies
`X(restrict_s Q) + |∂_s Q ∩ P| = Σ_p (|P_p|·|π_p Q| − |Q|)`. -/
theorem mixed_box_fiber_exact {m k : ℕ} (s : Fin (m + 1))
    (Pbox : Fin k → Finset (Fin (m + 1)))
    (hdisj : ∀ p q : Fin k, p ≠ q → Disjoint (Pbox p) (Pbox q))
    (havoid : ∀ w ∈ poolBox Pbox, Avoids s w)
    {Q : Finset (ArrVertex (m + 1) k)} (hQP : Q ⊆ poolBox Pbox) :
    let hQ : ∀ q ∈ Q, Avoids s q := fun q hq => havoid q (hQP hq)
    cross_collisions (restrictFinset s Q hQ) +
        (sliceBoundary s Q ∩ poolBox Pbox).card =
      ∑ p : Fin k, ((Pbox p).card * unique_roots p Q - Q.card) :=
  Arrangement.mixed_box_fiber_exact s Pbox hdisj havoid hQP

/-- **Mixed-box erasure collision bound.** Erasing any `T` from a full
pool box leaves at most `|T|·(K−1)` cross-collisions. -/
theorem cross_collisions_erase_poolBox_le {n K : ℕ}
    (Pbox : Fin K → Finset (Fin n)) (T : Finset (ArrVertex n K)) :
    cross_collisions (poolBox Pbox \ T) ≤ T.card * (K - 1) :=
  Arrangement.cross_collisions_erase_poolBox_le Pbox T

/-- **Existence of maximum-defect sets throughout the binary-ternary range.** -/
theorem exists_maxDefect_of_le_three_two_pow {k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R)
    (hbound : R ≤ 3 * 2 ^ (k - 1)) :
    ∃ S : Finset (ArrVertex (k * R) k), S.card = R ∧
      R * k - sum_unique_roots S = E_seq R :=
  Arrangement.exists_maxDefect_of_le_three_two_pow hk hR hbound

/-- **Converse range bound for maximal defect.** -/
theorem defect_eq_E_seq_le_three_two_pow {n k R : ℕ} (hk : 1 ≤ k)
    (S : Finset (ArrVertex n k)) (hS : S.card = R)
    (hD : R * k - sum_unique_roots S = E_seq R) :
    R ≤ 3 * 2 ^ (k - 1) :=
  Arrangement.defect_eq_E_seq_le_three_two_pow hk S hS hD

/-- **Exact attainment range of `E_seq`.** -/
theorem maxRealizedDefect_eq_E_seq_iff {k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R) :
    maxRealizedDefect k R = E_seq R ↔ R ≤ 3 * 2 ^ (k - 1) :=
  Arrangement.maxRealizedDefect_eq_E_seq_iff hk hR

/-- **Top collision bound across the two-band range.** -/
theorem cross_collisions_le_Xi :
    ∀ (K : ℕ), 1 ≤ K →
      ∀ {n R : ℕ} (S : Finset (ArrVertex n K)),
        S.card = R → PaperLevel.defect S = E_seq R →
        cross_collisions S ≤ Xi K R :=
  Arrangement.cross_collisions_le_Xi

/-- **Power-of-two slope bound.** For `2 ≤ d ≤ k`, the fracture gap and the
zero-collision box top give `μ*(k,2^d) ≤ ceil((4^d-2^d)/(d-1))`. -/
theorem slopeThreshold_power_two {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d)
    (hdk : d ≤ k) :
    slopeThreshold k (2 ^ d) ≤
      (2 ^ d * 2 ^ d - 2 ^ d + (d - 1) - 1) / (d - 1) := by
  have hR : 1 ≤ 2 ^ d := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hmax : maxRealizedDefect k (2 ^ d) = E_seq (2 ^ d) := by
    apply (maxRealizedDefect_eq_E_seq_iff (by omega) hR).2
    have hpow : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hdk
    have htop : 2 ^ k ≤ 3 * 2 ^ (k - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [show 2 ^ (j + 1) = 2 * 2 ^ j by rw [pow_succ]; ring,
        show j + 1 - 1 = j by omega]
      omega
    omega
  have hgap : ∀ e : ℕ, FeasibleDefect k (2 ^ d) e →
      e < maxRealizedDefect k (2 ^ d) →
      e + (d - 1) ≤ maxRealizedDefect k (2 ^ d) := by
    intro e hfe helt
    rcases hfe with ⟨W, hWcard, hWdef⟩
    have hdef : PaperLevel.defect W = e := by
      simpa [PaperLevel.defect, DefectVal, hWcard] using hWdef
    have hnotbox : ¬ PaperLevel.IsBox d W := by
      intro hbox
      have heq := (power_of_two_fracture_gap (k * 2 ^ d) k d W hWcard).1.mpr hbox
      have heqE : e = E_seq (2 ^ d) := by
        calc
          e = PaperLevel.defect W := hdef.symm
          _ = E_seq (2 ^ d) := heq
      omega
    have hg := (power_of_two_fracture_gap (k * 2 ^ d) k d W hWcard).2 hnotbox
    rw [hdef] at hg
    rw [hmax]
    exact hg
  have htopcoll : collisionMax k (2 ^ d) (maxRealizedDefect k (2 ^ d)) = 0 := by
    rw [hmax]
    exact collisionMax_pow_two_of_le (by omega) hdk
  have hs := slopeThreshold_le_gap k (2 ^ d) (d - 1) (by omega) hgap
  rw [htopcoll] at hs
  simpa [Nat.sub_sub] using hs

/-- **Fixed-dimension slope upper bound** from the root-pair collision estimate. -/
theorem slopeThreshold_fixedK_upper {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    slopeThreshold K R ≤ (sigma K R ^ 2 + 2 * sigma K R + cube K R + 1) / 2 :=
  Arrangement.slope_upper_bound hK hR

/-- **Universal diagonal slope lower bound** in terms of the cube-order defect. -/
theorem slopeThreshold_fixedK_lower {K R : ℕ} (hK : 2 ≤ K) (hR : 1 ≤ R) :
    2 * (R * R - R) ≤ sigma K R ^ 2 + 2 * (slopeThreshold K R * cube K R) :=
  Arrangement.slope_lower_bound hK hR

/-- **Top collision bound at maximum defect.** -/
theorem two_mul_collisionMax_top_le {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    2 * collisionMax K R (maxRealizedDefect K R) ≤ sigma K R ^ 2 :=
  Arrangement.two_mul_collisionMax_top_le hK hR

/-- **Root-pair slope upper bound**, `O(R^(2-2/K))`; see
`slope_linear_upper_bound` for the linear one. -/
theorem slope_upper_bound {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    slopeThreshold K R ≤ (sigma K R ^ 2 + 2 * sigma K R + cube K R + 1) / 2 :=
  Arrangement.slope_upper_bound hK hR

/-- **Universal diagonal slope lower bound** in terms of the cube-order defect. -/
theorem slope_lower_bound {K R : ℕ} (hK : 2 ≤ K) (hR : 1 ≤ R) :
    2 * (R * R - R) ≤ sigma K R ^ 2 + 2 * (slopeThreshold K R * cube K R) :=
  Arrangement.slope_lower_bound hK hR

/-- **Small-deficit overlap bound**: the vertices reached through two given
coordinates number at most `4|W| + Δ²`, with `Δ = U(W) - σ_K(|W|)`. -/
theorem coord_overlap_le_deficit {n k : ℕ} (W : Finset (ArrVertex n k)) {p q : Fin k}
    (hpq : p ≠ q) :
    (coord_boundary W p ∩ coord_boundary W q).card ≤
      4 * W.card + (sum_unique_roots W - sigma k W.card) ^ 2 :=
  Arrangement.overlap_le W hpq

/-- **Linear slope upper bound** for every fixed `K`. -/
theorem slope_linear_upper_bound {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    slopeThreshold K R ≤ ((K * K - K) * (4 * R + cube K R) + 1) / 2 :=
  Arrangement.slope_linear_upper_bound hK hR

/-- **Linear slope lower bound** at every large volume, so `μ* = Θ_K(R)`. -/
theorem slope_linear_lower_bound {K R : ℕ} (hK : 2 ≤ K) (hR : (K * 2 ^ K) ^ K < R) :
    R ≤ 2 * K * slopeThreshold K R :=
  Arrangement.slope_linear_lower_bound hK hR

/-- **Top collisions are linear in `R`** for fixed `K`. -/
theorem collisionMax_top_le_linear {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    collisionMax K R (maxRealizedDefect K R) ≤ 2 * (K * K - K) * R :=
  Arrangement.collisionMax_top_le_linear hK hR

/-- **Exact profile at slack linear in `R`.** -/
theorem exact_profile_linear_slack {n K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hn : K * R ≤ n)
    (hslack : ((K * K - K) * (4 * R + cube K R) + 1) / 2 ≤ n - K + 1) :
    boundary_profile R n K + K * R +
        collisionMax K R (maxRealizedDefect K R) =
      (n - K + 1) * sigma K R :=
  Arrangement.exact_profile_linear_slack hK hR hn hslack

/-- **`σ` is constant on the last `s` volumes below a semi-cube.** -/
theorem sigma_semicube_sub {n s i d : ℕ} (hi : i < n + 1) (hd : d < s) :
    sigma (n + 1) (chainSize (n + 1) ((n + 1) * s + i) - d) =
      bsig (n + 1) ((n + 1) * s + i) :=
  Arrangement.sigma_semicube_sub n s i d hi hd

/-- **Punctured semi-cubes** force at least `(K-1)d` collisions at maximum defect. -/
theorem collisionMax_semicube_lower {K s i d : ℕ} (hK : 1 ≤ K) (hi : i < K) (hd : d < s) :
    (K - 1) * d ≤
      collisionMax K ((s + 1) ^ i * s ^ (K - i) - d)
        (maxRealizedDefect K ((s + 1) ^ i * s ^ (K - i) - d)) :=
  Arrangement.collisionMax_semicube_lower hK hi hd

/-- **Box containment below a semi-cube** (`K ≥ 3`). -/
theorem inBox_below {n k s i d : ℕ} (hk : 2 ≤ k) (hi : i < k + 1) (hd : d < s)
    (S : Finset (ArrVertex n (k + 1)))
    (hS : S.card = (s + 1) ^ i * s ^ (k + 1 - i) - d)
    (hU : sum_unique_roots S = boxSigma (k + 1) s i) :
    InBox S s ((s + 1) ^ i * s ^ (k + 1 - i)) :=
  Arrangement.inBox_below hk hi hd S hS hU

/-- **Exact top collisions below every semi-cube:** `C_max(K, M-d) = (K-1)d`. -/
theorem collisionMax_semicube {K s i d : ℕ} (hK : 3 ≤ K) (hi : i < K) (hd : d < s) :
    collisionMax K ((s + 1) ^ i * s ^ (K - i) - d)
        (maxRealizedDefect K ((s + 1) ^ i * s ^ (K - i) - d)) = (K - 1) * d :=
  Arrangement.collisionMax_semicube hK hi hd

/-- **Profile step:** `Φ(M-d) = Φ(M) + d`. -/
theorem profile_below_semicube {K s i d m : ℕ} (hK : 3 ≤ K) (hi : i < K) (hd : d < s)
    (hm : ((s + 1) ^ i * s ^ (K - i) * K) ^ 4 ≤ m) :
    boundary_profile ((s + 1) ^ i * s ^ (K - i) - d) (K + m) K =
      boundary_profile ((s + 1) ^ i * s ^ (K - i)) (K + m) K + d :=
  Arrangement.profile_below_semicube hK hi hd hm

/-- **`κ_g` plateau below every semi-cube.** -/
theorem kappa_semicube_plateau {K s i m g : ℕ} (hK : 3 ≤ K) (hs : 1 ≤ s) (hi : i < K)
    (hg1 : (s + 1) ^ i * s ^ (K - i) - s ≤ g) (hg2 : g < (s + 1) ^ i * s ^ (K - i))
    (hm : ((s + 1) ^ i * s ^ (K - i) * K) ^ 4 ≤ m) :
    ExtraConnectivity.kappa g (K + m) K =
      (((m + 1) * boxSigma K s i - (s + 1) ^ i * s ^ (K - i) * K : ℕ) : ℕ∞) :=
  Arrangement.kappa_semicube_plateau hK hs hi hg1 hg2 hm

/-- **No logarithm up to the ternary band:** `3X ≤ 2R` at defect `E(R)`. -/
theorem three_mul_cross_collisions_le {n K R : ℕ} (hK : 1 ≤ K)
    (hR : R ≤ 3 * 2 ^ (K - 1)) (S : Finset (ArrVertex n K)) (hS : S.card = R)
    (hd : PaperLevel.defect S = E_seq R) :
    3 * cross_collisions S ≤ 2 * R :=
  Arrangement.three_mul_cross_collisions_le hK hR S hS hd

/-- **`κ_g` plateau below the semi-cubes `s²`, `s(s+1)` (`K = 2`).** -/
theorem kappa_two_semicube_plateau {n s i g : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) (hi : i < 2)
    (hg1 : (s + 1) ^ i * s ^ (2 - i) - s ≤ g) (hg2 : g < (s + 1) ^ i * s ^ (2 - i))
    (hG : (s + 1) ^ i * s ^ (2 - i) ≤ G n) :
    ExtraConnectivity.kappa g n 2 =
      ((min (rectBoundary n (boxSigma 2 s i)) (rectBoundary n n) : ℕ) : ℕ∞) :=
  Arrangement.kappa_two_semicube_plateau hn hs hi hg1 hg2 hG

/-- **Exact two-band bridge.** The cube-order defect agrees with the binary
value `E_seq` exactly when `R ≤ 3·2^(K−1)`. -/
theorem sigma_add_E_seq_eq_mul_iff {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    sigma K R + E_seq R = K * R ↔ R ≤ 3 * 2 ^ (K - 1) :=
  Arrangement.sigma_add_E_seq_eq_iff hK hR

/-- **Monotonicity of the projection recursion `σ_K`.** -/
theorem sigma_mono : ∀ (K : ℕ) {a b : ℕ}, a ≤ b → sigma K a ≤ sigma K b :=
  Arrangement.sigma_mono

/-- **All-`(K,g)` large-slack extra-connectivity sandwich.** -/
theorem kappa_all_g_sandwich {K m g : ℕ} (hK : 3 ≤ K)
    (hm : ((g + 1) * K) ^ 4 ≤ m) :
    ((((m + 1) * sigma K (g + 1) - kappaError K g : ℕ) : ℕ∞) ≤
        kappa g (K + m) K ∧
      kappa g (K + m) K ≤
        (((m + 1) * sigma K (g + 1) - (g + 1) * K : ℕ) : ℕ∞)) :=
  Arrangement.kappa_all_g_sandwich hK hm

/-- **Frozen Hamming-ball collision value.** -/
theorem cross_collisions_hamming_ball_frozen {k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R)
    (hd : bit_length (R - 1) ≤ k) :
    cross_collisions
      (hamming_ball_subset R (k * R) k (bit_length (R - 1)) hd
        (by
          have hnk : k + bit_length (R - 1) ≤ k * R := by
            by_cases hR1 : R = 1
            · subst R
              have hd0 : bit_length (1 - 1) = 0 := by
                rw [show (1 : ℕ) - 1 = 0 by omega, bit_length_eq_size]
                simp
              rw [hd0]
              omega
            · have hR2 : 2 ≤ R := by omega
              have hkR : 2 * k ≤ k * R := by
                rw [Nat.mul_comm 2 k]
                exact Nat.mul_le_mul_left k hR2
              omega
          exact hnk)) =
      C_constant R - E_seq R :=
  Arrangement.cross_collisions_hamming_ball_frozen hk hR hd

/-- **Eventual Hamming exactness throughout the binary range.** -/
theorem eventual_hamming_exact {N K R : ℕ}
    (h : can_embed_hypercube R N K)
    (hlarge : R * R - R < N - K + 1) :
    boundary_profile R N K = hamming_profile R N K :=
  Arrangement.ExtraConnectivity.eventual_hamming_exact h hlarge

/-- **Unconditional exact `κ_g` at large slack (non-plateau points).** -/
theorem kappa_exact_closed {n' k g : ℕ} (hk : 2 ≤ k) (hg : g + 1 ≤ 2 ^ (k + 1))
    (hne : g + 1 ≠ 2 ^ (k + 1) - 1) (hm : ((g + 1) * (k + 1)) ^ 4 ≤ n' - k) :
    kappa g (n' + 1) (k + 1) =
      (hamming_profile (g + 1) (n' + 1) (k + 1) : ℕ∞) :=
  Arrangement.ExtraConnectivity.kappa_exact_closed hk hg hne hm

/-- **Unified exact `κ_g` across the full binary range, plateau included.** -/
theorem kappa_range_closed {n' j g : ℕ} (hj : 1 ≤ j)
    (hg : g + 1 ≤ 2 ^ ((j + 1) + 1))
    (hm : (2 ^ ((j + 1) + 1) * ((j + 1) + 1)) ^ 4 ≤ n' - (j + 1)) :
    kappa g (n' + 1) ((j + 1) + 1) =
      (if g + 1 = 2 ^ ((j + 1) + 1) - 1
        then hamming_profile (2 ^ ((j + 1) + 1)) (n' + 1) ((j + 1) + 1)
        else hamming_profile (g + 1) (n' + 1) ((j + 1) + 1) : ℕ) :=
  Arrangement.ExtraConnectivity.kappa_range_closed hj hg hm

/-- **Connected strong ternary lift.** In ambient dimension `n > 2k+2`, every
volume `2^(k+1)+b` (`1 ≤ b ≤ 2^k`) is realized by a connected set of bounded
symbol support with maximum defect `E_seq R` and top collision count
`k·b − 2E_seq b`. -/
theorem exists_ternary_lift_strong (k b n : ℕ) (hk : 2 ≤ k) (hb1 : 1 ≤ b)
    (hb : b ≤ 2 ^ k) (hn : 2 * k + 2 < n) :
    ∃ S : Finset (ArrVertex n (k + 1)),
      S.card = 2 ^ (k + 1) + b ∧
      (2 ^ (k + 1) + b) * (k + 1) - sum_unique_roots S = E_seq (2 ^ (k + 1) + b) ∧
      cross_collisions S = k * b - 2 * E_seq b ∧
      (ExtraConnectivity.usedSyms S).card ≤ 2 * k + 3 ∧
      (∀ x ∈ S, ∀ y ∈ S, ReachIn S x y) :=
  Arrangement.exists_ternary_lift_strong k b n hk hb1 hb hn

/-- **Complete ternary-band `κ_g` theorem.** For `K = k+1 ≥ 3`,
`2^K < g+1 ≤ 3·2^{K-1}`, and uniform slack `(3·2^{K-1}·K)^4 ≤ n'−k`, the exact
large-slack value is the ternary profile, except at the two top volumes where
the second plateau makes both equal to the closed-box profile at `3·2^{K-1}`. -/
theorem kappa_ternary_range_closed {n' k g : ℕ} (hk : 2 ≤ k)
    (hglo : 2 ^ (k + 1) < g + 1)
    (hghi : g + 1 ≤ 3 * 2 ^ k)
    (hslack : (3 * 2 ^ k * (k + 1)) ^ 4 ≤ n' - k) :
    ExtraConnectivity.kappa g (n' + 1) (k + 1) =
      (if 3 * 2 ^ k - 1 ≤ g + 1
        then ternary_profile (3 * 2 ^ k) (n' + 1) (k + 1)
        else ternary_profile (g + 1) (n' + 1) (k + 1) : ℕ) :=
  Arrangement.kappa_ternary_range_closed hk hglo hghi hslack

/-- **Second plateau at the top of the ternary band.** -/
theorem kappa_ternary_plateau {n' k : ℕ} (hk : 2 ≤ k)
    (hslack : (3 * 2 ^ k * (k + 1)) ^ 4 ≤ n' - k) :
    ExtraConnectivity.kappa (3 * 2 ^ k - 2) (n' + 1) (k + 1) =
        (ternary_profile (3 * 2 ^ k) (n' + 1) (k + 1) : ℕ∞) ∧
      ExtraConnectivity.kappa (3 * 2 ^ k - 1) (n' + 1) (k + 1) =
        (ternary_profile (3 * 2 ^ k) (n' + 1) (k + 1) : ℕ∞) :=
  Arrangement.kappa_ternary_plateau hk hslack

/-- **Zero-deficit slice decomposition.** -/
theorem zero_deficit_slice_decomposition {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1)))
    (hzero : E_seq S.card = PaperLevel.defect S) :
    (projectionPool S).card = maxSliceSize S ∧
    (S.card - maxSliceSize S) +
        (∑ s : Fin n, E_seq (sliceAt S s).card) = E_seq S.card ∧
    (∀ s : Fin n,
      E_seq (sliceAt S s).card = PaperLevel.defect (sliceAt S s)) :=
  Arrangement.zero_deficit_slice_decomposition S hzero

/-- **Three-slice equality shape.** -/
theorem three_slice_equality_shape {x y z : ℕ}
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (heq : E_seq (x + y + z) + z =
      E_seq x + E_seq y + E_seq z + (x + y + z)) :
    ∃ j : ℕ, 0 < j ∧ y = 2 ^ (j - 1) ∧ z = 2 ^ (j - 1) :=
  Arrangement.three_slice_equality_shape hx hxy hyz heq

/-! ## Open problems and conjectures

These are stated as `Prop`s, **not** axioms or hypotheses of anything above.
Their comments distinguish open statements from conjectures already refuted
at a parameter instance.
-/

/-- **The general `(n,k)` conjecture for `k = 2`.** -/
theorem general_kappa_two {n g : ℕ} (hn : 2 < n) :
    Arrangement.GeneralKappaConjectureAt n 2 g :=
  Arrangement.generalKappaConjecture_two hn

/-- **Upper half of the general conjecture**, every `3 ≤ k < n`. -/
theorem general_kappa_upper {n k g : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n) :
    kappa g n k ≤
      ⨅ r ∈ Finset.Icc (g + 1) (2 ^ min k (n - k)), (hamming_profile r n k : ℕ∞) :=
  Arrangement.GeneralUpper.kappa_le_general_min hk hn

/-- **Unconditional cascade remainder bound for `A(10,5)`.** -/
theorem a105_cascade_remainder_cap :
    ∀ F : Finset (ArrVertex 10 5), F.card ≤ 297 →
      ∃ z ∈ Finset.univ \ F,
        (Arrangement.Cascade.remSet F z).card ≤ 60 :=
  Arrangement.Cascade.a105_cascade_remainder_cap

/-- The cascade reduces the `A(10,5)` lower bound to the certified profile
window `[26,60]`. -/
theorem kappa25_A105_ge_298_of_profile_window
    (hprof : ∀ r : ℕ, 26 ≤ r → r ≤ 60 → 298 ≤ boundary_profile r 10 5) :
    (298 : ℕ∞) ≤ ExtraConnectivity.kappa 25 10 5 :=
  Arrangement.Cascade.kappa25_A105_ge_298_of_profile_window hprof

/-- Exact algebraic reduction of the `A(10,5)` plain slice recursion to two
branches, exposing its piecewise-linear dependence on the projection pool. -/
theorem a105_plain_bound_two_branch {R P : ℕ} {l : List ℕ} (φ : ℕ → ℕ)
    (hlen : l.length = 10) (hsum : l.sum = R)
    (hpool : ∀ a ∈ l, a ≤ P) (hRP : R ≤ 6 * P) :
    plainBoundListFull 9 4 R P l φ =
      max (6 * P - R +
        (l.map (fun a => max 0 ((if a = 0 then 0 else φ a) + a - P))).sum)
        ((l.map fun a => if a = 0 then 0 else φ a).sum) :=
  Arrangement.plainBoundListFull_eq_two_branch φ hlen hsum hpool hRP

/-- **The `A(10,5)` profile is at least `298` on `[33,60]`**, by three rungs of
plain slice recursion. -/
theorem a105_profile_ge_298_of_33_le {r : ℕ} (h1 : 33 ≤ r) (h2 : r ≤ 60) :
    298 ≤ boundary_profile r 10 5 :=
  Arrangement.Bootstrap.profile_105_window h1 h2

/-- **`κ₂₅(A(10,5)) ≥ 298` is reduced to the profile window `[26,32]`.** -/
theorem kappa25_A105_ge_298_of_window_26_32
    (h : ∀ r : ℕ, 26 ≤ r → r ≤ 32 → 298 ≤ boundary_profile r 10 5) :
    (298 : ℕ∞) ≤ Arrangement.ExtraConnectivity.kappa 25 10 5 :=
  Arrangement.Bootstrap.kappa25_A105_ge_298_of_window_26_32 h

/-- **`κ₂₅(A(10,5)) ≥ 298` is reduced to the profile window `[26,29]`**
(symbol-exclusion bound for `r = 30, 31, 32`). -/
theorem kappa25_A105_ge_298_of_window_26_29
    (h : ∀ r : ℕ, 26 ≤ r → r ≤ 29 → 298 ≤ boundary_profile r 10 5) :
    (298 : ℕ∞) ≤ ExtraConnectivity.kappa 25 10 5 :=
  Arrangement.Bootstrap.kappa25_A105_ge_298_of_window_26_29 h

/-- **Certified `A(9,4)` profile lower bound** on volumes 22 through 1512. -/
theorem boundary_profile_A94_ge_107_of_range {r : ℕ}
    (hrlo : 22 ≤ r) (hrhi : r ≤ 1512) :
    107 ≤ boundary_profile r 9 4 :=
  Arrangement.Cascade.boundary_profile_A94_ge_107_of_range hrlo hrhi

/-- Generic PMC diagnosability theorem with the residual condition required
only for the particular attaining witness. -/
theorem exact_gExtraDiagnosability_bridge
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : ℕ}
    (hV : 2 * (Arrangement.Diagnosability.kappaG G g + g) < Fintype.card V)
    (hW : ∃ S : Finset V,
      Arrangement.Diagnosability.IsConnectedSet G S ∧ S.card = g + 1 ∧
        (Arrangement.Diagnosability.openNbr G S).card =
          Arrangement.Diagnosability.kappaG G g ∧
        Arrangement.Diagnosability.IsConnectedSet G
          (Finset.univ \ Arrangement.Diagnosability.closedNbr G S) ∧
        g < (Finset.univ \ Arrangement.Diagnosability.closedNbr G S).card) :
    Arrangement.Diagnosability.IsExactGExtraDiagnosability G g
      (Arrangement.Diagnosability.kappaG G g + g) :=
  Arrangement.Diagnosability.exact_diagnosability_eq_kappa_add_g hV hW

/-- The generic minimum `kappaG` agrees with the arrangement-graph `kappa`
at any finite attained value. -/
theorem kappaG_Ank_eq_of_eq_kappa {n k g : ℕ} {F : Finset (ArrVertex n k)}
    (hF : ExtraConnectivity.IsGExtraCut F g)
    (hk : ExtraConnectivity.kappa g n k = (F.card : ℕ∞)) :
    Arrangement.Diagnosability.kappaG (Ank n k) g = F.card :=
  Arrangement.Diagnosability.kappaG_Ank_eq_of_eq_kappa hF hk

/-- The complement of the closed neighborhood of the Hamming ball
`hamming_ball_subset r n k d` is connected and has more than `r - 1` vertices
when `k ≥ 3` and `n ≥ k + 2`. -/
theorem hamming_ball_closedNbr_condition {n k d r : ℕ}
    (hk : 3 ≤ k) (hn : k + 2 ≤ n) (hdk : d ≤ k) (hnk : k + d ≤ n)
    (hr : 1 ≤ r) (hrd : r ≤ 2 ^ d)
    (hcard : (hamming_ball_subset r n k d hdk hnk).card = r) :
    Arrangement.Diagnosability.IsConnectedSet (Ank n k)
        (Finset.univ \ Arrangement.Diagnosability.closedNbr (Ank n k)
          (hamming_ball_subset r n k d hdk hnk)) ∧
      r - 1 < (Finset.univ \ Arrangement.Diagnosability.closedNbr (Ank n k)
        (hamming_ball_subset r n k d hdk hnk)).card :=
  Arrangement.Diagnosability.hamming_ball_closedNbr_condition hk hn hdk hnk hr hrd hcard

/-- **HAMMING-BALL PMC DIAGNOSABILITY.** If the Hamming-ball boundary at
`r = g + 1` realizes `κ_g(A(n,k))` for `k ≥ 3`, `n ≥ k + 2`, then the exact
PMC `g`-extra conditional diagnosability is `κ_g(A(n,k)) + g`. -/
theorem exact_diagnosability_hamming_ball {n k g : ℕ}
    (hk : 3 ≤ k) (hn : k + 2 ≤ n)
    (hcond : can_embed_hypercube (g + 1) n k)
    (hmin : ExtraConnectivity.kappa g n k =
      (hamming_profile (g + 1) n k : ℕ∞))
    (hV : 2 * (hamming_profile (g + 1) n k + g) < Fintype.card (ArrVertex n k)) :
    Arrangement.Diagnosability.IsExactGExtraDiagnosability (Ank n k) g
      (Arrangement.Diagnosability.kappaG (Ank n k) g + g) :=
  Arrangement.Diagnosability.exact_diagnosability_hamming_ball hk hn hcond hmin hV

/-- **UNCONDITIONAL BINARY-BAND PMC DIAGNOSABILITY.** For every non-plateau
volume `g + 1 ≤ 2^k` (`g + 1 ≠ 2^k - 1`) and large slack, the exact
`g`-extra conditional diagnosability of `A(n,k)` is `κ_g(A(n,k)) + g`,
including arbitrarily large `g` and the cube volume `g = 2^k - 1`. -/
theorem exact_diagnosability_binary_nonplateau {n k g : ℕ}
    (hk : 3 ≤ k) (hn : k + 2 ≤ n) (hn2 : 2 * k ≤ n)
    (hg : g + 1 ≤ 2 ^ k) (hne : g + 1 ≠ 2 ^ k - 1)
    (hslack : (2 ^ k * k) ^ 4 ≤ n - k)
    (hV : 2 * (hamming_profile (g + 1) n k + g) < Fintype.card (ArrVertex n k)) :
    Arrangement.Diagnosability.IsExactGExtraDiagnosability (Ank n k) g
      (Arrangement.Diagnosability.kappaG (Ank n k) g + g) :=
  Arrangement.DiagnosabilityInstances.exact_diagnosability_binary_nonplateau
    hk hn hn2 hg hne hslack hV

/-- **Plateau diagnosability jump.** At `g = 2^k - 2` the exact PMC `g`-extra
conditional diagnosability of `A(n,k)` is `κ_g + g + 1`. -/
theorem exact_diagnosability_binary_plateau_jump {n k : ℕ}
    (hk : 3 ≤ k) (hslack : (2 ^ k * k) ^ 4 ≤ n - k)
    (hV : 2 * (hamming_profile (2 ^ k) n k + 2 ^ k - 1) <
      Fintype.card (ArrVertex n k)) :
    Arrangement.Diagnosability.IsExactGExtraDiagnosability (Ank n k) (2 ^ k - 2)
      (Arrangement.Diagnosability.kappaG (Ank n k) (2 ^ k - 2) + (2 ^ k - 2) + 1) :=
  Arrangement.DiagnosabilityInstances.exact_diagnosability_binary_plateau_jump hk hslack hV

/-- **PARTIAL-STAR PMC DIAGNOSABILITY.** A partial star of size `g + 1`
attaining `κ_g(A(n,k))` through its open neighborhood gives exact
`g`-extra conditional diagnosability `κ_g(A(n,k)) + g`. -/
theorem exact_diagnosability_partialStar {n k g : ℕ}
    (hk : 3 ≤ k) (hkn : k < n) {v : ArrVertex n k}
    {S : Finset (ArrVertex n k)} (hS : StarCut.PartialStar v S)
    (hScard : S.card = g + 1)
    (hopen : (Arrangement.Diagnosability.openNbr (Ank n k) S).card =
      Arrangement.Diagnosability.kappaG (Ank n k) g)
    (hV : 2 * (Arrangement.Diagnosability.kappaG (Ank n k) g + g) <
      Fintype.card (ArrVertex n k)) :
    Arrangement.Diagnosability.IsExactGExtraDiagnosability (Ank n k) g
      (Arrangement.Diagnosability.kappaG (Ank n k) g + g) :=
  Arrangement.Diagnosability.exact_diagnosability_partialStar hk hkn hS hScard hopen hV

/-- **Instantiated exact PMC diagnosability at `A(4,3)`:** the zero-extra
conditional diagnosability is `3`, matching `κ₀(A(4,3)) = 3`. -/
theorem exact_gExtraDiagnosability_A_4_3 :
    Arrangement.Diagnosability.IsExactGExtraDiagnosability (Ank 4 3) 0 3 := by
  let v : ArrVertex 4 3 := Arrangement.A43.v43 0
  have hPS : StarCut.PartialStar v ({v} : Finset (ArrVertex 4 3)) := by
    constructor
    · simp [v]
    · intro u hu
      rw [Finset.mem_singleton] at hu
      exact Or.inl hu
  have hFcard : (StarCut.boundary ({v} : Finset (ArrVertex 4 3))).card = 3 := by
    simpa [v] using Arrangement.A43.card_boundary_singleton_v43_zero
  have hF : ExtraConnectivity.IsGExtraCut
      (StarCut.boundary ({v} : Finset (ArrVertex 4 3))) 0 :=
    ExtraConnectivity.star_boundary_isGExtraCut (by decide) (by decide) hPS 0 (by simp)
  have hk : ExtraConnectivity.kappa 0 4 3 =
      ((StarCut.boundary ({v} : Finset (ArrVertex 4 3))).card : ℕ∞) := by
    rw [Arrangement.A43.kappa_zero_A43, hFcard]
    norm_num
  have hKG : Arrangement.Diagnosability.kappaG (Ank 4 3) 0 =
      (StarCut.boundary ({v} : Finset (ArrVertex 4 3))).card :=
    Arrangement.Diagnosability.kappaG_Ank_eq_of_eq_kappa hF hk
  have hopen : (Arrangement.Diagnosability.openNbr (Ank 4 3) {v}).card =
      Arrangement.Diagnosability.kappaG (Ank 4 3) 0 := by
    rw [Arrangement.Diagnosability.openNbr_Ank_eq_boundary, hKG]
  have hcardV : Fintype.card (ArrVertex 4 3) = 24 := by
    rw [card_arrVertex_eq]
    norm_num [Nat.descFactorial]
  have hV : 2 * (Arrangement.Diagnosability.kappaG (Ank 4 3) 0 + 0) <
      Fintype.card (ArrVertex 4 3) := by
    rw [hKG, hFcard, hcardV]
    norm_num
  have hExact := Arrangement.Diagnosability.exact_diagnosability_partialStar
    (by decide) (by decide) hPS (by simp) hopen hV
  simpa [hKG, hFcard] using hExact

/-- **General full-star upper bound.** For `3 ≤ k < n` and `g ≤ k(n-k)`,
`κ_g(A(n,k)) ≤ binom(k,2)(n-k)(n-k+1)`. -/
theorem general_kappa_star_upper {n k g : ℕ} (hk : 3 ≤ k) (hkn : k < n)
    (hg : g ≤ k * (n - k)) :
    kappa g n k ≤
      ((Nat.choose k 2 * (n - k) * (n - k + 1) : ℕ) : ℕ∞) :=
  Arrangement.GeneralPhase.kappa_le_star_bound hk hkn g hg

/-- **The literal general Hamming-ball conjecture is false**: at
`(11,6,30)`, the full star gives a cut of size `450 < 476`, the Hamming floor. -/
theorem general_kappa_conjecture_false :
    ¬ Arrangement.GeneralKappaConjecture :=
  Arrangement.GeneralPhase.not_generalKappaConjecture

/-- **Dimension-uniform refutation.** For every `k ≥ 6`, the Hamming lower
envelope fails at `A(2k,k)` for `g = k²`; the radius-one star is smaller. -/
theorem general_kappa_conjecture_fails_for_each_k {k : ℕ} (hk : 6 ≤ k) :
    ¬ Arrangement.GeneralKappaConjectureAt (2 * k) k (k * k) :=
  Arrangement.GeneralPhase.not_generalKappaConjectureAt_two_mul hk

namespace OpenProblems

/-- **Exactness at `A(10,5)`.** The target is `κ₂₅ = 298`, matching the
Hamming-ball cut upper bound `kappa_A_10_5_le_298`. The missing lower bound is
`298 ≤ Φ_{10,5}(r)` for every component size `26 ≤ r ≤ |A(10,5)|/2`.
The `R = 26` case is reduced to a finite residual in `ClaimsResearch.lean`.
This does not assert the same value for smaller `g` (in particular, `κ₀ ≠ 298`). -/
def kappa_A_10_5_eq_298 : Prop :=
  kappa 25 10 5 = (298 : ℕ∞)

/-- **Open small-dimension Hamming-dominance problem.** For `3 ≤ k ≤ 5`, with
`d = min k (n-k)` and `g + 1 ≤ 2^d`, `κ_g(A(n,k))` is conjectured to be the
least `hamming_profile r n k` over `g+1 ≤ r ≤ 2^d`. The case `k = 2` is proved
(`general_kappa_two`), the upper bound `≤` is proved for all `k ≥ 3`
(`general_kappa_upper`), and the literal conjecture for `k ≥ 6` is refuted
(`general_kappa_conjecture_false`, at `(11,6,30)`). `kappa_A_10_5_eq_298` is
the critical benchmark instance `(10, 5, 25)`. -/
def hamming_capstone_small_k : Prop :=
  ∀ n k g : ℕ, 3 ≤ k → k ≤ 5 → k < n → Arrangement.GeneralKappaConjectureAt n k g

end OpenProblems

end Arrangement.Claims
