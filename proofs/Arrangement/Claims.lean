import Arrangement.EventualProfile
import Arrangement.FullLineBoundary
import Arrangement.ZeroSlackKappaThree
import Arrangement.ZeroSlackSmall
import Arrangement.EdgeSecondWindowCuts
import Arrangement.EdgeThirdWindow
import Arrangement.EdgeFourthWindow
import Arrangement.ThirdRowFinalExt
import Arrangement.EdgeParamWindow
import Arrangement.StarNoFourCycle
import Arrangement.SquareCollisions
import Arrangement.RootedLayerGraph
import Arrangement.RootedLayerShadow3
import Arrangement.RootedLayerO3
import Arrangement.SliceBasic
import Arrangement.FractureDefs
import Arrangement.FractureArith
import Arrangement.HullSliceRecurrence
import Arrangement.FractureGap
import Arrangement.SecondaryFracture
import Arrangement.FractureLadder
import Arrangement.EseqAttainmentResearch
import Arrangement.MaxDefectCollisions
import Arrangement.CollisionVolume
import Arrangement.IncidenceFactorization
import Arrangement.EdgeVertexBridge
import Arrangement.EdgeFiberMoments
import Arrangement.EdgeVertexStability
import Arrangement.RestrictedSharpGap
import Arrangement.RestrictedKappa
import Arrangement.RestrictedRootGap
import Arrangement.SliceProjectionThree
import Arrangement.LinearSlackArith
import Arrangement.LinearSlackBase
import Arrangement.LinearSlackCap
import Arrangement.ShiftCompression
import Arrangement.SliceBoxFiber
import Arrangement.Fiber2D
import Arrangement.K2TelescopeBase
import Arrangement.K2TelescopeGlue
import Arrangement.K3TheoremH
import Arrangement.AllKRigidBound
import Arrangement.KUniformDeficit
import Arrangement.KUniformSlope
import Arrangement.KUniformTheorem6
import Arrangement.KUniformTree
import Arrangement.KUniformSection4
import Arrangement.KUniformSection4Gain
import Arrangement.KUniformSection4Merge
import Arrangement.KUniformSection4Cut
import Arrangement.KUniformSection4Long
import Arrangement.KUniformSection4Large
import Arrangement.KUniformSection4Assembly
import Arrangement.KUniformSection4LogFreeAll
import Arrangement.RigidCollisionTight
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
import Arrangement.HullThreshold
import Arrangement.EdgeZeroSlackCuts
import Arrangement.ExtraThreshold
import Arrangement.ExtraThresholdLinear
import Arrangement.A2ExtraCuts
import Arrangement.A2Equality
import Arrangement.SquareDeficit
import Arrangement.EdgeNextWindowCuts
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Claims: the statements this project proves

A reader-facing digest of the default `Proofs` library. Every theorem here
restates a result *by its full type* and discharges it with an existing
declaration, so the compiler checks that each statement matches the Lean
definitions it mentions. That does not certify that the definitions themselves
formalize the intended combinatorics (for example `ArrVertex`,
`cross_collisions`, and `E_seq` are definitions, not theorems).

The `PaperLevel` propositions below are not added as axioms; where one is used
as a hypothesis, it appears explicitly in the theorem type.
Several imported modules (`EseqAttainmentResearch`, `HullK2*`, ...) are
research-origin files that have been promoted into the default `Proofs`
library; their public results are restated in the "Promoted Research spine"
below. Companion file `ClaimsResearch.lean` covers the remaining `Research`
library (exact slice/profile arithmetic behind `A(10,5)` and shellability
inputs) and the `Refuted` library (statements shown false).

Last reviewed: 2026-12-17.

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
| `DefectVal R V` | defect `D(V) = R·k − Σ_p |π_p(V)|` of an `R`-set; `PaperLevel.defect` is the same expression |
| `cross_collisions V` | `X(V)`: coordinate-boundary incidences minus distinct external neighbors (multiplicity excess) |
| `collisionMax k R d` | max `X(W)` over `R`-sets in `A(k·R,k)` with defect `d` |
| `maxRealizedDefect k R` | max defect realized by an `R`-set in `A(k·R,k)` |
| `slopeThreshold k R` | `μ*(k,R)`: least integer slope dominating `X` at every feasible defect below `maxRealizedDefect` |
| `C_constant R` | internal collision constant of the Hamming ball |
| `sigma K R` | `σ_K(R)`: Lev–Rudnev minimal coordinate-projection sum |
| `cube K R` | `K·R − σ_K(R)`, the cube-order defect |
| `tau K R` | `τ_K(R)`: `0` at closed boxes, else (next face) `− x + τ_{K−1}(x)` with `x` the excess over the largest closed box `≤ R` |
| `fsz K (chainIdx K R)` | `(s+1)^i·s^(K−1−i)`: face of the largest closed box `(s+1)^i·s^(K−i) ≤ R` |
| `G t` | `⌊t²/4⌋`, the largest product `a·b` with `a+b=t` |
| `sStar R` | least `s` with `4R ≤ s²` |
| `boxSigma n s i` | projection sum of the closed box `(s+1)^i·s^(n-i)` |
| `Xi k R` | `Ξ(k,R)`: predicted top collision count across the two-band range |
| `ternary_profile R n k` | ternary-band boundary value `R·k·(n−k) − ((n−k+1)·E(R) + Ξ(k,R))` |
| `T24 N` | Lev–Rudnev Theorem 2.4 in list form |
| `can_embed_hypercube R n k` | embedding gate `k + ⌈log₂ R⌉ ≤ n ∧ ⌈log₂ R⌉ ≤ k` |
| `hamming_profile R n k` | `(R·k − E(R))(n−k) − C(R)`: boundary of the embedded Hamming ball |
| `sandwich_error R` | `E(R) + R² − R`, volume-only additive error |
| `ExtraConnectivity.IsGExtraCut F g` | `F` disconnects the graph and every surviving component has `≥ g+1` vertices |
| `ExtraConnectivity.kappa g n k` | `κ_g(A(n,k))`: least size of a `g`-extra cut (`ℕ∞`) |

## Headline findings (read this as the abstract)

Part I (§§1–6) is general theory, Part II (§§7–10) collects finite instances,
and Part III states the conditional interface. The promoted research spine
then restates the research-origin results now compiled in the default library.

1. **Defect framework (§1).** `R` vertices lose at most `E(R)` roots, and `E` is
   superadditive. The exact score identity expresses the profile as a baseline
   minus the best defect–collision score; specializations to `k = 2` give the
   exact profile and `κ_g` formulas there.
2. **Boundary sandwich (§2).** On the embedding range, `Φ` lies within the
   explicit volume-only error `E(R) + R² − R` of the Hamming-ball value, which
   is attained.
3. **Eventual regime (§3).** When `R² − R < n − k + 1` and the embedding gate
   holds, minimizers have maximum defect, the profile is an exact formula in
   their collision count, and `boundary_profile = hamming_profile` outright
   (`eventual_hamming_exact`). The universal Hamming equality is false in
   general: at `A(11,6)` with `R = 31`, the full star has boundary `450 < 476`
   (`ClaimsResearch.lean`, §R4), outside this eventual threshold.
4. **Star upper bounds (§4) and reductions (§5).** Partial stars give a
   linear-in-`g` bound and the full star has the exact closed form
   `C(k,2)(n−k)(n−k+1)`. Profile lower bounds and fault-resilience statements
   transfer to lower bounds on `κ_g`.
5. **Penalty and phase comparison (§6).** An exact identity prices a defect
   deficit at `ΔD·(n−k+1)` of boundary, yielding the asymptotic penalty theorem
   and a large-alphabet dominance result.
6. **Finite instances (Part II).** `κ₀(A(4,3)) = 3` (§7);
   `κ_g(A(10,5)) ≤ 298` for `g ≤ 25`, beating the full-star value `300`
   (§§8–9); geometric compression can increase boundary in `A(4,2)` (§10).
   Exactness at `A(10,5)` is not claimed here; it remains
   `OpenProblems.kappa_A_10_5_eq_298`.
7. **Promoted research spine.** Lev–Rudnev Theorem 2.4 and all-volume
   cube-order defect/attainment; the exact `k = 2` profile; semicube plateaus;
   and exact `κ_g` closed forms on the binary and ternary bands, including
   `kappa_exact_closed`, `kappa_range_closed`, and
   `kappa_ternary_range_closed`.
8. **Part III.** `d`-boxes have zero cross-collisions, and the power-of-two
   ladder gives the exact profile at `R = 2^d` once alphabet slack exceeds
   `R² − R`. The fracture-gap hypothesis is proved, so
   `power_of_two_ladder_unconditional` is the hypothesis-free form and the
   `Conditional` version is kept only for reference.
9. **Paper-level status table (`PaperLevel`).** Cited results and open
   statements are recorded as unassumed `Prop`s with a status table.
   `PowerOfTwoFractureGap` and `PartitionGapArithmetic` are proved in Lean and
   re-exported. `StarVsHammingClassification` is scan-supported only: it is
   not a Lean theorem and is not an assumption of any result above.

Notation: `D(V)` is `DefectVal` (or `PaperLevel.defect`), `X(V)` is
`cross_collisions V`, and all natural-number subtraction is truncated. In
particular, a lower-bound inequality whose subtracted expression goes negative
collapses to the vacuous bound `0 ≤ ...` rather than a statement about signed
numbers.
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

/-- **Squared fiber-moment identity.** Summing the fiber size through each
member of `V` counts each occupied coordinate fiber of size `f` exactly `f`
times, hence the left side is the sum of the squared fiber sizes. -/
theorem fiber_square_moment {n k : ℕ} (V : Finset (ArrVertex n k)) :
    (∑ u ∈ V, ∑ p : Fin k, (Arrangement.Incidence.fiber V p u).card) =
      (∑ u ∈ V, (V.filter (fun v => arr_adjacent u v)).card) + k * V.card :=
  Arrangement.Incidence.sum_sum_card_fiber V

/-- **Collision charging.** Cross-collisions never exceed `R² − R`. -/
theorem collision_charging {n k : ℕ} (V : Finset (ArrVertex n k)) :
    cross_collisions V ≤ V.card * V.card - V.card :=
  cross_collision_bound_factor_one V

/-- **Collision volume bound.** The excess multiplicity is at most the
dimension fraction `(k-1)/k` of the shared-line incidence budget. -/
theorem collision_volume {n k : ℕ} (V : Finset (ArrVertex n k))
    (hne : V.Nonempty) :
    k * cross_collisions V ≤
      (k - 1) * V.card * (sum_unique_roots V - k) :=
  collision_volume_bound V hne

/-- **Edge--vertex fiber bridge.** Counting crossing edges from exterior
vertices splits them into distinct exterior vertices, collision excess, and
the surplus from partially occupied coordinate fibers. -/
theorem edge_vertex_fiber_bridge {n k : ℕ} (V : Finset (ArrVertex n k)) :
    (Arrangement.Incidence.edgeBoundary V).card =
      external_neighbors V + cross_collisions V + Arrangement.Incidence.psi V :=
  Arrangement.Incidence.card_edgeBoundary_eq V

/-- **Edge-boundary consequence of collision volume.** -/
theorem edge_boundary_collision_bound {n k : ℕ}
    (V : Finset (ArrVertex n k)) (hne : V.Nonempty) :
    k * (Arrangement.Incidence.edgeBoundary V).card ≤
      k * (external_neighbors V + Arrangement.Incidence.psi V) +
        (k - 1) * V.card * (sum_unique_roots V - k) :=
  Arrangement.Incidence.mul_card_edgeBoundary_le V hne

/-- **Zero-slack edge connectivity.** For `k ≥ 2` and `h ≤ n - k`, the least
`h`-extra and `h`-restricted edge cuts both have `(h + 1) * (k * (n - k) - h)`
edges. -/
theorem zero_slack_edge_connectivity (n k h : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ n - k)
    (hh : h ≤ n - k) :
    IsLeast {c | ∃ F : Finset (Sym2 (ArrVertex n k)),
          Arrangement.EdgeConnectivity.IsExtraEdgeCut h F ∧ F.card = c}
        ((h + 1) * (k * (n - k) - h)) ∧
    IsLeast {c | ∃ F : Finset (Sym2 (ArrVertex n k)),
          Arrangement.EdgeConnectivity.IsRestrictedEdgeCut h F ∧ F.card = c}
        ((h + 1) * (k * (n - k) - h)) :=
  Arrangement.EdgeConnectivity.zero_slack_edge_connectivity n k h hk hm hh

/-- **Large-slack sandwich for `g`-extra vertex connectivity.** -/
theorem extra_connectivity_sandwich {m : ℕ} (j g Q : ℕ)
    (hm : 10 * sigma (j + 2) (g + 1) ≤ m)
    (hQ : ∀ q : ℕ, 3 * q ^ (j + 1) ≤ 2 ^ j * sigma (j + 2) (g + 1) ^ (j + 2) → q ≤ Q)
    (hQm : Q ≤ m)
    (hupper : (g + 1) * (j + 3) ≤ m) :
    (((m + 1) * sigma (j + 2) (g + 1) - Q * sigma (j + 2) (g + 1) : ℕ) : ℕ∞) ≤
        Arrangement.ExtraConnectivity.kappa g (m + j + 2) (j + 2) ∧
      Arrangement.ExtraConnectivity.kappa g (m + j + 2) (j + 2) ≤
        (((m + 1) * sigma (j + 2) (g + 1) - (g + 1) * (j + 2) : ℕ) : ℕ∞) :=
  Arrangement.LinearSlack.kappa_sigma_sandwich j g Q hm hQ hQm hupper

/-- **One-spare-symbol edge identity.** When `n-k=1`, each occupied
coordinate fiber has exactly one exterior point per internal point, and the
edge boundary is `2U-kR`. -/
theorem edge_boundary_one_spare {n k : ℕ} (V : Finset (ArrVertex n k))
    (hn : n = k + 1) :
    (Arrangement.Incidence.edgeBoundary V).card + V.card * k =
      2 * sum_unique_roots V :=
  Arrangement.Incidence.card_edgeBoundary_add_of_one_spare V hn

/-- **Per-coordinate fiber Cauchy bound.** The square sum of line occupancies
in coordinate `p` is at least `|V|²` divided by the number of roots, stated
without division over `ℕ`. -/
theorem fiber_cauchy_by_coordinate {n k : ℕ} (V : Finset (ArrVertex n k))
    (p : Fin k) :
    V.card ^ 2 ≤ unique_roots p V * Arrangement.Incidence.fiberSquareSum V p :=
  Arrangement.Incidence.card_sq_le_roots_mul_fiberSquareSum V p

/-- **Third fiber moment.** The squared induced degree splits into ordered
cross-coordinate wedges plus the linewise third moment. -/
theorem fiber_third_moment {n k : ℕ} (V : Finset (ArrVertex n k)) :
    Arrangement.Incidence.orderedWedgeSum V +
        Arrangement.Incidence.lineThirdMoment V =
      Arrangement.Incidence.inducedDegreeSquareSum V :=
  Arrangement.Incidence.fiber_third_moment_identity V

/-- **Fiber dispersion identity.** The fiber penalty is the line-capacity
times the repeated-root incidence count, minus the induced-degree sum. -/
theorem psi_degree_root_identity {n k : ℕ} (V : Finset (ArrVertex n k))
    (hnk : k ≤ n) :
    Arrangement.Incidence.psi V +
        (∑ z ∈ V, Arrangement.Incidence.inducedDegree V z) +
        (n - k + 1) * sum_unique_roots V =
      (n - k + 1) * (k * V.card) :=
  Arrangement.Incidence.psi_add_degree_sum V hnk

/-- **Quantitative edge--vertex stability.** The edge--vertex gap pays for
partial occupied lines and exterior vertices reached in multiple directions. -/
theorem edge_vertex_stability {n k : ℕ} (V : Finset (ArrVertex n k))
    (hnk : k ≤ n) :
    external_neighbors V + (n - k - 1) *
        (∑ p : Fin k, (Arrangement.Incidence.partialLines V p).card) +
        (Finset.univ.filter (fun w => 2 ≤ mult V w)).card ≤
      (Arrangement.Incidence.edgeBoundary V).card :=
  Arrangement.Incidence.stability V hnk

/-- Small edge--vertex gap rules out partial coordinate lines entirely. -/
theorem no_partial_lines_of_small_gap {n k : ℕ} (V : Finset (ArrVertex n k))
    (hnk : k ≤ n)
    (hgap : (Arrangement.Incidence.edgeBoundary V).card <
      external_neighbors V + (n - k - 1)) :
    ∀ p : Fin k, Arrangement.Incidence.partialLines V p = ∅ :=
  Arrangement.Incidence.no_partial_lines_of_small_gap V hnk hgap

/-- If partial lines are absent, each occupied line is a singleton or full. -/
theorem occupied_line_singleton_or_full {n k : ℕ}
    (V : Finset (ArrVertex n k)) (hnk : k ≤ n)
    (hno : ∀ p : Fin k, Arrangement.Incidence.partialLines V p = ∅)
    {p : Fin k} {r : {x : Fin k // x ≠ p} → Fin n}
    (hr : r ∈ Arrangement.rootsAt V p) :
    Arrangement.Incidence.lineSize V p r = 1 ∨
      Arrangement.Incidence.lineSize V p r = n - k + 1 :=
  Arrangement.Incidence.occupied_line_singleton_or_full V hnk
    hno hr

/-- **A full line forces the zero-slack boundary (`k = 3`).** A set of at most
half the vertices of `A(m+3,3)` that contains every word agreeing with `w` off
some coordinate `p` has at least `2m(m+1)` boundary vertices. -/
theorem full_line_boundary {m : ℕ} (S : Finset (ArrVertex (m + 3) 3))
    (hhalf : 2 * S.card ≤ Fintype.card (ArrVertex (m + 3) 3))
    (p : Fin 3) (w : ArrVertex (m + 3) 3)
    (hw : ∀ v : ArrVertex (m + 3) 3, (∀ r, r ≠ p → v.1 r = w.1 r) → v ∈ S) :
    2 * m * (m + 1) ≤ (Arrangement.StarCut.boundary S).card :=
  Arrangement.FullLine.full_line_boundary_coord S hhalf p w hw

/-- **Zero slack at `k = 3`, `h = m`, as a set bound (`m ≥ 10`).** -/
theorem zero_slack_boundary_three {m : ℕ} (hm : 10 ≤ m) (S : Finset (ArrVertex (m + 3) 3))
    (hne : S.Nonempty)
    (hsmall : 2 * S.card + (Arrangement.StarCut.boundary S).card ≤
      Fintype.card (ArrVertex (m + 3) 3))
    (hdeg : ∀ x ∈ S, m ≤ (S.filter (arr_adjacent x)).card) :
    2 * m * (m + 1) ≤ (Arrangement.StarCut.boundary S).card :=
  Arrangement.ZeroSlack.zero_slack_boundary hm S hne hsmall hdeg

/-- **`κ^(m)(A(m+3,3)) = 2m(m+1)` for `m ≥ 10`.** -/
theorem restricted_vertex_connectivity_three {m : ℕ} (hm : 10 ≤ m) :
    IsLeast {c | ∃ F : Finset (ArrVertex (m + 3) 3),
        Arrangement.LinearSlack.IsRestrictedVertexCut m F ∧ F.card = c}
      (2 * m * (m + 1)) :=
  Arrangement.ZeroSlack.restricted_vertex_connectivity_three hm

/-- **Zero slack at `k = 3`, `h = m`, as a set bound for every `m ≥ 2`.** -/
theorem zero_slack_boundary_three_all {m : ℕ} (hm : 2 ≤ m)
    (S : Finset (ArrVertex (m + 3) 3)) (hne : S.Nonempty)
    (hsmall : 2 * S.card + (Arrangement.StarCut.boundary S).card ≤
      Fintype.card (ArrVertex (m + 3) 3))
    (hdeg : ∀ x ∈ S, m ≤ (S.filter (arr_adjacent x)).card) :
    2 * m * (m + 1) ≤ (Arrangement.StarCut.boundary S).card :=
  Arrangement.ZeroSlack.zero_slack_boundary_all hm S hne hsmall hdeg

/-- **`κ^(m)(A(m+3,3)) = 2m(m+1)` for every `m ≥ 2`.** -/
theorem restricted_vertex_connectivity_three_all {m : ℕ} (hm : 2 ≤ m) :
    IsLeast {c | ∃ F : Finset (ArrVertex (m + 3) 3),
        Arrangement.LinearSlack.IsRestrictedVertexCut m F ∧ F.card = c}
      (2 * m * (m + 1)) :=
  Arrangement.ZeroSlack.restricted_vertex_connectivity_three_all hm

/-- Exact full-line plus independent-set decomposition when there are no
partial occupied lines. -/
theorem full_lines_independent_remainder {n k : ℕ}
    (V : Finset (ArrVertex n k)) (hnk : k ≤ n)
    (hno : ∀ p : Fin k, Arrangement.Incidence.partialLines V p = ∅) :
    Disjoint (Arrangement.Incidence.fullLineVertices V)
        (Arrangement.Incidence.lineRemainder V) ∧
      V = Arrangement.Incidence.fullLineVertices V ∪
        Arrangement.Incidence.lineRemainder V ∧
      ∀ x ∈ Arrangement.Incidence.lineRemainder V,
        ∀ y ∈ Arrangement.Incidence.lineRemainder V,
          x ≠ y → ¬ arr_adjacent x y :=
  Arrangement.Incidence.full_lines_independent_remainder V hnk hno

/-- **Sharp root gap for restricted connectivity.** A non-clique set of
minimum degree at least `h ≥ 2` has the stated projection excess. -/
theorem restricted_min_degree_sharp_root_gap {n k : ℕ}
    (S : Finset (ArrVertex n k)) (x y : ArrVertex n k) (h : ℕ)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hna : ¬ arr_adjacent x y)
    (hk : 3 ≤ k) (h2 : 2 ≤ h)
    (hdx : h ≤ (S.filter (fun z => arr_adjacent x z)).card)
    (hdy : h ≤ (S.filter (fun z => arr_adjacent y z)).card) :
    2 * (k + h * (k - 1)) ≤ sum_unique_roots S + (h + 2 * k - 2) :=
  Arrangement.LinearSlack.sharp_root_gap S x y h hx hy hxy hna hk h2 hdx hdy

/-- **Sharper restricted-boundary lower bound.** This is the non-clique branch
using the sharp root gap and the reduced size-cap slack condition. -/
theorem restricted_neighborhood_sharp_lower {m j h Q : ℕ} (h2 : 2 ≤ h)
    (hm : 10 * ((j + 3) + (j + 2) * h) ≤ m)
    (hQ : ∀ q : ℕ, 3 * q ^ (j + 2) ≤
      2 ^ (j + 1) * ((j + 3) + (j + 2) * h) ^ (j + 3) → q ≤ Q)
    (hQm : Q * (4 * j + 9) ≤ m * (j + 1))
    (A : Finset (ArrVertex (m + j + 3) (j + 3)))
    (hne : A.Nonempty)
    (hhalf : 2 * A.card ≤ Fintype.card (ArrVertex (m + j + 3) (j + 3)))
    (hdeg : ∀ x ∈ A, h ≤ (A.filter (fun z => arr_adjacent x z)).card)
    (hnc : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ arr_adjacent x y) :
    (m + 1) * ((j + 3) + (j + 2) * h) ≤
    (Arrangement.LinearSlack.nbr A).card :=
  Arrangement.LinearSlack.restricted_nbr_card_ge_sharp
    (j := j) (h := h) (Q := Q) h2 hm hQ hQm A hne hhalf hdeg hnc

/-- **Sharp-threshold restricted vertex connectivity.** The exact cut value
holds under the reduced size-cap slack from the non-clique root gap. -/
theorem restricted_vertex_connectivity_exact {m : ℕ} (j h Q : ℕ) (h2 : 2 ≤ h)
    (hm : 10 * ((j + 3) + (j + 2) * h) ≤ m)
    (hQ : ∀ q : ℕ, 3 * q ^ (j + 2) ≤
      2 ^ (j + 1) * ((j + 3) + (j + 2) * h) ^ (j + 3) → q ≤ Q)
    (hQm : Q * (4 * j + 9) ≤ m * (j + 1)) :
    IsLeast {c : ℕ | ∃ F : Finset (ArrVertex (m + j + 3) (j + 3)),
      Arrangement.LinearSlack.IsRestrictedVertexCut h F ∧ F.card = c}
      ((m + 1) * ((j + 3) + (j + 2) * h) - (j + 3) * (h + 1)) :=
  Arrangement.LinearSlack.restricted_vertex_connectivity
    (m := m) j h Q h2 hm hQ hQm

/-- **Linear-slack restricted vertex connectivity.** The exact cut value holds
once `m` is linear in `B`. -/
theorem restricted_vertex_connectivity_linear {m : ℕ} (j h : ℕ) (h2 : 2 ≤ h)
    (hm : (3 * (j + 3) - 2) * Arrangement.LinearSlack.Ak (j + 3) *
        ((j + 3) + (j + 2) * h) ≤ 2 * (j + 1) * m) :
    IsLeast {c : ℕ | ∃ F : Finset (ArrVertex (m + j + 3) (j + 3)),
      Arrangement.LinearSlack.IsRestrictedVertexCut h F ∧ F.card = c}
      ((m + 1) * ((j + 3) + (j + 2) * h) - (j + 3) * (h + 1)) :=
  Arrangement.LinearSlack.restricted_vertex_connectivity_linear
    (m := m) j h h2 hm

/-- **Restricted vertex connectivity at the smaller of the two thresholds.** -/
theorem restricted_vertex_connectivity_min {m : ℕ} (j h Q : ℕ) (h2 : 2 ≤ h)
    (hQ : ∀ q : ℕ, 3 * q ^ (j + 2) ≤
      2 ^ (j + 1) * ((j + 3) + (j + 2) * h) ^ (j + 3) → q ≤ Q)
    (hm : (10 * ((j + 3) + (j + 2) * h) ≤ m ∧
        Q * (4 * j + 9) ≤ m * (j + 1)) ∨
      ((3 * (j + 3) - 2) * ((j + 3) * (89 * j + 210)) *
          ((j + 3) + (j + 2) * h) ≤ 32 * (j + 1) * m ∧
        (j + 3) * (5 * j * j + 46 * j + 80) *
          ((j + 3) + (j + 2) * h) ≤ 2 * m)) :
    IsLeast {c : ℕ | ∃ F : Finset (ArrVertex (m + j + 3) (j + 3)),
      Arrangement.LinearSlack.IsRestrictedVertexCut h F ∧ F.card = c}
      ((m + 1) * ((j + 3) + (j + 2) * h) - (j + 3) * (h + 1)) :=
  Arrangement.LinearSlack.restricted_vertex_connectivity_min
    (m := m) j h Q h2 hQ hm

/-- **Sharp-constant edit bound.** `⌊(n-k+1)/2⌋` times the edit distance to
"full lines plus an independent set" is at most the edge--vertex gap. -/
theorem edge_vertex_edit_bound {n k : ℕ} (V : Finset (ArrVertex n k)) (hnk : k ≤ n) :
    ∃ T I : Finset (ArrVertex n k),
      (∀ x ∈ T, ∃ p : Fin k, root_fiber p (drop_pos x p) ⊆ T) ∧
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ arr_adjacent x y) ∧
      external_neighbors V + (n - k + 1) / 2 * (symmDiff V (T ∪ I)).card ≤
        (Arrangement.Incidence.edgeBoundary V).card :=
  Arrangement.Incidence.edit_bound V hnk

/-- The sharp edit bound with its additional non-midpoint line penalty. -/
theorem edge_vertex_edit_bound_midline {n k : ℕ} (V : Finset (ArrVertex n k))
    (hnk : k ≤ n) :
    ∃ T I : Finset (ArrVertex n k),
      (∀ x ∈ T, ∃ p : Fin k, root_fiber p (drop_pos x p) ⊆ T) ∧
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ arr_adjacent x y) ∧
      external_neighbors V + (n - k + 1) / 2 * (symmDiff V (T ∪ I)).card +
          Arrangement.Incidence.midlineDeficit V ≤
        (Arrangement.Incidence.edgeBoundary V).card :=
  Arrangement.Incidence.edit_bound_midline V hnk

/-- Near equality in the edit bound controls both the midpoint penalty and
the unused sum of linewise edit charges. -/
theorem edge_vertex_edit_bound_near_equality {n k : ℕ}
    (V : Finset (ArrVertex n k)) (hnk : k ≤ n) (d ε : ℕ)
    (hdL : d ≤ ∑ p : Fin k, ∑ r ∈ Arrangement.rootsAt V p,
      min (Arrangement.Incidence.lineSize V p r - 1)
        (n - k + 1 - Arrangement.Incidence.lineSize V p r))
    (hnear : (Arrangement.Incidence.edgeBoundary V).card ≤
      external_neighbors V + (n - k + 1) / 2 * d + ε) :
    cross_collisions V + Arrangement.Incidence.midlineDeficit V + (n - k + 1) / 2 *
        ((∑ p : Fin k, ∑ r ∈ Arrangement.rootsAt V p,
          min (Arrangement.Incidence.lineSize V p r - 1)
            (n - k + 1 - Arrangement.Incidence.lineSize V p r)) - d) ≤ ε :=
  Arrangement.Incidence.edit_bound_near_equality V hnk d ε hdL hnear

/-- **Linear-slack lower bound on `g`-extra connectivity.** -/
theorem extra_connectivity_linear_lower {m : ℕ} (j g : ℕ)
    (hm : 10 * sigma (j + 2) (g + 1) ≤ m)
    (hkm : (j + 2) * sigma (j + 2) (g + 1) ≤ m) :
    (((m + 1) * sigma (j + 2) (g + 1) -
        Arrangement.LinearSlack.Ak (j + 2) / 2 * sigma (j + 2) (g + 1) ^ 2 : ℕ) : ℕ∞) ≤
      Arrangement.ExtraConnectivity.kappa g (m + j + 2) (j + 2) :=
  Arrangement.LinearSlack.kappa_ge_sigma_linear j g hm hkm

/-- **The edit bound cannot be improved** for `n-k+1 ≥ 3`. -/
theorem edge_vertex_edit_bound_sharp {n k : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n)
    (hN : 3 ≤ n - k + 1) :
    ∃ V : Finset (ArrVertex n k),
      external_neighbors V < (Arrangement.Incidence.edgeBoundary V).card ∧
      ∀ T I : Finset (ArrVertex n k),
        (∀ x ∈ T, ∃ p : Fin k, root_fiber p (drop_pos x p) ⊆ T) →
        (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ arr_adjacent x y) →
        (Arrangement.Incidence.edgeBoundary V).card ≤
          external_neighbors V + (n - k + 1) / 2 * (symmDiff V (T ∪ I)).card :=
  Arrangement.Incidence.edit_bound_sharp hk hnk hN

/-- **Edge-isoperimetric profile of `A(n,2)`**: the least edge boundary of `R`
vertices is `2(n-1)R - g_n(R)`, with `g_n` the row-filling value `profile n R`. -/
theorem a2_edge_profile {n : ℕ} (hn : 3 ≤ n) (R : ℕ) (hR : R < n * (n - 1)) :
    IsLeast {c : ℤ | ∃ S : Finset (ArrVertex n 2),
        S.card = R ∧ ((Arrangement.EdgeConnectivity.edgeBdry S).card : ℤ) = c}
      (2 * ((n : ℤ) - 1) * R - Arrangement.A2Profile.profile n R) :=
  Arrangement.A2Profile.edge_profile hn R hR

/-- **`h`-extra edge connectivity of `A(n,2)`** for every admissible `h`. -/
theorem a2_extra_edge_connectivity {n : ℕ} (hn : 3 ≤ n) (h : ℕ)
    (hh : 2 * (h + 1) ≤ n * (n - 1)) :
    IsLeast {c : ℤ | ∃ F : Finset (Sym2 (ArrVertex n 2)),
        Arrangement.EdgeConnectivity.IsExtraEdgeCut h F ∧ (F.card : ℤ) = c}
      (((Finset.Icc (h + 1) (n * (n - 1) / 2)).image
        fun R : ℕ => 2 * ((n : ℤ) - 1) * R - Arrangement.A2Profile.profile n R).min'
          ((Finset.nonempty_Icc.mpr (by omega)).image _)) :=
  Arrangement.A2Profile.extra_edge_connectivity hn h hh

/-- **The next extra edge connectivity**:
`λ_(m+1)(A(k+m,k)) = (m+1)(k-1)m + km - 2` for all `k ≥ 2`, `m ≥ 1`. -/
theorem next_extra_edge_connectivity (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    IsLeast {c : ℕ | ∃ F : Finset (Sym2 (ArrVertex (k + m) k)),
        Arrangement.EdgeConnectivity.IsExtraEdgeCut (m + 1) F ∧ F.card = c}
      ((m + 1) * ((k - 1) * m) + k * m - 2) :=
  Arrangement.EdgeConnectivity.next_extra_edge_connectivity m k hm hk

/-- **Exact edge bound for small sets**: at most `2m+1` words of `A(m+k,k)` lose
no more edge boundary than a full line plus a second partial line. -/
theorem small_set_edge_bound {k m : ℕ} (S : Finset (ArrVertex (m + k) k))
    (hS : S.card ≤ 2 * m + 1) :
    S.card * (k * m) ≤
      (Arrangement.EdgeConnectivity.edgeBdry S).card +
        Arrangement.EdgeSmall.profile m S.card :=
  Arrangement.EdgeSmall.card_edgeBdry_add_profile S hS

/-- **Equality in the edit bound on `A(n,2)`**: for `n ≥ 4` the bound is
attained exactly by the sets in one line, opposite pairs, and the whole graph. -/
theorem a2_edit_bound_equality {n : ℕ} (hn : 4 ≤ n) (S : Finset (ArrVertex n 2)) :
    (∀ T I : Finset (ArrVertex n 2),
      (∀ x ∈ T, ∃ p : Fin 2, root_fiber p
        (drop_pos x p) ⊆ T) →
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ arr_adjacent x y) →
      (Arrangement.Incidence.edgeBoundary S).card ≤ external_neighbors S +
        (n - 2 + 1) / 2 * (symmDiff S (T ∪ I)).card +
          Arrangement.Incidence.midlineDeficit S) ↔
    (∃ p r, S ⊆ root_fiber p r) ∨
      (∃ x y : ArrVertex n 2, x.val 0 = y.val 1 ∧ x.val 1 = y.val 0 ∧ S = {x, y}) ∨
      S = Finset.univ :=
  Arrangement.Incidence.a2_edit_bound_equality hn S

/-- **The second extra edge connectivity beyond the line**:
`λ_(m+2)(A(k+m,k)) = (m+1)(k-1)m + 2km - 6` for all `k ≥ 2`, `m ≥ 2`. -/
theorem second_extra_edge_connectivity (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    IsLeast {c : ℕ | ∃ F : Finset (Sym2 (ArrVertex (k + m) k)),
        Arrangement.EdgeConnectivity.IsExtraEdgeCut (m + 2) F ∧ F.card = c}
      ((m + 1) * ((k - 1) * m) + 2 * (k * m) - 6) :=
  Arrangement.EdgeConnectivity.second_extra_edge_connectivity m k hm hk

/-- **The third extra edge connectivity beyond the line**:
`λ_(m+3)(A(k+m,k)) = (m+1)(k-1)m + 3km - 12` for all `k ≥ 2`, `m ≥ 3`. -/
theorem third_extra_edge_connectivity (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) :
    IsLeast {c : ℕ | ∃ F : Finset (Sym2 (ArrVertex (k + m) k)),
        Arrangement.EdgeConnectivity.IsExtraEdgeCut (m + 3) F ∧ F.card = c}
      ((m + 1) * ((k - 1) * m) + 3 * (k * m) - 12) :=
  Arrangement.EdgeConnectivity.third_extra_edge_connectivity m k hm hk

/-- **The fourth extra edge connectivity beyond the line**:
`λ_(m+4)(A(k+m,k)) = (m+1)(k-1)m + 4km - 20` for all `k ≥ 2`, `m ≥ 4`. -/
theorem fourth_extra_edge_connectivity (m k : ℕ) (hm : 4 ≤ m) (hk : 2 ≤ k) :
    IsLeast {c : ℕ | ∃ F : Finset (Sym2 (ArrVertex (k + m) k)),
        Arrangement.EdgeConnectivity.IsExtraEdgeCut (m + 4) F ∧ F.card = c}
      ((m + 1) * ((k - 1) * m) + 4 * (k * m) - 20) :=
  Arrangement.EdgeConnectivity.fourth_extra_edge_connectivity m k hm hk

/-- **The unified post-clique extra edge connectivity**:
`λ_(m+r)(A(k+m,k)) = (m+1)(k-1)m + rkm - r(r+1)` for all `k ≥ 2`, `m ≥ 4`, `1 ≤ r ≤ m`. -/
theorem param_extra_edge_connectivity (m r k : ℕ) (hm : 4 ≤ m) (hr1 : 1 ≤ r) (hr : r ≤ m)
    (hk : 2 ≤ k) :
    IsLeast {c : ℕ | ∃ F : Finset (Sym2 (ArrVertex (k + m) k)),
        Arrangement.EdgeConnectivity.IsExtraEdgeCut (m + r) F ∧ F.card = c}
      ((m + 1) * (k - 1) * m + r * k * m - r * (r + 1)) :=
  Arrangement.EdgeConnectivity.param_extra_edge_connectivity m r k hm hr1 hr hk

/-- **Third row, interior sizes**: `λ_(2m+1+s)(A(k+m,k)) = W_s(k)` for all
`m ≥ 4`, `0 ≤ s ≤ m - 3`, `k ≥ 2` (includes the `s = 0` case `λ_(2m+1)`). -/
theorem third_row_extra_edge_connectivity (m s k : ℕ) (hm : 4 ≤ m) (hs : 0 ≤ s)
    (hsm : s + 3 ≤ m) (hk : 2 ≤ k) :
    IsLeast {c : ℕ | ∃ F : Finset (Sym2 (ArrVertex (k + m) k)),
        Arrangement.EdgeConnectivity.IsExtraEdgeCut (2 * m + 1 + s) F ∧ F.card = c}
      (Arrangement.ThirdRowWindow.W m s k).toNat :=
  Arrangement.ThirdRowFinal.third_row_extra_edge_connectivity m s k hm hs hsm hk

/-- **Third row, endpoint sizes**: `λ_(2m+1+s)(A(k+m,k)) = W_s(k)` for
`s ∈ {m - 2, m - 1}`, `m ≥ 4`, `k ≥ 3`. -/
theorem third_row_extra_edge_connectivity_ext (m s k : ℕ) (hm : 4 ≤ m) (hs : m ≤ s + 2)
    (hsm : s + 1 ≤ m) (hk : 3 ≤ k) :
    IsLeast {c : ℕ | ∃ F : Finset (Sym2 (ArrVertex (k + m) k)),
        Arrangement.EdgeConnectivity.IsExtraEdgeCut (2 * m + 1 + s) F ∧ F.card = c}
      (Arrangement.ThirdRowWindow.W m s k).toNat :=
  Arrangement.ThirdRowFinalExt.third_row_extra_edge_connectivity_ext m s k hm hs hsm hk

/-- **The first two-parallel-lines value**: `λ_(2m+1)(A(k+m,k)) = twoLinesValue k m`
for all `m ≥ 4`, `k ≥ 2` (the `s = 0` instance of the third row). -/
theorem two_lines_value (m k : ℕ) (hm : 4 ≤ m) (hk : 2 ≤ k) :
    IsLeast {c : ℕ | ∃ F : Finset (Sym2 (ArrVertex (k + m) k)),
        Arrangement.EdgeConnectivity.IsExtraEdgeCut (2 * m + 1) F ∧ F.card = c}
      (Arrangement.EdgeConnectivity.twoLinesValue k m) :=
  Arrangement.ThirdRowFinal.two_lines_value_final m k hm hk

/-- **No open-square collisions at minimum root excess**: if `U(S) = σ_k(|S|)`,
then `c_S(w) ≤ 1` at every exterior word. -/
theorem open_square_eq_zero_of_deficit_zero {n k : ℕ} (S : Finset (ArrVertex n k))
    (hS : sum_unique_roots S = Arrangement.sigma k S.card) :
    (∑ w ∈ Finset.univ \ S, ((Arrangement.compMinima (Arrangement.lineDirs S w)
      (by classical exact
        Finset.univ.filter fun pq => Arrangement.IsSquarePair S (w, pq))).card - 1)) = 0 := by
  classical
  convert Arrangement.openSquare_eq_zero_of_deficit_zero S hS

/-- **Open-square deficit bound, squared form**: with `C = choose k 2` and
`Δ = U(S) - σ_k(|S|)`, `(4 X_open(S) - C(Δ²+2Δ))² ≤ 64 C² |S| Δ²`. -/
theorem open_square_deficit_sq {n k : ℕ} (S : Finset (ArrVertex n k)) :
    (4 * (∑ w ∈ Finset.univ \ S, ((Arrangement.compMinima (Arrangement.lineDirs S w)
      (by classical exact
        Finset.univ.filter fun pq => Arrangement.IsSquarePair S (w, pq))).card - 1)) -
      Nat.choose k 2 * ((sum_unique_roots S - Arrangement.sigma k S.card) ^ 2 +
        2 * (sum_unique_roots S - Arrangement.sigma k S.card))) ^ 2 ≤
      64 * (Nat.choose k 2) ^ 2 * S.card *
        (sum_unique_roots S - Arrangement.sigma k S.card) ^ 2 :=
  Arrangement.openSquare_deficit_sq S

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

/-- **Universal diagonal lower bound.** For `k ≥ 2`, the collision-charging
bound and the definition of `slopeThreshold` give
`R² − R ≤ collisionMax(k,R,D_max) + μ*(k,R)·D_max`. -/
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

/-- **Global lower bound** for every vertex set, no embedding gate needed.
The expression uses truncated natural-number subtraction, so when the lower
bound is negative it reads as `0 ≤ external_neighbors V`. -/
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

/-- **Historical stepping stone (now trivial on the left).** Since
`eventual_hamming_exact` proves the left side outright under the same
hypotheses, this iff only records that the collision inequality always holds.
Characterization of Hamming exactness: the Hamming ball is optimal iff no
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

/-- **Eventual Hamming exactness throughout the binary range.** -/
theorem eventual_hamming_exact {N K R : ℕ}
    (h : can_embed_hypercube R N K)
    (hlarge : R * R - R < N - K + 1) :
    boundary_profile R N K = hamming_profile R N K :=
  Arrangement.ExtraConnectivity.eventual_hamming_exact h hlarge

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
      external_neighbors H ≤ external_neighbors S :=
  Arrangement.HullThreshold.max_defect_minimizer_of_slope_bound hnk hHcard hHdef hDmax hcoll hslope hμ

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
      external_neighbors H < external_neighbors S :=
  Arrangement.HullThreshold.max_defect_strict_of_slope_bound hnk hHcard hHdef hDmax hslope hμ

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
          external_neighbors H < external_neighbors S) :=
  Arrangement.HullThreshold.max_defect_minimizer_at_slopeThreshold hk hnk hkR hexN hμ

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
        external_neighbors H ≤ external_neighbors S) :=
  Arrangement.HullThreshold.max_defect_minimizer_at_slopeThreshold_unconditional hk hnk hkR hμ

/-- **Exact frozen-hull reduction.** For `n ≥ max(k, k·R)` (`0 < k`), the
boundary profile is determined with equality by the single finite support
function `frozenMaxScore` on `R`-sets in `A(k·R,k)`. No witness or slope
hypothesis is needed. -/
theorem frozen_hull_exact {n k R : ℕ} (hk : 0 < k) (hnk : k ≤ n)
    (hkR : k * R ≤ n) :
    boundary_profile R n k + frozenMaxScore k R (n - k + 1) =
      R * k * (n - k) :=
  Arrangement.HullThreshold.frozen_hull_exact hk hnk hkR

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

/-- **Unconditional lower bound** on `κ_g` from the Hamming sandwich.
Subtraction is truncated, so the bound may be `0` when the volume term is
dominated by the error. -/
theorem kappa_lower_from_sandwich (g n k : ℕ) (hnk : k ≤ n) :
    (⨅ r : {r : ℕ // g + 1 ≤ r ∧ 2 * r ≤ Fintype.card (ArrVertex n k)},
        (((r.1 * k - E_seq r.1) * (n - k) -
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

/-! ## K = 2 telescoping and 2D-fiber arithmetic -/

/-- **2D-fiber zero-excess bound.** For a 2D fiber with projection sizes
`a,b` and `r` points, zero slice excess `a+b = σ₂(r)` forces the line-hole
count `a*b-r` to be at most `r-b` (equivalently `a*b+b ≤ 2r`). -/
theorem fiber2d_zero_excess_claims (a b r : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hr : r ≤ a * b) (hbr : b ≤ r) (h1 : r ≤ (a + b) ^ 2 / 4)
    (h2 : (a + b - 1) ^ 2 / 4 < r) :
    a * b + b ≤ 2 * r :=
  Arrangement.fiber2d_zero_excess a b r ha hb hr hbr h1 h2

/-- **All-`R` `K = 2` telescoping base step with `C' = 2`.** For every
`S ⊆ A(n,2)` of size at least two, some coordinate ordering satisfies the
telescoping step against the real `σ₂` and the slice `CL` terms. -/
theorem k2_telescope_exists_claims {n : ℕ} (S : Finset (ArrVertex n 2))
    (hR : 2 ≤ S.card) :
    ∃ c o : Fin 2, c ≠ o ∧
      2 * (Arrangement.lq2 c o S).card ≤
        2 * (S.card * Nat.clog 2 S.card -
          ∑ s ∈ S.image (fun v => v.1 c),
            (S.filter fun v => v.1 c = s).card *
              Nat.clog 2 (S.filter fun v => v.1 c = s).card)
        + 2 * ((S.image fun v => v.1 o).card +
            (S.image fun v => v.1 c).card - sigma 2 S.card) ^ 2 :=
  Arrangement.k2_telescope_exists S hR

/-- **Theorem H, slice form, for `K = 3`.** The sum of the `σ₂` slice
projection costs over all three coordinates is at least `6 R^(2/3)`. -/
theorem k3_slice_sigma2_sum_ge {n : ℕ} (S : Finset (ArrVertex n 3)) :
    6 * (S.card : ℝ) ^ (2 / 3 : ℝ) ≤
      ∑ c : Fin 3, ∑ x ∈ S.image (fun v => v.1 c),
        (sigma 2 (Arrangement.K3TheoremH.sliceCard S c x) : ℝ) :=
  Arrangement.K3TheoremH.slice_sigma2_sum_ge S

/-- **Theorem H, deficit form, for `K = 3` on `ArrVertex n 3`.** -/
theorem theorem_H_K3 {n : ℕ} (S : Finset (ArrVertex n 3)) :
    ((sum_unique_roots S : ℝ) - sigma 3 S.card) -
        2 * ((sigma 3 S.card : ℝ) - 3 * (S.card : ℝ) ^ (2 / 3 : ℝ)) ≤
      ∑ c : Fin 3, ((unique_roots c S : ℝ) +
        (∑ x ∈ S.image (fun v => v.1 c),
          (sigma 2 (Arrangement.K3TheoremH.sliceCard S c x) : ℝ)) -
          sigma 3 S.card) :=
  Arrangement.K3TheoremH.theorem_H S

/-! ## Paper-level claims (stated, not asserted)

Results the paper proves on paper, or conjectures, or cites, that have no Lean
proof here. Each is a `Prop` so that its exact meaning is machine-checked
(it typechecks against the real definitions) but **nothing is assumed**:
none of the theorems above depends on them. Statuses:

| Claim | Paper | Status |
| --- | --- | --- |
| `PowerOfTwoFractureGap` | Thm `fracture` | proved in `FractureGap.lean` (`Arrangement.power_of_two_fracture_gap`) |
| `PartitionGapArithmetic` | Lem `fracture-arith` | proved in `FractureArith.lean` (`Arrangement.partition_gap_arith`) |
| `SecondaryFractureGap` | Conj `secondary-gap` | proved in `SecondaryFracture.lean` (`Arrangement.secondary_fracture_gap`) |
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
Unproved conjecture (scan-supported only). Among all `A(n,k)` where the
Hamming ball of volume `k·(n−k)+1` embeds, its boundary is conjectured to be at
most the full-star boundary exactly at `A(10,5)` and `A(11,5)`. The closed
forms are `|∂star| = C(k,2)·m·(m+1)` and `hamming_profile R n k`. This is a
finite-check target (checked for `k ≤ 40`, `m ≤ 400` by
`scripts/check_star_vs_hamming.py`), not a paper theorem or Lean proof; it is
not an assumption of any theorem above. -/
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

/-- **Power-of-two ladder (historical conditional form).** The fracture-gap
hypothesis `PowerOfTwoFractureGap` is now proved in Lean
(`Arrangement.power_of_two_fracture_gap`, re-exported as
`power_of_two_fracture_gap_holds`); see `power_of_two_ladder_unconditional` in
the promoted spine for the hypothesis-free form. -/
theorem power_of_two_ladder (hgap : PowerOfTwoFractureGap)
    {n k d : ℕ} (hnk : k ≤ n) {B : Finset (ArrVertex n k)}
    (hB : IsBox d B) (hcard : B.card = 2 ^ d)
    (hslack : 2 ^ d * 2 ^ d - 2 ^ d < max 1 (d - 1) * (n - k + 1)) :
    (∀ S : Finset (ArrVertex n k), S.card = 2 ^ d →
        external_neighbors B ≤ external_neighbors S) ∧
      boundary_profile (2 ^ d) n k = external_neighbors B ∧
      boundary_profile (2 ^ d) n k + (n - k + 1) * E_seq (2 ^ d) =
        2 ^ d * k * (n - k) :=
  Arrangement.Claims.power_of_two_ladder hgap hnk hB hcard hslack

end Conditional


/-! ## Promoted Research spine

Public restatements of the completed fracture, attainment, collision and
large-slack connectivity spine now compiled in the default `Proofs` library.
The modules behind them (`FractureGap`, `FractureArith`, `FractureLadder`,
`EseqAttainmentResearch`, `MaxDefectCollisions`, `LevRudnev*`,
`KappaRangeClosed`, `KappaTernaryClosed`, ...) were originally developed under
`Research` and are now part of the default library.
-/

/-! ### Fracture, attainment, and cube order -/

/-- **Power-of-two fracture gap and equality.** -/
theorem power_of_two_fracture_gap_holds : PaperLevel.PowerOfTwoFractureGap :=
  Arrangement.power_of_two_fracture_gap

/-- **Power-of-two partition gap.** -/
theorem partition_gap_arithmetic_holds : PaperLevel.PartitionGapArithmetic :=
  Arrangement.partition_gap_arith

/-- **Secondary fracture gap.** A `(2^d - 1)`-set of defect at least
`E(2^d - 2) + 2` is a `d`-box with one vertex removed. -/
theorem secondary_fracture_gap_holds : PaperLevel.SecondaryFractureGap :=
  Arrangement.secondary_fracture_gap

/-- **Power-of-two ladder, unconditionally.** The fracture gap is discharged
by `Arrangement.power_of_two_fracture_gap`, so the ladder holds with no
assumption beyond the slack inequality. -/
theorem power_of_two_ladder_unconditional
    {n k d : ℕ} (hnk : k ≤ n) {B : Finset (ArrVertex n k)}
    (hB : PaperLevel.IsBox d B) (hcard : B.card = 2 ^ d)
    (hslack : 2 ^ d * 2 ^ d - 2 ^ d < max 1 (d - 1) * (n - k + 1)) :
    (∀ S : Finset (ArrVertex n k), S.card = 2 ^ d →
        external_neighbors B ≤ external_neighbors S) ∧
      boundary_profile (2 ^ d) n k = external_neighbors B ∧
      boundary_profile (2 ^ d) n k + (n - k + 1) * E_seq (2 ^ d) =
        2 ^ d * k * (n - k) :=
  Arrangement.power_of_two_ladder_unconditional hnk hB hcard hslack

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

/-! ### Slope threshold bounds -/

/-- **Power-of-two slope bound.** For `2 ≤ d ≤ k`, the fracture gap and the
zero-collision box top give `μ*(k,2^d) ≤ ceil((4^d-2^d)/(d-1))`. -/
theorem slopeThreshold_power_two {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d)
    (hdk : d ≤ k) :
    slopeThreshold k (2 ^ d) ≤
      (2 ^ d * 2 ^ d - 2 ^ d + (d - 1) - 1) / (d - 1) :=
  Arrangement.HullThreshold.slopeThreshold_power_two hk hd hdk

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

/-- **Dimension-free rigid collision bound.** If `S ⊆ A(n,D)` has zero defect
over the real `σ_D` (`Σ_c |π_c S| = σ_D(|S|)`), then
`X(S) ≤ |S| ⌈log₂ |S|⌉`, with no dependence on `D`. -/
theorem rigid_cross_collisions_le_clog (D : ℕ) (hD : 1 ≤ D)
    {n : ℕ} (S : Finset (ArrVertex n D))
    (hU : sum_unique_roots S = sigma D S.card) :
    cross_collisions S ≤ S.card * Nat.clog 2 S.card :=
  Arrangement.rigid_cross_collisions_le_clog D hD S hU

/-- **Dimension-free top collision bound at maximum defect.** For all
`K, R ≥ 1`, the maximum cross-collision count among maximum-defect `R`-sets
(the `Δ = 0` regime) is at most `R ⌈log₂ R⌉`. This improves the fixed-`K`
linear bound `collisionMax_top_le_linear` by removing the `K(K-1)` factor. -/
theorem collisionMax_top_le_clog {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    collisionMax K R (maxRealizedDefect K R) ≤ R * Nat.clog 2 R :=
  Arrangement.collisionMax_top_le_clog hK hR

/-- Cube-defect form of `collisionMax_top_le_clog`. -/
theorem collisionMax_cube_le_clog {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    collisionMax K R (cube K R) ≤ R * Nat.clog 2 R :=
  Arrangement.collisionMax_cube_le_clog hK hR

/-- **Starred defect slice decomposition.** For last-coordinate slices,
`D*(S) = starDeltaLast S + Σ_s D*(Q_s)`, where
`starDeltaLast S = (|P| - M) + (E(|S|) - ((|S| - M) + Σ_s E(|Q_s|)))`. -/
theorem starDefect_last_decomposition {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) :
    Arrangement.starDefect S = Arrangement.starDeltaLast S +
      ∑ s : Fin n, Arrangement.starDefect (sliceAt S s) :=
  Arrangement.starDefect_last_decomposition S

/-- **Starred slice merging (`Lemma 2`).** There is a set `D` of active slices
with total size at most `starDeltaLast S` and `b' P < 2|S|`, where `b'` is the
number of active slices not in `D`. -/
theorem starMergeLast {n K : ℕ} (S : Finset (ArrVertex n (K + 1)))
    (hS : 1 ≤ S.card) :
    ∃ D ⊆ Arrangement.activeSlices S,
      (∑ s ∈ D, (sliceAt S s).card) ≤ Arrangement.starDeltaLast S ∧
      ((Arrangement.activeSlices S).card - D.card) * (projectionPool S).card <
        2 * S.card :=
  Arrangement.starMergeLast S hS

/-- **Starred slice count bound (`Lemma 3`).** Every active slice count is at
most `3 + 4 starDeltaLast S`, uniformly in the dimension. -/
theorem activeSlices_card_le_starDeltaLast {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (hS : 1 ≤ S.card) :
    (Arrangement.activeSlices S).card ≤ 3 + 4 * Arrangement.starDeltaLast S :=
  Arrangement.activeSlices_card_le_starDeltaLast S hS

/-- Rotation invariance of the starred deficit. -/
theorem starDefect_rotToLast {n K : ℕ} (q : Fin (K + 1))
    (S : Finset (ArrVertex n (K + 1))) :
    Arrangement.starDefect (Arrangement.rotToLast q S) =
      Arrangement.starDefect S :=
  Arrangement.starDefect_rotToLast q S

/-- If a positive slice stays in the same `clog₂` band and is strictly smaller,
then the starred slice delta is at least one (Lemma 4, non-drop step). -/
theorem starDeltaLast_ge_one_of_same_clog {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (s : Fin n)
    (hpos : 0 < (sliceAt S s).card)
    (hlt : (sliceAt S s).card < S.card)
    (hclog : Nat.clog 2 (sliceAt S s).card = Nat.clog 2 S.card) :
    1 ≤ Arrangement.starDeltaLast S :=
  Arrangement.starDeltaLast_ge_one_of_same_clog S s hpos hlt hclog

/-- The pool part of a slice boundary is bounded by the slice size times the
maximum degree of the projection pool. -/
theorem sliceBoundary_inter_pool_card_le {n K : ℕ}
    (s : Fin n) (Q : Finset (ArrVertex n K)) (P : Finset (ArrVertex n K))
    (hQ : Q ⊆ P) :
    (Arrangement.sliceBoundary s Q ∩ P).card ≤
      Q.card * Arrangement.maxDegree P :=
  Arrangement.sliceBoundary_inter_pool_card_le s Q P hQ

/-- **Proposition 5, conditional on the pool degree bound.** -/
theorem sliceBoundary_sum_le_of_maxDegree_le {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (hS : 1 ≤ S.card)
    (hM : Arrangement.maxDegree (Arrangement.projectionPool S) ≤
      2 * Nat.clog 2 S.card + 6 * Arrangement.starDefect S) :
    (∑ s : Fin n,
        (Arrangement.sliceBoundary s (Arrangement.sliceAt S s) ∩
          Arrangement.projectionPool S).card) ≤
      S.card + (1 + 2 * Nat.clog 2 S.card + 6 * Arrangement.starDefect S) *
        Arrangement.starDeltaLast S :=
  Arrangement.sliceBoundary_sum_le_of_maxDegree_le S hS hM

/-- **Lemma 4 (degree against starred deficit).** Every degree in the graph
induced by a finite set is at most `2 clog₂ |P| + 6 D*(P)`. -/
theorem maxDegree_le_clog_starDefect {n K : ℕ} (P : Finset (ArrVertex n K)) :
    Arrangement.maxDegree P ≤ 2 * Nat.clog 2 P.card + 6 * Arrangement.starDefect P :=
  Arrangement.maxDegree_le_clog_starDefect P

/-- **Projection compression**: `D*(π(S)) ≤ D*(S)`. -/
theorem starDefect_projectionPool_le {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (hS : 1 ≤ S.card) :
    Arrangement.starDefect (Arrangement.projectionPool S) ≤
      Arrangement.starDefect S :=
  Arrangement.starDefect_projectionPool_le S hS

/-- **Lemma 4 for the projection pool**. -/
theorem maxDegree_projectionPool_le_clog {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (hS : 1 ≤ S.card) :
    Arrangement.maxDegree (Arrangement.projectionPool S) ≤
      2 * Nat.clog 2 S.card + 6 * Arrangement.starDefect S :=
  Arrangement.maxDegree_projectionPool_le_clog S hS

/-- **Proposition 5** (unconditional). -/
theorem sliceBoundary_sum_le {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (hS : 1 ≤ S.card) :
    (∑ s : Fin n,
        (Arrangement.sliceBoundary s (Arrangement.sliceAt S s) ∩
          Arrangement.projectionPool S).card) ≤
      S.card + (1 + 2 * Nat.clog 2 S.card + 6 * Arrangement.starDefect S) *
        Arrangement.starDeltaLast S :=
  Arrangement.sliceBoundary_sum_le S hS

/-- **Lemma 1(a), dominated case**: if in every coordinate all but at most
`|S|/8` points share one symbol, then the starred deficit is at least
`29|S|/100`. -/
theorem dominated_starDefect_lower {n K : ℕ}
    (S : Finset (ArrVertex n K)) (hcard : 2 ≤ S.card)
    (hdom : ∀ c : Fin K, ∃ s : Fin n,
      8 * (S.filter (fun v => ¬ v.1 c = s)).card < S.card) :
    (29 : ℝ) / 100 * (S.card : ℝ) ≤ (Arrangement.starDefect S : ℝ) :=
  Arrangement.dominated_starDefect_lower S hcard hdom

/-- **Lemma 1(b), dominated case**: under the same coordinate-dominance
hypothesis, every view sees more than `7|S|/8` distinct roots, hence the
excess over the minimum is at least `K|S|/8`. -/
theorem dominated_delta_lower {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n K))
    (hdom : ∀ c : Fin K, ∃ s : Fin n,
      8 * (S.filter (fun v => ¬ v.1 c = s)).card < S.card)
    (hRpow : 2 ^ K ≤ S.card) :
    K * S.card ≤ 8 * (sum_unique_roots S - sigma K S.card) :=
  Arrangement.dominated_delta_lower hK S hdom hRpow

/-- **Theorem 6 (K-free collision bound).** For every finite set `S`,
`X(S) ≤ 37 |S| ceil(log₂ |S|) + 12 Δ*(S)^2`. -/
theorem cross_collisions_le_star {n K : ℕ}
    (S : Finset (ArrVertex n K)) :
    (cross_collisions S : ℝ) ≤
      37 * ((S.card * Nat.clog 2 S.card : ℕ) : ℝ) +
        12 * ((Arrangement.starDefect S : ℕ) : ℝ) ^ 2 :=
  Arrangement.cross_collisions_le_star S

/-- Scaled integer form of Theorem 6. -/
theorem five_mul_cross_collisions_le_star {n K : ℕ}
    (S : Finset (ArrVertex n K)) :
    5 * cross_collisions S ≤
      185 * (S.card * Nat.clog 2 S.card) +
        60 * (Arrangement.starDefect S) ^ 2 :=
  Arrangement.five_mul_cross_collisions_le_star S

/-- **Theorem 2 (log-free bound on the ternary band).** For `|S| ≤ 3 · 2^(K−1)`
and ordinary deficit `Δ ≥ 1`, `X(S) ≤ |S|(24 log₂ Δ + 42) + 12 Δ²`. -/
theorem theorem2_logfree {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n K))
    (hband : S.card ≤ 3 * 2 ^ (K - 1))
    (hDelta : 1 ≤ sum_unique_roots S - sigma K S.card) :
    (cross_collisions S : ℝ) ≤
      (S.card : ℝ) * (24 * Real.logb 2
        ((sum_unique_roots S - sigma K S.card : ℕ) : ℝ) + 42) +
      12 * (((sum_unique_roots S - sigma K S.card : ℕ) : ℝ)) ^ 2 :=
  Arrangement.theorem2_logfree hK S hband hDelta

/-- **Corollary 3(a).** On the ternary band `R ≤ 3 · 2^(K−1)`,
`μ*(K,R) ≤ 54 R`. -/
theorem slopeThreshold_le_fifty_four {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hband : R ≤ 3 * 2 ^ (K - 1)) :
    slopeThreshold K R ≤ 54 * R :=
  Arrangement.slopeThreshold_le_fifty_four hK hR hband

/-- **Theorem 1 at `K = 2`.**  `X(S) ≤ 16920(CL(R) + Δ(S)^2)`. -/
theorem uniform_collision_bound_two {n : ℕ} (S : Finset (ArrVertex n 2)) :
    cross_collisions S ≤
      16920 * (S.card * Nat.clog 2 S.card +
        (sum_unique_roots S - sigma 2 S.card) ^ 2) :=
  Arrangement.uniform_collision_bound_two S

/-- **Low-volume branch of Theorem 1.**  For `R ≤ 2^K`,
`X(S) ≤ 16920(CL(R) + Δ(S)^2)`. -/
theorem uniform_collision_bound_le_two_pow {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n K)) (hband2 : S.card ≤ 2 ^ K) :
    cross_collisions S ≤
      16920 * (S.card * Nat.clog 2 S.card +
        (sum_unique_roots S - sigma K S.card) ^ 2) :=
  Arrangement.uniform_collision_bound_le_two_pow hK S hband2

/-- **Theorem 1 (dimension-uniform collision bound).** For all `K ≥ 1`,
`n`, and `S ⊆ A(n,K)`, `X(S) ≤ 16920 (CL(|S|) + Δ(S)^2)`. -/
theorem uniform_collision_bound_all {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n K)) :
    cross_collisions S ≤
      16920 * (S.card * Nat.clog 2 S.card +
        (sum_unique_roots S - sigma K S.card) ^ 2) :=
  Arrangement.uniform_collision_bound_all hK S

/-- **Lemma 1 (gain)** for the true projection sum `σ`: adding an optimal
`a'`-set increases `σ_d` by at least `σ_d(a')/d`. -/
theorem sigma_gain {d a a' : ℕ} (hd : 1 ≤ d) (ha' : 1 ≤ a') (ha : a' ≤ a) :
    sigma d a' + d * sigma d (a + a') ≤ d * (sigma d a + sigma d a') :=
  Arrangement.sigma_gain hd ha' ha

/-- **Loomis--Whitney** for arrangement sets. -/
theorem loomis_whitney_arr {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n K)) (hS : S.Nonempty) :
    (K : ℝ) * (S.card : ℝ) ^ (((K : ℝ) - 1) / (K : ℝ)) ≤
      (sum_unique_roots S : ℝ) :=
  Arrangement.loomis_whitney_arr hK S hS

/-- **Ordinary-deficit compression.**  `Δ(π_q(S)) ≤ Δ(S)`. -/
theorem delta_projectionPool_le {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (hS : 1 ≤ S.card) :
    Arrangement.deltaDef (projectionPool S) ≤ Arrangement.deltaDef S :=
  Arrangement.delta_projectionPool_le S hS

/-- **Lemma 2 (true-deficit merging).** -/
theorem trueMergeLast {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n (K + 1))) (hS : 1 ≤ S.card) :
    ∃ (U' D' : Finset (Fin n)) (w' : Fin n → ℕ),
      Disjoint U' D' ∧ U' ∪ D' = activeSlices S ∧
      (∀ x ∈ U', 1 ≤ w' x) ∧
      (∀ x ∈ U', w' x ≤ (projectionPool S).card) ∧
      (∑ x ∈ U', w' x = S.card) ∧
      (∀ x ∈ U', (sliceAt S x).card ≤ w' x) ∧
      (∀ x ∈ U', ∀ y ∈ U', x ≠ y →
        (projectionPool S).card < w' x + w' y) ∧
      D' ⊆ activeSlices S ∧
      (∑ x ∈ D', sigma K (sliceAt S x).card) ≤ K * Arrangement.deltaLast S ∧
      Arrangement.sigmaExcess K (projectionPool S).card S.card w' U' + D'.card ≤
        Arrangement.deltaLast S ∧
      Arrangement.sigmaExcess K (projectionPool S).card S.card w' U' ≤
        Arrangement.deltaLast S - D'.card ∧
      ((activeSlices S).card - D'.card) * (projectionPool S).card <
        2 * S.card :=
  Arrangement.trueMergeLast hK S hS

/-- **Lemma 8 (true-deficit slice count).** -/
theorem slices_card_le_true {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n (K + 1))) (hS : 1 ≤ S.card) :
    ((activeSlices S).card : ℝ) ≤
      3 + 8 * (S.card : ℝ) ^ (1 / ((K + 1 : ℕ) : ℝ)) +
        8 * (Arrangement.deltaLast S : ℝ) :=
  Arrangement.slices_card_le_true hK S hS

/-- **Cutting claim** used in Lemma 7. -/
theorem cutting_claim {d A : ℕ} (hd : 2 ≤ d) {u : ℝ} (hu : 10 ≤ u)
    (hAu : u ^ d < (A : ℝ)) :
    ∃ A1 A2 : ℕ, A1 + A2 = A ∧
      (A1 : ℝ) ≤ (63 / 100 : ℝ) * (A : ℝ) ∧
      (A2 : ℝ) ≤ (63 / 100 : ℝ) * (A : ℝ) ∧
      (sigma d A1 : ℝ) + (sigma d A2 : ℝ) ≤
        (sigma d A : ℝ) + (124 / 100 : ℝ) * (A : ℝ) / u :=
  Arrangement.cutting_claim hd hu hAu

/-- **Lemma 7 (largest projection).** -/
theorem max_unique_roots_le {n k : ℕ} (hk : 2 ≤ k)
    (Q : Finset (ArrVertex n k)) (hQ : 1 ≤ Q.card) (c : Fin k) :
    k * unique_roots c Q ≤ 24 * sigma k Q.card + 2 * k * Arrangement.deltaDef Q :=
  Arrangement.max_unique_roots_le hk Q hQ c

/-- **Lemma 9 (long lines).** -/
theorem longLines_le {n k R : ℕ} (hk : 2 ≤ k)
    (P : Finset (ArrVertex n k)) (hP : 1 ≤ P.card) (hPR : P.card ≤ R)
    (hR : 2 ^ (k + 1) < R) :
    ((∑ c : Fin k, (Arrangement.lineMax P c - 1 : ℕ)) : ℝ) ≤
      44 * ((R : ℝ) ^ (1 / (2 : ℝ)) + (Arrangement.deltaDef P : ℝ)) :=
  Arrangement.longLines_le hk P hP hPR hR

/-- **Proposition 10 (large slice boundary).**  In total dimension `K+1`
(with `K ≥ 2`), above `R > 2^(K+1)` and when the last coordinate takes at
least `R/8` of `S`, the boundary of the last-coordinate slices satisfies
`L_q ≤ 2115 R + 4224 (Δ(S)^2 - ∑_s Δ(Q_s)^2)`. -/
theorem large_slice_bound {n K : ℕ} (hK : 2 ≤ K)
    (S : Finset (ArrVertex n (K + 1)))
    (hR : 2 ^ (K + 1) < S.card)
    (hy : S.card ≤ 8 * (S.card - maxSliceSize S)) :
    (((∑ s : Fin n,
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) : ℕ) : ℝ) ≤
      2115 * (S.card : ℝ) +
        4224 * ((deltaDef S : ℝ) ^ 2 -
          ∑ s : Fin n, (deltaDef (sliceAt S s) : ℝ) ^ 2) :=
  Arrangement.large_slice_bound hK S hR hy

/-- **No logarithm at any volume.** For all `K ≥ 1`, `n`, and `S ⊆ A(n,K)`
with ordinary deficit `Δ(S) ≥ 1`,
`X(S) ≤ |S|(11000 log₂ Δ(S) + 17000) + 4224 Δ(S)²`. -/
theorem logfree_all {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n K))
    (hDelta : 1 ≤ sum_unique_roots S - sigma K S.card) :
    (cross_collisions S : ℝ) ≤
      (S.card : ℝ) * (11000 * Real.logb 2
        ((sum_unique_roots S - sigma K S.card : ℕ) : ℝ) + 17000) +
      4224 * (((sum_unique_roots S - sigma K S.card : ℕ) : ℝ)) ^ 2 :=
  Arrangement.logfree_all hK S hDelta

/-- **Corollary 3(b): final dimension-uniform slope bound.**
For all `K,R ≥ 1`, `μ*(K,R) ≤ 21300 R`. -/
theorem slopeThreshold_le_21300 {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    slopeThreshold K R ≤ 21300 * R :=
  Arrangement.slopeThreshold_le_21300 hK hR

/-- **`K = 2` base of Corollary 3(b).**  `μ*(2,R) ≤ 21300 R`. -/
theorem slopeThreshold_two_le_21300 {R : ℕ} (hR : 1 ≤ R) :
    slopeThreshold 2 R ≤ 21300 * R :=
  Arrangement.slopeThreshold_two_le_21300 hR

/-! ### Collisions at maximum defect -/

/-- **Collisions of a set with minimum projection sum.** If `∑_p |π_p(S)| = σ_K(|S|)`,
then `X(S) ≤ τ_K(|S|)`, in every dimension and at every volume. -/
theorem rigid_cross_collisions_le_tau {n K : ℕ} (hK : 1 ≤ K) (S : Finset (ArrVertex n K))
    (hS : sum_unique_roots S = sigma K S.card) :
    cross_collisions S ≤ Arrangement.tau K S.card :=
  Arrangement.rigid_cross_collisions_le_tau K hK S hS

/-- `C_max(K,R) ≤ τ_K(R)`: the largest collision count at maximum defect. -/
theorem collisionMax_top_le_tau {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    collisionMax K R (maxRealizedDefect K R) ≤ Arrangement.tau K R :=
  Arrangement.collisionMax_top_le_tau hK hR

/-- **`C_max(K,R) < R`** for all `K, R ≥ 1`. -/
theorem collisionMax_top_lt {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    collisionMax K R (maxRealizedDefect K R) < R :=
  Arrangement.collisionMax_top_lt hK hR

/-- **Face form.** In dimension `K = n + 2`, `C_max(K,R)` is smaller than the face of the
largest closed box not exceeding `R`. -/
theorem collisionMax_top_lt_face {n R : ℕ} (hR : 1 ≤ R) :
    collisionMax (n + 2) R (maxRealizedDefect (n + 2) R) <
      fsz (n + 2) (chainIdx (n + 2) R) :=
  Arrangement.collisionMax_top_lt_face hR

/-- **Slope lower bound at every volume:** `(R-1)² ≤ μ*(K,R) (K R - σ_K(R))`. -/
theorem sq_le_slopeThreshold_mul_cube {K R : ℕ} (hK : 2 ≤ K) (hR : 1 ≤ R) :
    (R - 1) ^ 2 ≤ slopeThreshold K R * cube K R :=
  Arrangement.sq_le_slopeThreshold_mul_cube hK hR

/-- **Linear slope lower bound for `R ≥ 4`:** `R ≤ 2 K μ*(K,R)`. This removes the volume
condition of `slope_linear_lower_bound`. -/
theorem slope_linear_lower_bound_all {K R : ℕ} (hK : 2 ≤ K) (hR : 4 ≤ R) :
    R ≤ 2 * K * slopeThreshold K R :=
  Arrangement.slope_linear_lower_bound_all hK hR

/-- **Exact profile at slack linear in `R`.** -/
theorem exact_profile_linear_slack {n K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hn : K * R ≤ n)
    (hslack : ((K * K - K) * (4 * R + cube K R) + 1) / 2 ≤ n - K + 1) :
    boundary_profile R n K + K * R +
        collisionMax K R (maxRealizedDefect K R) =
      (n - K + 1) * sigma K R :=
  Arrangement.exact_profile_linear_slack hK hR hn hslack

/-! ### Semi-cube plateaus and all-`g` sandwich -/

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
    (hm : ((g + 1) * K) ^ 2 ≤ m) :
    ((((m + 1) * sigma K (g + 1) - kappaError K g : ℕ) : ℕ∞) ≤
        kappa g (K + m) K ∧
      kappa g (K + m) K ≤
        (((m + 1) * sigma K (g + 1) - (g + 1) * K : ℕ) : ℕ∞)) :=
  Arrangement.kappa_all_g_sandwich hK hm

/-! ### Binary and ternary `κ_g` closed forms -/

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
    Arrangement.Diagnosability.IsExactGExtraDiagnosability (Ank 4 3) 0 3 :=
  Arrangement.DiagnosabilityInstances.exact_gExtraDiagnosability_A_4_3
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
