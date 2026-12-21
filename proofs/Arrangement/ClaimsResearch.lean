import Arrangement.Claims
import Arrangement.EseqEqualityResearch
import Arrangement.EseqAttainmentResearch
import Arrangement.CubeEdgeIsoperimetryResearch
import Arrangement.BinaryBoxResearch
import Arrangement.CollisionSplitResearch
import Arrangement.ProductShellabilityResearch
import Experimental.A83ProfileResearch
import Experimental.A105ResidualBridgeResearch
import Experimental.SliceCascade
import Experimental.A94ProfileCascade
import Experimental.A105BootstrapWalk
import Experimental.A105SymbolExclusion
import Experimental.A105FrequencyCoupled
import Experimental.A105WindowBootstrap
import Arrangement.SliceEnvelopeResearch
import Arrangement.SliceProfileBridgeResearch
import Arrangement.HullSliceRecurrence
import Arrangement.MaxDefectCollisions
import Arrangement.CubeClosureArithmetic
import Arrangement.refuted.RestrictedCounterexample

/-!
# ClaimsResearch: results outside the default build

Companion to `Claims.lean`. Same convention: each claim restates a result by its
full type and is discharged by the existing declaration. Build with
`lake build Research` (this file is a root of the `Research` library).

* §R1 arithmetic of A000788 (equality cases / rigidity inputs)
* §R2 cube edge-isoperimetry and box uniqueness
* §R3 exact collision / projection identities
* §R4 refutations: the exact Hamming claim is false (`Refuted` library)
* §R5 exact small profiles and the `A(10,5)` reduction

**Trust note.** The §R4 refutations use `native_decide` in
`refuted/*Counterexample.lean` (finite check on `A(11,6)`). They are kernel-sound
only modulo the compiler (`Lean.ofReduceBool`); everything else here is not.
-/

namespace Arrangement.ClaimsResearch

open Arrangement

/-! ## §R1 A000788 arithmetic -/

/-- **Equality case of superadditivity** (`Lemma B`): for `a ≤ b`, the interface
loss `min a b = a` is exact iff `(a,b)` is an `EqPair`. -/
theorem E_superadditive_equality_iff (a b : ℕ) (hab : a ≤ b) :
    E_seq (a + b) = E_seq a + E_seq b + a ↔ EqPair a b :=
  E_add_min_eq_iff a b hab

/-- **No four slices attain equality**: a maximum-defect set cannot split into
`≥ 4` slices with every term tight (shellability input). -/
theorem no_four_tight_slices (s t : ℕ) (l : List ℕ) (hs : 0 < s) (hst : s ≤ t)
    (htl : ∀ x ∈ l, t ≤ x) (hlen : 2 ≤ l.length)
    (heq : E_seq (s + (t :: l).sum) + (t :: l).foldr max 0 =
      E_seq s + ((t :: l).map E_seq).sum + (s + (t :: l).sum)) : False :=
  no_four_slices s t l hs hst htl hlen heq

/-! ## §R2 Cube edge-isoperimetry and boxes -/

/-- **Hypercube edge-isoperimetric bound** (Harper-type), via the recursive
`edgeBound d`. -/
theorem cube_edge_isoperimetry {d : ℕ} (C : Finset (Cube d)) :
    orderedCubeEdges C ≤ edgeBound d C.card :=
  orderedCubeEdges_le_edgeBound C

/-- Any 6 vertices of `Q₄` span at most 7 edges. -/
theorem Q4_six_vertices_at_most_seven_edges (C : Finset Cube4)
    (hC : C.card = 6) : cubeEdges C ≤ 7 :=
  cube4_six_edges_le_seven C hC

/-- **Binary-box rigidity.** A 16-set in `A(n,4)` using ≤ 2 symbols per
coordinate is exactly a product box of pairwise-disjoint symbol pairs. -/
theorem binary_box_rigidity {n : ℕ} (Q : Finset (ArrVertex n 4))
    (hcard : Q.card = 16)
    (hcoord : ∀ p : Fin 4, (coordSymbols Q p).card ≤ 2) :
    let S : Fin 4 → Finset (Fin n) := fun p => coordSymbols Q p
    (∀ p, (S p).card = 2) ∧
      (∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q)) ∧
      (∀ v : ArrVertex n 4, v ∈ Q ↔ ∀ p, v.1 p ∈ S p) :=
  eq_symbolBox_of_coordSymbols_card_le_two Q hcard hcoord

/-! ## §R3 Exact identities -/

/-- **Projection-loss split.** Collapse of `S` under `π` decomposes exactly over
a sub-block `B`, its complement, and the interface image. -/
theorem projection_loss_decomposition
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (π : α → β) (S B : Finset α) (hBS : B ⊆ S) :
    let C := S \ B
    let I := C.filter (fun x => π x ∈ B.image π)
    S.card - (S.image π).card =
      (B.card - (B.image π).card) +
        (C.card - (C.image π).card) + (I.image π).card :=
  projection_loss_split π S B hBS

/-- **One-step collision split identity**: exact change in cross-collisions when
one vertex is inserted. -/
theorem collision_split_identity : CollisionSplitIdentity :=
  collisionSplitIdentity

/-! ## §R4 Refutations -/

/-- **The exact embedding-gated Hamming bound is false.** The full star in
`A(11,6)` (31 vertices, boundary 450) has `450 < 476`, the Hamming value, while
satisfying the gate. This is why the capstone is a sandwich, not an equality. -/
theorem exact_hamming_bound_fails :
    ¬ ∀ R n k : ℕ, refuted.RestrictedLowerBound R n k :=
  not_forall_restricted_lower_bound

/-! ## §R5 Exact small profiles and the `A(10,5)` reduction -/

/-- `Φ_{8,3}(5) ≥ 43`, a closed exact lower bound by slice recursion. -/
theorem profile_A_8_3_five : 43 ≤ boundary_profile 5 8 3 :=
  profile_83_five_ge_43

/-- **Reduction of `A(10,5)` at `R = 26` to a finite residual.** If every
26-set whose sorted slice profile is *not* closed by the plain-recursion table
has boundary `≥ 298`, then `Φ_{10,5}(26) ≥ 298`. -/
theorem A_10_5_profile_26_of_residual
    (hres : ∀ S : Finset (ArrVertex 10 5), S.card = 26 →
      (∀ a : ℕ,
        (a, sortedSliceList 9 (fun s : Fin 10 => (sliceAt S s).card)) ∉
          closedTargetsAll) →
      298 ≤ external_neighbors S) :
    298 ≤ boundary_profile 26 10 5 :=
  boundary_profile_26_10_5_ge_298_of_residual hres

/-! ## §R6 Analytic slice-envelope bounds -/

/-- **Monotone two-branch plainBound lower bound.** Merging the occupied-slice
profile sum and useful-absorption sum via
`φ q + max 0 (P - q - φ q) = max (φ q) (P - q)` gives a lower bound with no
upper-bound hypothesis on the child profile. -/
theorem plainBound_two_branch_lower {N K : ℕ} (hK : K ≤ N + 1)
    (R P : ℕ) (a : Fin (N + 1) → ℕ) (φ : ℕ → ℕ)
    (hR : R = ∑ s, a s) :
    max ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ)
        ((((N + 1 : ℕ) : ℤ) - (K : ℤ) - ((occupiedSlices a).card : ℕ)) * (P : ℤ) +
          ((∑ s ∈ occupiedSlices a, max (φ (a s)) (P - a s) : ℕ) : ℤ))
      ≤ (plainBound N K R P a φ : ℤ) :=
  plainBound_ge_max_occupied_and_pool hK R P a φ hR

/-- Exact few-slice branch of the occupied-slice formula. With at most
`N+1-K` active slices, the pool coefficient is nonnegative and the max term
collapses to useful absorption. -/
theorem plainBound_few_slices_exact {N K : ℕ} (hK : K ≤ N + 1)
    (R P : ℕ) (a : Fin (N + 1) → ℕ) (φ : ℕ → ℕ)
    (hR : R = ∑ s, a s) (hPool : R ≤ (N + 1 - K) * P)
    (ht : (occupiedSlices a).card ≤ N + 1 - K) :
    (plainBound N K R P a φ : ℤ) =
      ((((N + 1 - K - (occupiedSlices a).card) * P +
        (∑ s ∈ occupiedSlices a, φ (a s)) +
        (∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s))) : ℕ) : ℤ)) :=
  plainBound_eq_few_occupied_slices hK R P a φ hR hPool ht

/-- Exact many-slice branch. Above the threshold `N+1-K`, excess slice
count subtracts pool capacity from the useful-absorption term. -/
theorem plainBound_many_slices_exact {N K : ℕ} (hK : K ≤ N + 1)
    (R P : ℕ) (a : Fin (N + 1) → ℕ) (φ : ℕ → ℕ)
    (hR : R = ∑ s, a s) (hPool : R ≤ (N + 1 - K) * P)
    (ht : N + 1 - K < (occupiedSlices a).card) :
    (plainBound N K R P a φ : ℤ) =
      (((∑ s ∈ occupiedSlices a, φ (a s)) +
        max 0 ((∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s))) -
          ((occupiedSlices a).card - (N + 1 - K)) * P) : ℕ) : ℤ) :=
  plainBound_eq_many_occupied_slices hK R P a φ hR hPool ht

/-- **Analytic `A(9,4)` two-piece envelope bound.** For every `R ≥ 27` and
every pool size `P` (no cap on `P` or `R`), a 9-slice state with every slice
size at most `min(22,P)` and a child profile satisfying `φ 1 ≥ 15`,
`φ 2 ≥ 24`, and `φ q ≥ 2q+26` for `3 ≤ q ≤ 22`, has `plainBound 8 3 R P a φ ≥
157`.

**Scope.** This is a statement about the arithmetic function `plainBound`
under the slice-cap (`a_s ≤ 22`, `a_s ≤ P`) and child-envelope hypotheses.
The graph-level slice-cap bridge for `A(9,4)` is stated below; eliminating
heavy slices `> 22` and proving the unrestricted middle-range profile bound
remain separate tasks. -/
theorem A94_two_piece_envelope_lower (R P : ℕ) (a : Fin 9 → ℕ) (φ : ℕ → ℕ)
    (hR : R = ∑ s, a s) (hR27 : 27 ≤ R)
    (hcap22 : ∀ s, a s ≤ 22) (hcapP : ∀ s, a s ≤ P)
    (hφ1 : 15 ≤ φ 1) (hφ2 : 24 ≤ φ 2)
    (hφ3 : ∀ q, 3 ≤ q → q ≤ 22 → 2 * q + 26 ≤ φ q) :
    (157 : ℤ) ≤ (plainBound 8 3 R P a φ : ℤ) :=
  plainBound_8_3_ge_157 R P a φ hR hR27 hcap22 hcapP hφ1 hφ2 hφ3


/-- **Graph-level `A(9,4)` slice-cap bridge.** If `S ⊆ A(9,4)` has at least
27 vertices and every last-symbol slice of `S` has at most 22 vertices, then
`|∂S| ≥ 157`.  The projection-pool cap is automatic. -/
theorem A94_external_neighbors_ge_157_of_slice_cap
    (S : Finset (ArrVertex 9 4)) (hcard27 : 27 ≤ S.card)
    (hcap22 : ∀ s : Fin 9, (sliceAt S s).card ≤ 22) :
    157 ≤ external_neighbors S :=
  Arrangement.A94_external_neighbors_ge_157_of_slice_cap S hcard27 hcap22

/-- **One-slice telescope.** For a set in `A(n,k+1)`, its ambient external
boundary plus its volume dominates the child-slice volume times `n-k`, plus
the boundary of that slice within its fixed-symbol alphabet. This is the
analytic tool for heavy slices; it does not by itself rule them out, since a
separate lower bound on the child slice boundary is still needed. -/
theorem one_slice_telescope {n k : ℕ} (S : Finset (ArrVertex n (k + 1)))
    (s : Fin n) (hk : k < n) :
    external_neighbors S + S.card ≥
      (n - k) * (sliceAt S s).card +
        (sliceBoundary s (sliceAt S s)).card :=
  Arrangement.external_neighbors_add_card_ge_slice_boundary S s hk

/-- **Conditional `A(9,4)` profile bound (vacuous; prefer the minimizer form
below).** Its hypothesis, that *every* `R`-set obeys the cap `a_s ≤ 22`, is
unsatisfiable for `R ≥ 27`: a set concentrated in one last-symbol slice
violates it for `R ≤ 336`, and pigeonhole violates it for `R > 198`. -/
theorem boundary_profile_9_4_ge_157_of_slice_cap
    {R : ℕ} (hex : ∃ V : Finset (ArrVertex 9 4), V.card = R)
    (hcard27 : 27 ≤ R)
    (hcap22 : ∀ S : Finset (ArrVertex 9 4), S.card = R →
      ∀ s : Fin 9, (sliceAt S s).card ≤ 22) :
    157 ≤ boundary_profile R 9 4 :=
  Arrangement.boundary_profile_9_4_ge_157_of_slice_cap hex hcard27 hcap22


/-- **Conditional `A(9,4)` profile bound, minimizer form.** If every
boundary-minimizing `R`-set (`R ≥ 27`) has all slices `≤ 22`, then
`Φ_{9,4}(R) ≥ 157`.  Ruling out heavy-slice minimizers is the remaining step
toward an unconditional middle-range bound. -/
theorem boundary_profile_9_4_ge_157_of_minimizer_cap
    {R : ℕ} (hex : ∃ V : Finset (ArrVertex 9 4), V.card = R)
    (hcard27 : 27 ≤ R)
    (hcap22 : ∀ S : Finset (ArrVertex 9 4), S.card = R →
      external_neighbors S = boundary_profile R 9 4 →
      ∀ s : Fin 9, (sliceAt S s).card ≤ 22) :
    157 ≤ boundary_profile R 9 4 :=
  Arrangement.boundary_profile_9_4_ge_157_of_minimizer_slice_cap hex hcard27
    hcap22

/-! ## §R7 Exact attainment range of `E(R)` in `A(k·R,k)` -/

/-- **Attainment range of the maximal defect `E(R)`.** For `k ≥ 1, R ≥ 1`, the
maximum realized defect in the frozen universe `A(k·R,k)` equals `E_seq R`
exactly when `R ≤ 3·2^(k−1)`. -/
theorem maxRealizedDefect_eq_E_seq_iff {k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R) :
    maxRealizedDefect k R = E_seq R ↔ R ≤ 3 * 2 ^ (k - 1) :=
  Arrangement.maxRealizedDefect_eq_E_seq_iff hk hR

/-- **Existence up to the ternary threshold.** In `A(k·R,k)` the defect ceiling
`E_seq R` is attained for every `R ≤ 3·2^(k−1)`. -/
theorem exists_maxDefect_of_le_three_two_pow {k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R)
    (hbound : R ≤ 3 * 2 ^ (k - 1)) :
    ∃ S : Finset (ArrVertex (k * R) k), S.card = R ∧
      DefectVal R S = E_seq R :=
  Arrangement.exists_maxDefect_of_le_three_two_pow hk hR hbound

/-- **Converse range bound.** In any `A(n,k)` (`k ≥ 1`), an `R`-set attaining
the universal defect ceiling `E_seq R` must satisfy `R ≤ 3·2^(k−1)`. -/
theorem defect_eq_E_seq_le_three_two_pow {n k R : ℕ} (hk : 1 ≤ k)
    (S : Finset (ArrVertex n k)) (hS : S.card = R)
    (hD : DefectVal R S = E_seq R) :
    R ≤ 3 * 2 ^ (k - 1) :=
  Arrangement.defect_eq_E_seq_le_three_two_pow hk S hS hD


/-! ## §R8 Exact collision slice recurrence and power-of-two collision top -/

/-- **Exact last-coordinate recurrence for cross-collisions.** For
`S ⊆ A(n,k+1)`, the collision count splits into the restricted slice
collision counts plus the boundary words absorbed by the projection pool. -/
theorem cross_collisions_slice_recurrence {m k : ℕ}
    (S : Finset (ArrVertex (m + 1) (k + 1))) :
    cross_collisions S =
      (∑ s : Fin (m + 1), cross_collisions
        (restrictFinset s (sliceAt S s) (fun x hx => sliceAt_avoids S s hx))) +
      (∑ s : Fin (m + 1),
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) :=
  Arrangement.cross_collisions_slice_recurrence S

/-- **Power-of-two top collision value.** For `1 ≤ k` and `d ≤ k`, every
maximum-defect set in `A(k·2^d,k)` is a `d`-box and therefore has zero
cross-collisions; hence `C_max(k,2^d,E(2^d)) = 0`. -/
theorem collisionMax_pow_two_of_le {k d : ℕ} (hk : 1 ≤ k) (hdk : d ≤ k) :
    collisionMax k (2 ^ d) (E_seq (2 ^ d)) = 0 :=
  Arrangement.collisionMax_pow_two_of_le hk hdk


/-- **Frozen Hamming-ball collision value.** At volume `R` with binary
dimension fitting in `k`, `X(HB_R) = C_constant R - E_seq R`. -/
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


/-- **Hamming-ball collision lower bound.** Whenever the binary ball embeds in
`A(k·R,k)`, its collision count is at most the top collision maximum at defect
`E_seq R`. -/
theorem cross_collisions_hamming_ball_le_collisionMax {k R : ℕ} (hk : 1 ≤ k)
    (hR : 1 ≤ R) (hd : bit_length (R - 1) ≤ k) :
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
          exact hnk)) ≤
      collisionMax k R (E_seq R) :=
  Arrangement.cross_collisions_hamming_ball_le_collisionMax hk hR hd

/-- **Cube-closure arithmetic constant.** The Hamming-ball collision
constant at the predecessor of a power of two is explicit. -/
theorem C_constant_pow_two_sub_one {k : ℕ} (hk : 1 ≤ k) :
    C_constant (2 ^ k - 1) = E_seq (2 ^ k - 1) + k - 1 :=
  Arrangement.C_constant_pow_two_sub_one hk

/-- **Cube-closure Hamming-ball arithmetic.** At volume `2^k - 1`, the
frozen Hamming ball has exactly `k - 1` cross-collisions. -/
theorem cross_collisions_hamming_ball_pow_two_sub_one {k : ℕ} (hk : 2 ≤ k) :
    cross_collisions
      (hamming_ball_subset (2 ^ k - 1) (k * (2 ^ k - 1)) k
        (bit_length (2 ^ k - 2)) (by
          have hp4 : 4 ≤ 2 ^ k := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
          have hbit : bit_length (2 ^ k - 1 - 1) ≤ k := by
            rw [show 2 ^ k - 1 - 1 = 2 ^ k - 2 by omega]
            have hlt : 2 ^ k - 2 < 2 ^ k := by omega
            rw [bit_length_eq_size]
            exact Nat.size_le.mpr (by omega)
          exact hbit)
        (by
          have hp4 : 4 ≤ 2 ^ k := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
          have hR : 2 ≤ 2 ^ k - 1 := by
            have : 2 ≤ 2 ^ k := by omega
            omega
          have : k + bit_length (2 ^ k - 2) ≤ k * (2 ^ k - 1) := by
            have hb : bit_length (2 ^ k - 2) ≤ k := by
              rw [bit_length_eq_size]
              exact Nat.size_le.mpr (by omega)
            nlinarith
          exact this)) = k - 1 :=
  Arrangement.cross_collisions_hamming_ball_pow_two_sub_one hk


/-- **Zero-deficit slice simplification.** At zero defect, the projection pool
has the largest-slice size, the slice partition inequality is tight, and every
slice is itself maximum-defect. -/
theorem zero_deficit_slice_decomposition {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1)))
    (hzero : E_seq S.card = Claims.PaperLevel.defect S) :
    (projectionPool S).card = maxSliceSize S ∧
    (S.card - maxSliceSize S) +
        (∑ s : Fin n, E_seq (sliceAt S s).card) = E_seq S.card ∧
    (∀ s : Fin n,
      E_seq (sliceAt S s).card = Claims.PaperLevel.defect (sliceAt S s)) :=
  Arrangement.zero_deficit_slice_decomposition S hzero

/-- At zero deficit, any largest slice equals the projection pool, so its
slice-boundary contribution to the cross-collision recurrence vanishes. -/
theorem zero_deficit_largest_sliceBoundary_disjoint {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1)))
    (hzero : E_seq S.card = Claims.PaperLevel.defect S)
    (s1 : Fin n) (hs1 : (sliceAt S s1).card = maxSliceSize S) :
    sliceBoundary s1 (sliceAt S s1) ∩ projectionPool S = ∅ :=
  Arrangement.zero_deficit_largest_sliceBoundary_disjoint S hzero s1 hs1

/-- **Three-slice equality shape.** Three positive slice sizes satisfying the
multi-slice partition equality have the two largest slices equal to a common
power of two. -/
theorem three_slice_equality_shape {x y z : ℕ}
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (heq : E_seq (x + y + z) + z =
      E_seq x + E_seq y + E_seq z + (x + y + z)) :
    ∃ j : ℕ, 0 < j ∧ y = 2 ^ (j - 1) ∧ z = 2 ^ (j - 1) :=
  Arrangement.three_slice_equality_shape hx hxy hyz heq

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

/-- **The `A(10,5)` profile is at least `298` on `[33,60]`**, by three rungs of
plain slice recursion. -/
theorem a105_profile_ge_298_of_33_le {r : ℕ} (h1 : 33 ≤ r) (h2 : r ≤ 60) :
    298 ≤ boundary_profile r 10 5 :=
  Arrangement.Bootstrap.profile_105_window h1 h2

/-- **`κ₂₅(A(10,5)) ≥ 298` is reduced to the profile window `[26,32]`.** -/
theorem kappa25_A105_ge_298_of_window_26_32
    (h : ∀ r : ℕ, 26 ≤ r → r ≤ 32 → 298 ≤ boundary_profile r 10 5) :
    (298 : ℕ∞) ≤ ExtraConnectivity.kappa 25 10 5 :=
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

end Arrangement.ClaimsResearch
