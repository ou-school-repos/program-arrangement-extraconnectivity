import Arrangement.DefectCollisionHull
import Arrangement.EseqAttainmentResearch
import Arrangement.FractureGap
import Arrangement.Claims
import Arrangement.CrossTop
import Arrangement.EseqEqualityResearch

/-!
# Maximal-defect collision bounds

This module packages the first consequences of the exact slice recurrence for
cross-collisions and the power-of-two fracture gap: at a power-of-two volume
`2^d` inside the binary band `d ≤ k`, every maximum-defect set is a `d`-box,
hence has zero cross-collisions.  Thus the top collision value is `0`, matching
`X(HammingBall)`.
-/

namespace Arrangement
open Finset

noncomputable section
open Classical

/-- At volume `R = 2^d ≤ 2^k`, the maximum collision count among sets attaining
the maximal defect `E_seq R` in `A(k·R,k)` is zero. -/
theorem collisionMax_pow_two_of_le {k d : ℕ} (hk : 1 ≤ k) (hdk : d ≤ k) :
    collisionMax k (2 ^ d) (E_seq (2 ^ d)) = 0 := by
  let R := 2 ^ d
  have hRpos : 1 ≤ R := by
    dsimp [R]
    have hpos : 0 < 2 ^ d := pow_pos (by norm_num) d
    omega
  have hbound : R ≤ 3 * 2 ^ (k - 1) := by
    have hRle : R ≤ 2 ^ k := by
      dsimp [R]
      exact Nat.pow_le_pow_right (by norm_num) hdk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hpow : (2 : ℕ) ^ (k' + 1) = 2 * 2 ^ k' := by rw [pow_succ]; ring
    have hle : 2 * 2 ^ k' ≤ 3 * 2 ^ k' :=
      Nat.mul_le_mul_right _ (by norm_num)
    have hsub : k' + 1 - 1 = k' := by omega
    rw [hpow] at hRle
    rw [hsub]
    omega
  apply le_antisymm
  · unfold collisionMax
    rw [Finset.sup_le_iff]
    intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
    obtain ⟨hWcard, hWdef⟩ := hW
    have hdefPaper : Claims.PaperLevel.defect W = E_seq (2 ^ d) := by
      unfold Claims.PaperLevel.defect
      rw [hWcard]
      exact hWdef
    have hgap := Arrangement.power_of_two_fracture_gap (k * R) k d W
      (by simpa [R] using hWcard)
    have hbox : Claims.PaperLevel.IsBox d W := hgap.1.mp hdefPaper
    have hX0 : cross_collisions W = 0 :=
      Claims.Conditional.IsBox.cross_collisions_eq_zero hbox
    rw [hX0]
  · exact Nat.zero_le _

/-- The frozen Hamming ball at any volume `R` whose binary dimension fits in
`k` has the explicit collision value `C_constant R - E_seq R`. -/
theorem cross_collisions_hamming_ball_frozen {k R : ℕ} (_hk : 1 ≤ k) (hR : 1 ≤ R)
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
      C_constant R - E_seq R := by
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
  have hclosed := hb_cross_collisions_closed R hR (bit_length (R - 1)) rfl hd hnk
  unfold HBCrossCollisions at hclosed
  omega

/-- **Hamming-ball collision lower bound.** Whenever the binary ball embeds in
`A(k·R,k)`, it realizes the maximal defect `E_seq R`, so its collision count is
at most the top collision maximum. -/
theorem cross_collisions_hamming_ball_le_collisionMax {k R : ℕ} (_hk : 1 ≤ k)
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
      collisionMax k R (E_seq R) := by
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
  let HB := hamming_ball_subset R (k * R) k (bit_length (R - 1)) hd hnk
  have hcard : HB.card = R :=
    hamming_ball_card hd hnk rfl
  have hroots : sum_unique_roots HB + E_seq R = R * k :=
    hb_sum_unique_roots hd hnk rfl
  have hdef : DefectVal R HB = E_seq R := by
    unfold DefectVal
    omega
  unfold collisionMax
  apply Finset.le_sup
  simp [HB, hcard, hdef]

/-! ## Zero-deficit slice simplification and three-slice arithmetic -/

/-- At zero deficit, every term in the exact deficit decomposition vanishes. -/
theorem zero_deficit_slice_decomposition {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1)))
    (hzero : E_seq S.card = Claims.PaperLevel.defect S) :
    (projectionPool S).card = maxSliceSize S ∧
    (S.card - maxSliceSize S) +
        (∑ s : Fin n, E_seq (sliceAt S s).card) = E_seq S.card ∧
    (∀ s : Fin n,
      E_seq (sliceAt S s).card = Claims.PaperLevel.defect (sliceAt S s)) := by
  have hdec := delta_decomp S
  have h1 := maxSliceSize_le_pool S
  set t1 := (projectionPool S).card - maxSliceSize S
  set t2 := E_seq S.card -
    ((S.card - maxSliceSize S) + ∑ s : Fin n, E_seq (sliceAt S s).card)
  set t3 := ∑ s : Fin n,
    (E_seq (sliceAt S s).card - Claims.PaperLevel.defect (sliceAt S s))
  have hsum0 : t1 + t2 + t3 = 0 := by
    dsimp [t1, t2, t3] at *
    omega
  have ht1 : t1 = 0 := by omega
  have ht2 : t2 = 0 := by omega
  have ht3 : t3 = 0 := by omega
  have hP : (projectionPool S).card = maxSliceSize S := by
    dsimp [t1] at ht1
    omega
  have hsumE := sum_E_seq_slice_le S
  have hpart : (S.card - maxSliceSize S) +
      (∑ s : Fin n, E_seq (sliceAt S s).card) = E_seq S.card := by
    dsimp [t2] at ht2
    omega
  have hslice : ∀ s : Fin n,
      E_seq (sliceAt S s).card = Claims.PaperLevel.defect (sliceAt S s) := by
    intro s
    have hmem : s ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ s
    have hle := Finset.single_le_sum
      (fun i _ => Nat.zero_le
        (E_seq (sliceAt S i).card - Claims.PaperLevel.defect (sliceAt S i)))
      hmem
    have hdle := defect_le_E (sliceAt S s)
    dsimp [t3] at ht3
    omega
  exact ⟨hP, hpart, hslice⟩

/-- At zero deficit, the projection pool equals any largest slice. -/
theorem zero_deficit_largest_slice_eq_pool {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1)))
    (hzero : E_seq S.card = Claims.PaperLevel.defect S)
    (s1 : Fin n) (hs1 : (sliceAt S s1).card = maxSliceSize S) :
    sliceAt S s1 = projectionPool S := by
  obtain ⟨hP, -, -⟩ := zero_deficit_slice_decomposition S hzero
  apply Finset.eq_of_subset_of_card_le (sliceAt_subset_pool S s1)
  omega

/-- At zero deficit, the boundary of a largest slice does not meet the
projection pool (so its contribution to the cross-collision recurrence is
zero). -/
theorem zero_deficit_largest_sliceBoundary_disjoint {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1)))
    (hzero : E_seq S.card = Claims.PaperLevel.defect S)
    (s1 : Fin n) (hs1 : (sliceAt S s1).card = maxSliceSize S) :
    sliceBoundary s1 (sliceAt S s1) ∩ projectionPool S = ∅ := by
  have hEq := zero_deficit_largest_slice_eq_pool S hzero s1 hs1
  rw [← hEq]
  ext w
  constructor
  · intro hw
    have h1 := Finset.mem_inter.mp hw
    exact absurd h1.2 (mem_sliceBoundary_iff.mp h1.1).2.1
  · intro hw
    simp at hw

/-- **Three-slice equality shape.** If three positive slice sizes `x ≤ y ≤ z`
satisfy the equality case of the multi-slice partition bound, then the two
largest slices are equal powers of two `2^(j-1)` and the smallest is at most
them. -/
theorem three_slice_equality_shape {x y z : ℕ}
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (heq : E_seq (x + y + z) + z =
      E_seq x + E_seq y + E_seq z + (x + y + z)) :
    ∃ j : ℕ, 0 < j ∧ y = 2 ^ (j - 1) ∧ z = 2 ^ (j - 1) := by
  have heqList : E_seq (x + (y + z)) + max y z =
      E_seq x + (E_seq y + E_seq z) + (x + (y + z)) := by
    have hmax : max y z = z := max_eq_right hyz
    have hxyz : x + (y + z) = x + y + z := by ring
    rw [hxyz, hmax]
    omega
  obtain ⟨j, hj⟩ := (smallest_slice_drop x [y, z] hx
    (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> omega)
    (by simp) (by simpa using heqList)).1
  have hge : y + z = 2 ^ j := by simpa using hj
  -- The tail equality forces a tied slice `y = z` (or all three equal).
  have heqTail : E_seq (z + (x + y)) =
      E_seq z + (E_seq x + E_seq y) + (x + y) := by
    have hxyz : z + (x + y) = x + y + z := by ring
    rw [hxyz]
    omega
  have hmaxzx : ∀ a ∈ ([x, y] : List ℕ), a ≤ z := by
    intro a ha
    simp at ha
    rcases ha with rfl | rfl <;> omega
  obtain ⟨a, ha, hza⟩ := three_slices_tied z [x, y] hmaxzx
    (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> omega)
    (by simp) (by simpa using heqTail)
  have hyzEq : y = z := by
    simp at ha
    rcases ha with rfl | rfl
    · omega
    · exact hza
  have hpos : 0 < y := by omega
  have hjpos : 0 < j := by
    by_contra hnot
    have hj0 : j = 0 := by omega
    subst hj0
    simp at hge
    omega
  have h2 : 2 * y = 2 ^ j := by omega
  have hy : y = 2 ^ (j - 1) := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hpow : (2 : ℕ) ^ (j' + 1) = 2 * 2 ^ j' := by rw [pow_succ]; ring
    have hsub : j' + 1 - 1 = j' := by omega
    rw [hpow] at h2
    rw [hsub]
    omega
  exact ⟨j, hjpos, hy, by rw [← hyzEq]; exact hy⟩

/-! ## Two-band predicted top collision count -/

/-- Predicted top collision count `Ξ(k,R)` across the attainment range
`1 ≤ R ≤ 3·2^(k-1)`.  In the binary band `R ≤ 2^k` this is the frozen
Hamming-ball value `C_constant R - E_seq R`; beyond `2^k` it is the ternary-lift
formula `(k-1)(R-2^k) - 2E(R-2^k)`.  This is a target definition: the
binary-band equality is partially proved, while the full two-band equality and
the ternary-band reconciliation remain open. -/
def Xi (k R : ℕ) : ℕ :=
  if R ≤ 2 ^ k then C_constant R - E_seq R
  else (k - 1) * (R - 2 ^ k) - 2 * E_seq (R - 2 ^ k)

lemma Xi_of_le {k R : ℕ} (h : R ≤ 2 ^ k) :
    Xi k R = C_constant R - E_seq R := by
  simp [Xi, h]

lemma Xi_of_gt {k R : ℕ} (h : 2 ^ k < R) :
    Xi k R = (k - 1) * (R - 2 ^ k) - 2 * E_seq (R - 2 ^ k) := by
  simp [Xi, Nat.not_le.mpr h]

example : Xi 3 9 = 2 := by native_decide
example : Xi 3 10 = 2 := by native_decide
example : Xi 3 11 = 2 := by native_decide
example : Xi 3 12 = 0 := by native_decide

/-- Pointwise bound `2 E(b) ≤ r b` for `b ≤ 2^r`, via the top-bit recurrence. -/
lemma two_mul_E_seq_le_pow (r b : ℕ) (hb : b ≤ 2 ^ r) :
    2 * E_seq b ≤ r * b := by
  induction r generalizing b with
  | zero =>
      have hb1 : b ≤ 1 := by simpa using hb
      interval_cases b <;> simp [E_seq, popcount]
  | succ r ih =>
      by_cases hle : b ≤ 2 ^ r
      · have h1 := ih b hle
        have h2 : r * b ≤ (r + 1) * b := Nat.mul_le_mul_right b (by omega)
        omega
      · have hbgt : 2 ^ r < b := by omega
        obtain ⟨m, rfl⟩ : ∃ m, b = 2 ^ r + m := ⟨b - 2 ^ r, by omega⟩
        have hm : m ≤ 2 ^ r := by
          have hpow : (2 : ℕ) ^ (r + 1) = 2 ^ r + 2 ^ r := by
            rw [pow_succ]; ring
          omega
        have hE := E_two_pow_add' r m hm
        have hpow := E_seq_pow r
        have hih := ih m hm
        have hpow' : (2 : ℕ) ^ (r + 1) = 2 ^ r + 2 ^ r := by
          rw [pow_succ]; ring
        -- multiply the goal by unfolding E_seq b and E_seq (2^r)
        rw [hE]
        nlinarith

/-- Top-bit identity in the binary band: for `1 ≤ b ≤ 2^r`,
`C_constant (2^r + b) - E_seq (2^r + b) = r*b - 2 E_seq b`. -/
theorem C_constant_two_pow_add (r b : ℕ) (hb1 : 1 ≤ b) (hb : b ≤ 2 ^ r) :
    C_constant (2 ^ r + b) - E_seq (2 ^ r + b) = r * b - 2 * E_seq b := by
  have hpowE := E_seq_pow r
  have hpowL := sum_bit_length_pow r
  have hE := E_two_pow_add' r b hb
  have hL := sum_bit_length_sum_decomposition (r + 1) b (by omega) (by simpa using hb)
  have hC := C_constant_add_E_seq (2 ^ r + b)
  have hle := two_mul_E_seq_le_pow r b hb
  have hRsub : 2 ^ r + b - 1 = (2 ^ r - 1) + b := by omega
  have hL' : sum_bit_length (2 ^ r + b) =
      sum_bit_length (2 ^ r) + b * (r + 1) := by
    have hsub : r + 1 - 1 = r := by omega
    rw [hsub] at hL
    simpa using hL
  have hC' : C_constant (2 ^ r + b) + E_seq (2 ^ r + b) =
      ((2 ^ r - 1) + sum_bit_length (2 ^ r)) + (b + b * (r + 1)) := by
    rw [hC, hRsub]
    rw [hL']
    ring
  have hpowpos : 0 < 2 ^ r := pow_pos (by norm_num) r
  have hS : (2 ^ r - 1) + sum_bit_length (2 ^ r) = r * 2 ^ r := by omega
  have hE' : E_seq (2 ^ r + b) = E_seq (2 ^ r) + E_seq b + b := hE
  have hbR : b * (r + 1) = r * b + b := by ring
  have h2E : 2 * E_seq (2 ^ r) = r * 2 ^ r := hpowE
  -- all quantities are linear once products are expanded
  have hEq : C_constant (2 ^ r + b) = E_seq (2 ^ r + b) + (r * b - 2 * E_seq b) := by
    omega
  omega

/-- Binary-band evaluation of `Xi` from the top bit: for `r < k` and
`1 ≤ b ≤ 2^r`, `Xi k (2^r + b) = r b - 2 E_seq b`. -/
lemma Xi_two_pow_add {k r b : ℕ} (hrk : r < k) (hb1 : 1 ≤ b)
    (hb : b ≤ 2 ^ r) :
    Xi k (2 ^ r + b) = r * b - 2 * E_seq b := by
  have hle : 2 ^ r + b ≤ 2 ^ k := by
    have h2 : 2 ^ r + b ≤ 2 ^ r + 2 ^ r := by omega
    have h3 : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ]; ring
    have h4 : 2 ^ (r + 1) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [Xi_of_le hle, C_constant_two_pow_add r b hb1 hb]

/-- `Xi k R ≤ Xi (k+1) R` on the full attainment range. -/
lemma Xi_le_succ {k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R)
    (hhi : R ≤ 3 * 2 ^ (k - 1)) :
    Xi k R ≤ Xi (k + 1) R := by
  by_cases hle : R ≤ 2 ^ k
  · have hle' : R ≤ 2 ^ (k + 1) := by
      calc R ≤ 2 ^ k := hle
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Xi_of_le hle, Xi_of_le hle']
  · have hgt : 2 ^ k < R := by omega
    let b := R - 2 ^ k
    have hb1 : 1 ≤ b := by dsimp [b]; omega
    have hRb : R = 2 ^ k + b := by dsimp [b]; omega
    have hb : b ≤ 2 ^ k := by
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp
        ring
      dsimp [b]
      omega
    have hle' : R ≤ 2 ^ (k + 1) := by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have hbound : 3 * 2 ^ (k - 1) ≤ 2 * 2 ^ k := by
        have hpowk : 2 ^ k = 2 * 2 ^ (k - 1) := by
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          simp
          ring
        omega
      omega
    rw [Xi_of_gt hgt, Xi_of_le hle']
    rw [hRb]
    have hsub : 2 ^ k + b - 2 ^ k = b := by omega
    simp only [hsub]
    rw [C_constant_two_pow_add k b hb1 hb]
    have hkb : k * b = (k - 1) * b + b := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp
      ring
    omega

/-- **Two-slice zero-deficit dichotomy.** If `2^r ≤ a₁ < 2^(r+1)`, `1 ≤ a₂ ≤ a₁`,
and `E(a₁+a₂) = E(a₁) + E(a₂) + a₂`, then either `a₁ = 2^r` or
`2^r ≤ a₂`. -/
theorem two_slice_zero_deficit_dichotomy {a1 a2 r : ℕ}
    (ha2 : 1 ≤ a2) (_hle : a2 ≤ a1)
    (hlo : 2 ^ r ≤ a1) (hhi : a1 < 2 ^ (r + 1))
    (heq : E_seq (a1 + a2) = E_seq a1 + E_seq a2 + a2) :
    a1 = 2 ^ r ∨ 2 ^ r ≤ a2 := by
  by_cases hpow : a1 = 2 ^ r
  · exact Or.inl hpow
  · right
    by_contra hlt
    have ha2lt : a2 < 2 ^ r := by omega
    have hu1 : 1 ≤ a1 - 2 ^ r := by omega
    let u := a1 - 2 ^ r
    have ha1eq : a1 = 2 ^ r + u := by dsimp [u]; omega
    have hult : u < 2 ^ r := by dsimp [u]; omega
    by_cases hsum_le : u + a2 ≤ 2 ^ r
    · -- low case: E(u+a2) = E(u) + E(a2), contradicting the minimizer bound
      have hE1 := E_two_pow_add' r (u + a2) hsum_le
      have hEu := E_two_pow_add' r u (by omega)
      have hsum_eq : a1 + a2 = 2 ^ r + (u + a2) := by omega
      have hEqsum : E_seq (a1 + a2) =
          E_seq (2 ^ r) + E_seq (u + a2) + (u + a2) := by
        rw [hsum_eq]; exact hE1
      have hEa1 : E_seq a1 = E_seq (2 ^ r) + E_seq u + u := by
        rw [ha1eq]; exact hEu
      have hcancel : E_seq (u + a2) = E_seq u + E_seq a2 := by omega
      have hmin := E_add_min_le u a2
      have hminpos : 1 ≤ min u a2 := by omega
      omega
    · -- carry case: complement to a contradiction with the minimizer bound
      have hsum_gt : 2 ^ r < u + a2 := by omega
      let z := u + a2 - 2 ^ r
      have hz0 : 1 ≤ z := by dsimp [z]; omega
      have hzlt : z < 2 ^ r := by dsimp [z]; omega
      have hzle : z ≤ 2 ^ (r + 1) := by
        have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
        omega
      have hsum_eq : a1 + a2 = 2 ^ (r + 1) + z := by dsimp [z]; omega
      have hEz := E_two_pow_add' (r + 1) z hzle
      have hEu := E_two_pow_add' r u (by omega)
      have hE2 := E_two_pow_succ r
      have hEa1 : E_seq a1 = E_seq (2 ^ r) + E_seq u + u := by
        rw [ha1eq]; exact hEu
      have hEqsum : E_seq (a1 + a2) =
          E_seq (2 ^ (r + 1)) + E_seq z + z := by
        rw [hsum_eq]; exact hEz
      have hdiff : E_seq (2 ^ r) + E_seq z = E_seq u + E_seq a2 := by
        omega
      let w := 2 ^ r - u
      let x := 2 ^ r - a2
      have hw1 : 1 ≤ w := by dsimp [w]; omega
      have hx1 : 1 ≤ x := by dsimp [x]; omega
      have hwle : w ≤ 2 ^ r := by dsimp [w]; omega
      have hxle : x ≤ 2 ^ r := by dsimp [x]; omega
      have hzeq : 2 ^ r - z = w + x := by dsimp [w, x, z]; omega
      have hzle' : z ≤ 2 ^ r := le_of_lt hzlt
      -- integer complements
      have hcw := E_complement r w hwle
      have hcx := E_complement r x hxle
      have hcz := E_complement r z hzle'
      have hsubw : 2 ^ r - w = u := by dsimp [w]; omega
      have hsubx : 2 ^ r - x = a2 := by dsimp [x]; omega
      rw [hsubw] at hcw
      rw [hsubx] at hcx
      rw [hzeq] at hcz
      have hlow := E_add_min_le w x
      have hminpos : 1 ≤ min w x := by omega
      have hpowE := E_seq_pow r
      -- cast hdiff to ℤ and eliminate the complements
      have hdiffZ : (E_seq (2 ^ r) : ℤ) + (E_seq z : ℤ) =
          (E_seq u : ℤ) + (E_seq a2 : ℤ) := by exact_mod_cast hdiff
      have hpowEZ : (2 * (E_seq (2 ^ r) : ℤ)) = (r : ℤ) * (2 ^ r : ℤ) := by
        exact_mod_cast hpowE
      have hwsum : (w : ℤ) + (x : ℤ) + (z : ℤ) = (2 ^ r : ℤ) := by
        have : w + x + z = 2 ^ r := by dsimp [w, x, z]; omega
        exact_mod_cast this
      have hcontra : (E_seq (w + x) : ℤ) =
          (E_seq w : ℤ) + (E_seq x : ℤ) := by
        have hre : (r : ℤ) * (w : ℤ) + (r : ℤ) * (x : ℤ) + (r : ℤ) * (z : ℤ) =
            (r : ℤ) * (2 ^ r : ℤ) := by
          calc (r : ℤ) * (w : ℤ) + (r : ℤ) * (x : ℤ) + (r : ℤ) * (z : ℤ)
              = (r : ℤ) * ((w : ℤ) + (x : ℤ) + (z : ℤ)) := by ring
            _ = (r : ℤ) * (2 ^ r : ℤ) := by rw [hwsum]
        linarith only [hcw, hcx, hcz, hdiffZ, hpowEZ, hre]
      have hlowZ : (E_seq w : ℤ) + (E_seq x : ℤ) + (min w x : ℤ) ≤
          (E_seq (w + x) : ℤ) := by exact_mod_cast hlow
      have hminposZ : (1 : ℤ) ≤ (min w x : ℤ) := by exact_mod_cast hminpos
      linarith

/-- `Xi k (2^r) = 0` for `r ≤ k`: full binary boxes have no collisions. -/
lemma Xi_two_pow {k r : ℕ} (hr : r ≤ k) : Xi k (2 ^ r) = 0 := by
  cases r with
  | zero =>
      have hle : 1 ≤ 2 ^ k := by
        have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
        omega
      rw [Xi_of_le (by simpa using hle)]
      -- C_constant 1 = E_seq 1 = 0
      have hC : C_constant 1 = 0 := by
        rw [C_constant_def]
        have hE1 : E_seq 1 = 0 := by
          have h := show E_seq 1 = E_seq 0 + popcount 0 from rfl
          rw [h, popcount_zero]
          rfl
        have hL1 : sum_bit_length 1 = 0 := by
          show sum_bit_length 0 + bit_length 0 = 0
          rw [bit_length_eq_size]
          simp [sum_bit_length]
        omega
      simp [hC, E_seq]
  | succ r =>
      have hrk : r < k := by omega
      have hpow : (2 : ℕ) ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
      have hpospow : 0 < 2 ^ r := pow_pos (by norm_num) r
      rw [hpow, Xi_two_pow_add hrk (by omega) (le_refl _)]
      have hE := E_seq_pow r
      omega

/-- Uniform binary top-bit identity allowing `b = 0`. -/
lemma Xi_two_pow_add_zero {k r b : ℕ} (hrk : r < k) (hb : b ≤ 2 ^ r) :
    Xi k (2 ^ r + b) = r * b - 2 * E_seq b := by
  by_cases hb0 : b = 0
  · subst hb0
    simpa using Xi_two_pow (k := k) (r := r) (Nat.le_of_lt hrk)
  · have hb1 : 1 ≤ b := by omega
    exact Xi_two_pow_add hrk hb1 hb

/-- Uniform ternary top-bit identity allowing `t = 0`. -/
lemma Xi_ternary_two_pow_add {k t : ℕ} (_hk : 1 ≤ k)
    (ht : t ≤ 2 ^ (k - 1)) :
    Xi k (2 ^ k + t) = (k - 1) * t - 2 * E_seq t := by
  by_cases ht0 : t = 0
  · subst ht0
    simpa using Xi_two_pow (k := k) (r := k) le_rfl
  · have hgt : 2 ^ k < 2 ^ k + t := by omega
    rw [Xi_of_gt hgt]
    have hsub : 2 ^ k + t - 2 ^ k = t := by omega
    rw [hsub]

/-- **Same-band `Xi` budget identity.** If two slices have sizes in the same
top-bit block `[2^r, 2^(r+1))`, their zero-deficit equality yields exact
saturation of the `Xi` recurrence (including the edge cases `a2 = 2^r` and
`u + w > 2^r`). -/
theorem Xi_budget_same_band {k r a1 a2 : ℕ}
    (hk : 1 ≤ k) (_ha2 : 1 ≤ a2) (hle : a2 ≤ a1)
    (hlo : 2 ^ r ≤ a2) (hhi : a1 < 2 ^ (r + 1))
    (hrk : r ≤ k) (hmax : a1 ≤ 3 * 2 ^ (k - 1))
    (heq : E_seq (a1 + a2) = E_seq a1 + E_seq a2 + a2) :
    Xi k a1 + Xi k a2 + (a1 - a2) = Xi (k + 1) (a1 + a2) := by
  let u := a1 - 2 ^ r
  let w := a2 - 2 ^ r
  have ha1eq : a1 = 2 ^ r + u := by dsimp [u]; omega
  have ha2eq : a2 = 2 ^ r + w := by dsimp [w]; omega
  have hwle : w ≤ u := by dsimp [w, u]; omega
  have hult : u < 2 ^ r := by dsimp [u]; omega
  have hwlt : w < 2 ^ r := by dsimp [w]; omega
  have huw_le : u + w ≤ 2 ^ (r + 1) := by
    have hp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
    omega
  -- Common reduction of the slice equality.
  have hEa1 : E_seq a1 = E_seq (2 ^ r) + E_seq u + u := by
    rw [ha1eq]; exact E_two_pow_add' r u (by omega)
  have hEa2 : E_seq a2 = E_seq (2 ^ r) + E_seq w + w := by
    rw [ha2eq]; exact E_two_pow_add' r w (by omega)
  have hsum_eq : a1 + a2 = 2 ^ (r + 1) + (u + w) := by
    have hp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
    omega
  have hEsum : E_seq (a1 + a2) =
      E_seq (2 ^ (r + 1)) + E_seq (u + w) + (u + w) := by
    rw [hsum_eq]; exact E_two_pow_add' (r + 1) (u + w) huw_le
  have hEpow := E_two_pow_succ r
  have hred : E_seq (u + w) = E_seq u + E_seq w + w := by
    omega
  have hdiff : a1 - a2 = u - w := by omega
  by_cases hrlt : r < k
  · -- Both child slices and the parent lie in the binary band.
    have h1 := Xi_two_pow_add_zero (k := k) hrlt hult.le
    have h2 := Xi_two_pow_add_zero (k := k) hrlt hwlt.le
    have h3 := Xi_two_pow_add_zero (k := k + 1) (by omega) huw_le
    have hsubdiff : 2 ^ r + u - (2 ^ r + w) = u - w := by omega
    rw [hsum_eq, ha1eq, ha2eq, h1, h2, h3, hsubdiff, hred]
    have hnon1 := two_mul_E_seq_le_pow r u hult.le
    have hnon2 := two_mul_E_seq_le_pow r w hwlt.le
    -- arithmetic expansion of products
    have hring : (r + 1) * (u + w) =
        r * u + r * w + u + w := by ring
    rw [hring]
    omega
  · -- `r = k`: child slices are ternary/near-ternary, parent is ternary.
    have hrk_eq : r = k := by omega
    subst r
    -- convert the size cap to `u, w ≤ 2^(k-1)`
    have hu_le : u ≤ 2 ^ (k - 1) := by
      have hpow2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp
        ring
      dsimp [u] at hult ⊢
      have : a1 - 2 ^ k ≤ 3 * 2 ^ (k - 1) - 2 * 2 ^ (k - 1) := by omega
      omega
    have hw_le : w ≤ 2 ^ (k - 1) := by omega
    have huw_le2 : u + w ≤ 2 ^ k := by
      have hpow2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp
        ring
      omega
    have h1 := Xi_ternary_two_pow_add (k := k) hk hu_le
    have h2 := Xi_ternary_two_pow_add (k := k) hk hw_le
    have h3 := Xi_ternary_two_pow_add (k := k + 1) (by omega) (by simpa using huw_le2)
    have h3' : Xi (k + 1) (2 ^ (k + 1) + (u + w)) =
        k * (u + w) - 2 * E_seq (u + w) := by
      have := h3
      simpa using this
    have hsubdiff : 2 ^ k + u - (2 ^ k + w) = u - w := by omega
    rw [hsum_eq, ha1eq, ha2eq, h1, h2, h3', hsubdiff, hred]
    have hnon1 := two_mul_E_seq_le_pow (k - 1) u hu_le
    have hnon2 := two_mul_E_seq_le_pow (k - 1) w hw_le
    have hnon3 := two_mul_E_seq_le_pow k (u + w) huw_le2
    have hcoef : k * (u + w) =
        (k - 1) * u + (k - 1) * w + u + w := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp
      ring
    rw [hcoef]
    omega

end

end Arrangement
