import Arrangement.DefectCollisionHull
import Arrangement.EseqAttainmentResearch
import Arrangement.FractureGap
import Arrangement.FractureDefs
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


/-! ## Alphabet-restriction invariance and slice-induction helpers -/

lemma mdc_mem_restrictFinset_iff {m k : ℕ} (s : Fin (m + 1))
    (Q : Finset (ArrVertex (m + 1) k)) (hQ : ∀ q ∈ Q, Avoids s q)
    (q : ArrVertex m k) :
    q ∈ restrictFinset s Q hQ ↔ addWord s q ∈ Q := by
  unfold restrictFinset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, -, rfl⟩
    have h := addWord_removeWord s x.1 (hQ x.1 x.2)
    rw [h]
    exact x.2
  · intro h
    exact ⟨⟨addWord s q, h⟩, Finset.mem_attach _ _, removeWord_addWord s q⟩

lemma mdc_removeWord_mem_restrictFinset {m k : ℕ} (s : Fin (m + 1))
    (Q : Finset (ArrVertex (m + 1) k)) (hQ : ∀ q ∈ Q, Avoids s q)
    {q : ArrVertex (m + 1) k} (hq : q ∈ Q) :
    removeWord s q (hQ q hq) ∈ restrictFinset s Q hQ := by
  unfold restrictFinset
  rw [Finset.mem_image]
  exact ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩

lemma mdc_unique_roots_restrictFinset {m k : ℕ} (s : Fin (m + 1))
    (Q : Finset (ArrVertex (m + 1) k)) (hQ : ∀ q ∈ Q, Avoids s q)
    (p : Fin k) :
    unique_roots p (restrictFinset s Q hQ) = unique_roots p Q := by
  unfold unique_roots
  set A := Q.image (fun v => drop_pos v p) with hA
  set B := (restrictFinset s Q hQ).image (fun v => drop_pos v p) with hB
  let φ : ({x : Fin k // x ≠ p} → Fin m) → ({x : Fin k // x ≠ p} → Fin (m + 1)) :=
    fun ρ q => addSym s (ρ q)
  have hφinj : Function.Injective φ := by
    intro ρ ρ' h
    funext q
    exact addSym_injective s (congrFun h q)
  have himg : B.image φ = A := by
    apply Finset.ext
    intro a
    constructor
    · intro ha
      rw [Finset.mem_image] at ha
      obtain ⟨ρ, hρB, rfl⟩ := ha
      rw [hB, Finset.mem_image] at hρB
      obtain ⟨v, hvR, rfl⟩ := hρB
      rw [hA, Finset.mem_image]
      have hvR' := hvR
      unfold restrictFinset at hvR'
      rw [Finset.mem_image] at hvR'
      obtain ⟨x, hx, rfl⟩ := hvR'
      refine ⟨x.1, x.2, ?_⟩
      funext q
      simp only [φ, drop_pos]
      have hxavoid : Avoids s x.1 := hQ x.1 x.2
      change x.1.1 q = addSym s ((removeWord s x.1 hxavoid).1 q)
      exact (addSym_removeSym s (x.1.1 q) (hxavoid q)).symm
    · intro ha
      rw [hA, Finset.mem_image] at ha
      obtain ⟨q0, hq0Q, rfl⟩ := ha
      have hq0avoid : Avoids s q0 := hQ q0 hq0Q
      let q1 := removeWord s q0 hq0avoid
      have hq1R : q1 ∈ restrictFinset s Q hQ :=
        mdc_removeWord_mem_restrictFinset s Q hQ hq0Q
      refine Finset.mem_image.mpr ⟨drop_pos q1 p, ?_, ?_⟩
      · rw [hB, Finset.mem_image]
        exact ⟨q1, hq1R, rfl⟩
      · funext q
        simp only [φ, drop_pos]
        change addSym s ((removeWord s q0 hq0avoid).1 q) = q0.1 q
        exact addSym_removeSym s (q0.1 q) (hq0avoid q)
  have hcard := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ hφinj] at hcard
  exact hcard

lemma mdc_sum_unique_roots_restrictFinset {m k : ℕ} (s : Fin (m + 1))
    (Q : Finset (ArrVertex (m + 1) k)) (hQ : ∀ q ∈ Q, Avoids s q) :
    sum_unique_roots (restrictFinset s Q hQ) = sum_unique_roots Q := by
  rw [sum_unique_roots_eq_sum, sum_unique_roots_eq_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact mdc_unique_roots_restrictFinset s Q hQ p

lemma mdc_defect_restrictFinset {m k : ℕ} (s : Fin (m + 1))
    (Q : Finset (ArrVertex (m + 1) k)) (hQ : ∀ q ∈ Q, Avoids s q) :
    Claims.PaperLevel.defect (restrictFinset s Q hQ) =
      Claims.PaperLevel.defect Q := by
  unfold Claims.PaperLevel.defect
  rw [card_restrictFinset, mdc_sum_unique_roots_restrictFinset]

lemma mdc_cross_collisions_empty {n k : ℕ} :
    cross_collisions (∅ : Finset (ArrVertex n k)) = 0 := by
  rw [cross_collisions_eq_sum]
  apply Finset.sum_eq_zero
  intro w _
  have hm : mult (∅ : Finset (ArrVertex n k)) w = 0 := by
    unfold mult
    have : (Finset.univ.filter (fun p : Fin k =>
        w ∈ coord_boundary (∅ : Finset (ArrVertex n k)) p)) = ∅ := by
      ext p
      simp [coord_boundary]
    rw [this]
    simp
  omega

lemma mdc_sliceBoundary_empty {n k : ℕ} (s : Fin n) :
    sliceBoundary s (∅ : Finset (ArrVertex n k)) = ∅ := by
  ext w
  simp [sliceBoundary]

lemma mdc_restrictFinset_empty {m k : ℕ} (s : Fin (m + 1)) :
    restrictFinset s (∅ : Finset (ArrVertex (m + 1) k))
      (fun _ h => absurd h (Finset.notMem_empty _)) = ∅ := by
  ext q
  rw [mdc_mem_restrictFinset_iff]
  simp

lemma mdc_sliceBoundary_inter_self_empty {n k : ℕ} (s : Fin n)
    (Q : Finset (ArrVertex n k)) :
    sliceBoundary s Q ∩ Q = ∅ := by
  ext w
  simp only [Finset.mem_inter, sliceBoundary, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  tauto

lemma mdc_card_sliceBoundary_inter_le_sdiff {n k : ℕ} (s : Fin n)
    (Q P : Finset (ArrVertex n k)) :
    (sliceBoundary s Q ∩ P).card ≤ (P \ Q).card := by
  apply Finset.card_le_card
  intro w hw
  rw [Finset.mem_inter] at hw
  have hwB := hw.1
  rw [mem_sliceBoundary_iff] at hwB
  exact Finset.mem_sdiff.mpr ⟨hw.2, hwB.2.1⟩

lemma mdc_card_sliceBoundary_inter_self_zero {n k : ℕ} (s : Fin n)
    (Q : Finset (ArrVertex n k)) :
    (sliceBoundary s Q ∩ Q).card = 0 := by
  rw [mdc_sliceBoundary_inter_self_empty]
  simp

private lemma mdc_perm_sum {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  have hf := h.foldr_eq (f := fun a b : ℕ => a + b) (b := 0)
  simpa [List.sum] using hf

private lemma mdc_perm_max {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    l₁.foldr max 0 = l₂.foldr max 0 := h.foldr_eq (f := max) (b := 0)

/-- Equality in the multi-slice bound allows at most three positive slices. -/
lemma mdc_list_length_le_three {l : List ℕ}
    (hpos : ∀ a ∈ l, 0 < a)
    (heq : E_seq l.sum + l.foldr max 0 =
      (l.map E_seq).sum + l.sum) :
    l.length ≤ 3 := by
  classical
  let le : ℕ → ℕ → Bool := fun a b => decide (a ≤ b)
  let m := l.mergeSort le
  have hperm : m.Perm l := List.mergeSort_perm l le
  have hpw : List.Pairwise (fun a b => le a b = true) m :=
    List.pairwise_mergeSort (le := le)
      (by intro a b c h1 h2; simp [le] at h1 h2 ⊢; omega)
      (by intro a b; simp [le]; omega) l
  have hmpos : ∀ a ∈ m, 0 < a := fun a ha => hpos a (hperm.mem_iff.mp ha)
  have hms : m.sum = l.sum := mdc_perm_sum hperm
  have hmmax : m.foldr max 0 = l.foldr max 0 := mdc_perm_max hperm
  have hmeq : E_seq m.sum + m.foldr max 0 =
      (m.map E_seq).sum + m.sum := by
    rw [hms, hmmax, mdc_perm_sum (hperm.map E_seq)]
    exact heq
  have hmlen : m.length = l.length := hperm.length_eq
  by_contra hnot
  have hge : 4 ≤ m.length := by omega
  match m, hge with
  | a :: b :: c :: d :: rest, _ =>
    have hab : a ≤ b := by
      have := (List.pairwise_cons.mp hpw).1 b (by simp)
      simpa [le] using this
    have hpw_tail := (List.pairwise_cons.mp hpw).2
    have hbrest_all := (List.pairwise_cons.mp hpw_tail).1
    have hb_all : ∀ x ∈ (c :: d :: rest), b ≤ x := by
      intro x hx
      have := hbrest_all x (by simp [hx])
      simpa [le] using this
    have hfold4 : (a :: b :: c :: d :: rest).foldr max 0 =
        (b :: c :: d :: rest).foldr max 0 := by
      simp only [List.foldr]
      exact max_eq_right (le_trans hab (le_max_left _ _))
    have heq4 : E_seq (a + (b :: c :: d :: rest).sum) +
        (b :: c :: d :: rest).foldr max 0 =
        E_seq a + ((b :: c :: d :: rest).map E_seq).sum +
          (a + (b :: c :: d :: rest).sum) := by
      have h' := hmeq
      rw [hfold4] at h'
      simpa using h'
    exact no_four_slices a b (c :: d :: rest) (hmpos a (by simp)) hab hb_all
      (by simp) heq4

lemma mdc_posSliceSizes_length_le_three {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1)))
    (heq : E_seq (posSliceSizes S).sum + (posSliceSizes S).foldr max 0 =
      ((posSliceSizes S).map E_seq).sum + (posSliceSizes S).sum) :
    (posSliceSizes S).length ≤ 3 :=
  mdc_list_length_le_three (posSliceSizes_pos S) heq

/-- From equality on a sorted three-entry list, the two largest entries are
equal powers of two and the third is at most them. -/
lemma mdc_sorted_three_shape {l : List ℕ} (hpos : ∀ a ∈ l, 0 < a)
    (hlen : l.length = 3)
    (heq : E_seq l.sum + l.foldr max 0 =
      (l.map E_seq).sum + l.sum) :
    ∃ x y : ℕ, x ≤ y ∧ y = 2 ^ (y.log2) ∧
      l.Perm [x, y, y] := by
  classical
  let le : ℕ → ℕ → Bool := fun a b => decide (a ≤ b)
  let m := l.mergeSort le
  have hperm : m.Perm l := List.mergeSort_perm l le
  have hpw : List.Pairwise (fun a b => le a b = true) m :=
    List.pairwise_mergeSort (le := le)
      (by intro a b c h1 h2; simp [le] at h1 h2 ⊢; omega)
      (by intro a b; simp [le]; omega) l
  have hmpos : ∀ a ∈ m, 0 < a := fun a ha => hpos a (hperm.mem_iff.mp ha)
  have hmlen : m.length = 3 := by rw [hperm.length_eq]; exact hlen
  have hms : m.sum = l.sum := mdc_perm_sum hperm
  have hmmax : m.foldr max 0 = l.foldr max 0 := mdc_perm_max hperm
  have hmeq : E_seq m.sum + m.foldr max 0 =
      (m.map E_seq).sum + m.sum := by
    rw [hms, hmmax, mdc_perm_sum (hperm.map E_seq)]
    exact heq
  match m, hmlen with
  | [x, y, z], _ =>
    have hxy : x ≤ y := by
      have := (List.pairwise_cons.mp hpw).1 y (by simp)
      simpa [le] using this
    have hpw_yz := (List.pairwise_cons.mp hpw).2
    have hyz : y ≤ z := by
      have := (List.pairwise_cons.mp hpw_yz).1 z (by simp)
      simpa [le] using this
    have hmax : (x :: y :: [z]).foldr max 0 = z := by
      simp only [List.foldr]
      rw [max_eq_left (Nat.zero_le z), max_eq_right hyz,
        max_eq_right (le_trans hxy hyz)]
    have heq3 : E_seq (x + y + z) + z =
        E_seq x + E_seq y + E_seq z + (x + y + z) := by
      have h' := hmeq
      rw [hmax] at h'
      simpa [add_assoc] using h'
    obtain ⟨j, hjpos, hy, hz⟩ :=
      three_slice_equality_shape (hmpos x (by simp)) hxy hyz heq3
    refine ⟨x, y, hxy, ?_, ?_⟩
    · rw [hy, Nat.log2_two_pow]
    · have hzEq : z = y := by rw [hz, hy]
      rw [hzEq] at hperm
      exact hperm.symm

lemma mdc_posSliceSizes_eq_three_shape {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1)))
    (heq : E_seq (posSliceSizes S).sum + (posSliceSizes S).foldr max 0 =
      ((posSliceSizes S).map E_seq).sum + (posSliceSizes S).sum)
    (hlen : (posSliceSizes S).length = 3) :
    ∃ x y : ℕ, x ≤ y ∧ y = 2 ^ y.log2 ∧
      (posSliceSizes S).Perm [x, y, y] :=
  mdc_sorted_three_shape (posSliceSizes_pos S) hlen heq

lemma mdc_slice_recurrence_sum_subset {m k : ℕ}
    (S : Finset (ArrVertex (m + 1) (k + 1)))
    (T : Finset (Fin (m + 1)))
    (hzero : ∀ s, s ∉ T → sliceAt S s = ∅) :
    cross_collisions S =
      (∑ s ∈ T, cross_collisions (restrictFinset s (sliceAt S s)
        (fun _ hx => sliceAt_avoids S s hx))) +
      (∑ s ∈ T, (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) := by
  rw [cross_collisions_slice_recurrence]
  have hsumX : (∑ s : Fin (m + 1), cross_collisions
      (restrictFinset s (sliceAt S s) (fun _ hx => sliceAt_avoids S s hx))) =
      ∑ s ∈ T, cross_collisions (restrictFinset s (sliceAt S s)
        (fun _ hx => sliceAt_avoids S s hx)) := by
    refine (Finset.sum_subset (s₁ := T) (s₂ := Finset.univ)
      (fun x _ => Finset.mem_univ x) ?_).symm
    intro s _ hsT
    have hz : sliceAt S s = ∅ := hzero s hsT
    have hR : restrictFinset s (sliceAt S s)
        (fun _ hx => sliceAt_avoids S s hx) = ∅ := by
      ext q
      rw [mdc_mem_restrictFinset_iff]
      rw [hz]
      simp
    rw [hR, mdc_cross_collisions_empty]
  have hsumB : (∑ s : Fin (m + 1),
      (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) =
      ∑ s ∈ T, (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card := by
    refine (Finset.sum_subset (s₁ := T) (s₂ := Finset.univ)
      (fun x _ => Finset.mem_univ x) ?_).symm
    intro s _ hsT
    have hz : sliceAt S s = ∅ := hzero s hsT
    rw [hz, mdc_sliceBoundary_empty]
    simp
  rw [hsumX, hsumB]

lemma mdc_sum_card_sliceAt_subset {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1))) (T : Finset (Fin n))
    (hzero : ∀ s, s ∉ T → sliceAt S s = ∅) :
    ∑ s ∈ T, (sliceAt S s).card = S.card := by
  rw [← sum_card_sliceAt S]
  refine Finset.sum_subset (s₁ := T) (s₂ := Finset.univ)
    (fun x _ => Finset.mem_univ x) ?_
  intro s _ hsT
  rw [hzero s hsT]
  rfl

lemma mdc_sum_E_sliceAt_subset {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1))) (T : Finset (Fin n))
    (hzero : ∀ s, s ∉ T → sliceAt S s = ∅) :
    ∑ s ∈ T, E_seq (sliceAt S s).card = ∑ s : Fin n, E_seq (sliceAt S s).card := by
  refine Finset.sum_subset (s₁ := T) (s₂ := Finset.univ)
    (fun x _ => Finset.mem_univ x) ?_
  intro s _ hsT
  rw [hzero s hsT]
  rfl

lemma mdc_maxSliceSize_eq_of_subset {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1))) (T : Finset (Fin n))
    (hzero : ∀ s, s ∉ T → sliceAt S s = ∅) (smax : Fin n) (_hsmax : smax ∈ T)
    (hmax : ∀ s ∈ T, (sliceAt S s).card ≤ (sliceAt S smax).card) :
    maxSliceSize S = (sliceAt S smax).card := by
  apply le_antisymm
  · apply foldr_max_le_of_forall
    intro a ha
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp ha
    by_cases hs : s ∈ T
    · exact hmax s hs
    · rw [hzero s hs]
      simp
  · exact slice_card_le_max S smax

lemma mdc_three_nat_sort {α : Type*} (sA sB sC : α) (f : α → ℕ) :
    ∃ x y z : α, [x, y, z].Perm [sA, sB, sC] ∧ f x ≤ f y ∧ f y ≤ f z := by
  classical
  let le : α → α → Bool := fun a b => decide (f a ≤ f b)
  let m := ([sA, sB, sC] : List α).mergeSort le
  have hperm : m.Perm [sA, sB, sC] := List.mergeSort_perm _ _
  have hpw : List.Pairwise (fun a b => le a b = true) m :=
    List.pairwise_mergeSort (le := le)
      (by intro a b c h1 h2; simp [le] at h1 h2 ⊢; omega)
      (by intro a b; simp [le]; omega) [sA, sB, sC]
  have hlen : m.length = 3 := by
    rw [hperm.length_eq]
    rfl
  match m, hlen with
  | [x, y, z], _ =>
    have hxy : f x ≤ f y := by
      have := (List.pairwise_cons.mp hpw).1 y (by simp)
      simpa [le] using this
    have hyz : f y ≤ f z := by
      have hpw2 := (List.pairwise_cons.mp hpw).2
      have := (List.pairwise_cons.mp hpw2).1 z (by simp)
      simpa [le] using this
    exact ⟨x, y, z, hperm, hxy, hyz⟩

lemma mdc_list_perm_map {α β : Type*} (f : α → β) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : (l₁.map f).Perm (l₂.map f) := h.map f

/-- **Slice induction for the two-band top collision bound**, assuming the
structural box-fiber bound.  For every `1 ≤ K` and every `R`-set `S ⊆ A(n,K)`
attaining maximal defect `E_seq R`, `cross_collisions S ≤ Xi K R`. -/
theorem cross_collisions_le_Xi_of_box_fiber
    (hboxfiber : ∀ {m k r b : ℕ} (s : Fin (m + 1))
      {P Q : Finset (ArrVertex (m + 1) k)}
      (_hQP : Q ⊆ P) (hQavoid : ∀ w ∈ Q, Avoids s w)
      (_hBox : Claims.PaperLevel.IsBox r P) (_hPcard : P.card = 2 ^ r)
      (_hQcard : Q.card = b) (_hQdef : Claims.PaperLevel.defect Q = E_seq b),
      cross_collisions (restrictFinset s Q hQavoid) +
        (sliceBoundary s Q ∩ P).card ≤ r * b - 2 * E_seq b) :
    ∀ (K : ℕ), 1 ≤ K →
      ∀ {n R : ℕ} (S : Finset (ArrVertex n K)),
        S.card = R → Claims.PaperLevel.defect S = E_seq R →
        cross_collisions S ≤ Xi K R := by
  intro K
  induction K with
  | zero => intro hK; omega
  | succ k ih =>
    intro hK n R S hcard hdef
    by_cases hk0 : k = 0
    · subst k
      have hdef' : R * 1 - sum_unique_roots S = E_seq R := by
        unfold Claims.PaperLevel.defect at hdef
        rw [hcard] at hdef
        exact hdef
      have hRbound := defect_eq_E_seq_le_three_two_pow (n := n) (k := 1)
        (R := R) (by omega) S hcard hdef'
      have hX0 : cross_collisions S = 0 := by
        rw [cross_collisions_eq_sum]
        apply Finset.sum_eq_zero
        intro w _
        have hmle : mult S w ≤ 1 := by
          unfold mult
          calc (Finset.univ.filter (fun p : Fin 1 => w ∈ coord_boundary S p)).card
              ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_filter_le _ _
            _ = 1 := by simp
        omega
      have hRle : R ≤ 3 := by simpa using hRbound
      have hXi0 : Xi 1 R = 0 := by
        interval_cases R <;>
          simp [Xi, C_constant, E_seq, sum_bit_length, popcount, bit_length,
            show Nat.size 1 = 1 by decide, show Nat.size 2 = 2 by decide]
      rw [hX0, hXi0]
    · have hk1 : 1 ≤ k := by omega
      cases n with
      | zero =>
        have hS : S = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro v _
          exact Fin.elim0 (v.1 ⟨0, by omega⟩)
        rw [hS, mdc_cross_collisions_empty]
        exact Nat.zero_le _
      | succ m =>
        by_cases hR0 : R = 0
        · have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [hS, mdc_cross_collisions_empty]
          exact Nat.zero_le _
        · have hRpos : 1 ≤ R := by omega
          have hzero : E_seq S.card = Claims.PaperLevel.defect S := by
            rw [hcard, hdef]
          obtain ⟨_, hpart, hslice⟩ := zero_deficit_slice_decomposition S hzero
          have hMle : maxSliceSize S ≤ S.card :=
            (maxSliceSize_le_pool S).trans (card_pool_le S)
          let l := posSliceSizes S
          have hl_sum : l.sum = S.card := posSliceSizes_sum S
          have heql : E_seq l.sum + l.foldr max 0 =
              (l.map E_seq).sum + l.sum := by
            dsimp [l]
            rw [posSliceSizes_sum S, posSliceSizes_max S, posSliceSizes_E S]
            omega
          have hlenle : l.length ≤ 3 :=
            mdc_list_length_le_three (posSliceSizes_pos S) heql
          have hlpos : 0 < l.length := by
            by_contra hnot
            have hlen0 : l.length = 0 := by omega
            have hnil : l = [] := List.eq_nil_of_length_eq_zero hlen0
            have : l.sum = 0 := by rw [hnil]; simp
            rw [hl_sum, hcard] at this
            omega
          have hlen_cases : l.length = 1 ∨ l.length = 2 ∨ l.length = 3 := by omega
          have hlenSS : l.length = (Finset.univ.filter
              (fun s : Fin (m + 1) => 0 < (sliceAt S s).card)).card :=
            length_posSliceSizes S
          rcases hlen_cases with hlen1 | hlen2 | hlen3
          · -- one positive slice
            have hcardSS : (Finset.univ.filter
                (fun s : Fin (m + 1) => 0 < (sliceAt S s).card)).card = 1 := by
              omega
            obtain ⟨s1, hSS⟩ := Finset.card_eq_one.mp hcardSS
            have hzero_other : ∀ s, s ≠ s1 → sliceAt S s = ∅ := by
              intro s hs
              have hnot : s ∉ (Finset.univ.filter
                  (fun t : Fin (m + 1) => 0 < (sliceAt S t).card)) := by
                rw [hSS]; simp [hs]
              have hnotpos : ¬ 0 < (sliceAt S s).card := by simpa using hnot
              exact Finset.card_eq_zero.mp (by omega)
            have hTzero : ∀ s, s ∉ ({s1} : Finset (Fin (m + 1))) →
                sliceAt S s = ∅ := by
              intro s hs
              simp only [Finset.mem_singleton] at hs
              exact hzero_other s hs
            have hsumCard : (sliceAt S s1).card = R := by
              have h := mdc_sum_card_sliceAt_subset S ({s1} : Finset (Fin (m + 1))) hTzero
              rw [Finset.sum_singleton] at h
              rw [h, hcard]
            have hM1 : maxSliceSize S = (sliceAt S s1).card := by
              apply mdc_maxSliceSize_eq_of_subset S ({s1} : Finset (Fin (m + 1)))
                hTzero s1 (by simp)
              intro s hs
              rw [Finset.mem_singleton] at hs
              subst hs
              exact le_rfl
            have hQ1P : sliceAt S s1 = projectionPool S :=
              zero_deficit_largest_slice_eq_pool S hzero s1 hM1.symm
            have hB1 : (sliceBoundary s1 (sliceAt S s1) ∩ projectionPool S).card = 0 := by
              rw [← hQ1P]
              exact mdc_card_sliceBoundary_inter_self_zero s1 (sliceAt S s1)
            let Q1 := restrictFinset s1 (sliceAt S s1)
              (fun x hx => sliceAt_avoids S s1 hx)
            have hrec := mdc_slice_recurrence_sum_subset S ({s1} : Finset (Fin (m + 1))) hTzero
            rw [Finset.sum_singleton, Finset.sum_singleton] at hrec
            have hrec1 : cross_collisions S =
                cross_collisions Q1 +
                  (sliceBoundary s1 (sliceAt S s1) ∩ projectionPool S).card := by
              simpa [Q1] using hrec
            have hQ1card : Q1.card = R := by
              dsimp [Q1]
              rw [card_restrictFinset, hsumCard]
            have hQ1def : Claims.PaperLevel.defect Q1 = E_seq R := by
              dsimp [Q1]
              rw [mdc_defect_restrictFinset, ← hslice s1, hsumCard]
            have hXQ1 : cross_collisions Q1 ≤ Xi k R :=
              ih hk1 Q1 hQ1card hQ1def
            have hRb : R ≤ 3 * 2 ^ (k - 1) := by
              have hraw := hQ1def
              unfold Claims.PaperLevel.defect at hraw
              rw [hQ1card] at hraw
              exact defect_eq_E_seq_le_three_two_pow hk1 Q1 hQ1card hraw
            calc cross_collisions S = cross_collisions Q1 := by
                  rw [hrec1, hB1, Nat.add_zero]
              _ ≤ Xi k R := hXQ1
              _ ≤ Xi (k + 1) R := Xi_le_succ hk1 hRpos hRb
          · -- two positive slices
            have hcardSS : (Finset.univ.filter
                (fun s : Fin (m + 1) => 0 < (sliceAt S s).card)).card = 2 := by
              omega
            obtain ⟨sA, sB, hsAB, hSS⟩ := Finset.card_eq_two.mp hcardSS
            have hposA : 0 < (sliceAt S sA).card := by
              have hmem : sA ∈ (Finset.univ.filter
                  (fun s : Fin (m + 1) => 0 < (sliceAt S s).card)) := by
                rw [hSS]; simp
              simpa using hmem
            have hposB : 0 < (sliceAt S sB).card := by
              have hmem : sB ∈ (Finset.univ.filter
                  (fun s : Fin (m + 1) => 0 < (sliceAt S s).card)) := by
                rw [hSS]; simp
              simpa using hmem
            have hzero_other : ∀ s, s ≠ sA → s ≠ sB → sliceAt S s = ∅ := by
              intro s hsA hsB
              have hnot : s ∉ (Finset.univ.filter
                  (fun t : Fin (m + 1) => 0 < (sliceAt S t).card)) := by
                rw [hSS]; simp [hsA, hsB]
              have hnotpos : ¬ 0 < (sliceAt S s).card := by simpa using hnot
              exact Finset.card_eq_zero.mp (by omega)
            have hordered : ∃ s1 s2 : Fin (m + 1), s1 ≠ s2 ∧
                (∀ s, s ≠ s1 → s ≠ s2 → sliceAt S s = ∅) ∧
                0 < (sliceAt S s2).card ∧
                (sliceAt S s2).card ≤ (sliceAt S s1).card := by
              by_cases hle : (sliceAt S sB).card ≤ (sliceAt S sA).card
              · refine ⟨sA, sB, hsAB, ?_, hposB, hle⟩
                intro s hsA hsB; exact hzero_other s hsA hsB
              · have hle' : (sliceAt S sA).card ≤ (sliceAt S sB).card := by omega
                refine ⟨sB, sA, hsAB.symm, ?_, hposA, hle'⟩
                intro s hsB hsA; exact hzero_other s hsA hsB
            obtain ⟨s1, s2, hs12, hzero2, hpos2, hle12⟩ := hordered
            let a1 := (sliceAt S s1).card
            let a2 := (sliceAt S s2).card
            have ha2pos : 1 ≤ a2 := by dsimp [a2]; omega
            have ha1pos : 0 < a1 := by
              have : 0 < a2 := ha2pos
              dsimp [a1]; omega
            have hzero_pair : ∀ s, s ∉ ({s1, s2} : Finset (Fin (m + 1))) →
                sliceAt S s = ∅ := by
              intro s hs
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
              exact hzero2 s hs.1 hs.2
            have hsum12 : a1 + a2 = R := by
              have h := mdc_sum_card_sliceAt_subset S ({s1, s2} : Finset (Fin (m + 1)))
                hzero_pair
              rw [Finset.sum_pair hs12] at h
              dsimp [a1, a2]
              rw [h, hcard]
            have hE12 : E_seq a1 + E_seq a2 =
                ∑ s : Fin (m + 1), E_seq (sliceAt S s).card := by
              have h := mdc_sum_E_sliceAt_subset S ({s1, s2} : Finset (Fin (m + 1)))
                hzero_pair
              rw [Finset.sum_pair hs12] at h
              dsimp [a1, a2]
              exact h
            have hM1 : maxSliceSize S = a1 := by
              have hmaxpred : ∀ s ∈ ({s1, s2} : Finset (Fin (m + 1))),
                  (sliceAt S s).card ≤ (sliceAt S s1).card := by
                intro s hs
                simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                rcases hs with rfl | rfl
                · exact le_rfl
                · exact hle12
              dsimp [a1]
              exact mdc_maxSliceSize_eq_of_subset S ({s1, s2} : Finset (Fin (m + 1)))
                hzero_pair s1 (by simp) hmaxpred
            have heq12 : E_seq (a1 + a2) = E_seq a1 + E_seq a2 + a2 := by
              have hp := hpart
              rw [hM1, hcard, ← hsum12] at hp
              rw [← hE12, show a1 + a2 - a1 = a2 by omega] at hp
              omega
            have hQ1P : sliceAt S s1 = projectionPool S := by
              apply zero_deficit_largest_slice_eq_pool S hzero s1
              exact hM1.symm
            have hB1 : (sliceBoundary s1 (sliceAt S s1) ∩ projectionPool S).card = 0 := by
              rw [← hQ1P]
              exact mdc_card_sliceBoundary_inter_self_zero s1 (sliceAt S s1)
            let Q1 := restrictFinset s1 (sliceAt S s1)
              (fun x hx => sliceAt_avoids S s1 hx)
            let Q2 := restrictFinset s2 (sliceAt S s2)
              (fun x hx => sliceAt_avoids S s2 hx)
            have hQ1card : Q1.card = a1 := by
              dsimp [Q1]; rw [card_restrictFinset]
            have hQ1def : Claims.PaperLevel.defect Q1 = E_seq a1 := by
              dsimp [Q1]
              rw [mdc_defect_restrictFinset]
              exact (hslice s1).symm
            have hQ2card : Q2.card = a2 := by
              dsimp [Q2]; rw [card_restrictFinset]
            have hQ2def : Claims.PaperLevel.defect Q2 = E_seq a2 := by
              dsimp [Q2]
              rw [mdc_defect_restrictFinset]
              exact (hslice s2).symm
            have hX1 : cross_collisions Q1 ≤ Xi k a1 :=
              ih hk1 Q1 hQ1card hQ1def
            have hX2 : cross_collisions Q2 ≤ Xi k a2 :=
              ih hk1 Q2 hQ2card hQ2def
            have hrec := mdc_slice_recurrence_sum_subset S
              ({s1, s2} : Finset (Fin (m + 1))) hzero_pair
            rw [Finset.sum_pair hs12, Finset.sum_pair hs12] at hrec
            have hrec2 : cross_collisions S =
                cross_collisions Q1 + cross_collisions Q2 +
                  (sliceBoundary s1 (sliceAt S s1) ∩ projectionPool S).card +
                  (sliceBoundary s2 (sliceAt S s2) ∩ projectionPool S).card := by
              dsimp only [Q1, Q2]
              omega
            have ha1bound : a1 ≤ 3 * 2 ^ (k - 1) := by
              have hdefS1 : Claims.PaperLevel.defect (sliceAt S s1) = E_seq a1 :=
                (hslice s1).symm
              have hraw := hdefS1
              unfold Claims.PaperLevel.defect at hraw
              exact defect_eq_E_seq_le_three_two_pow hk1 (sliceAt S s1) rfl hraw
            let r := a1.log2
            have hlog : 2 ^ r ≤ a1 ∧ a1 < 2 ^ (r + 1) :=
              (Nat.log2_eq_iff (by omega : a1 ≠ 0)).mp rfl
            have hdich := two_slice_zero_deficit_dichotomy (a1 := a1) (a2 := a2)
              (r := r) ha2pos hle12 hlog.1 hlog.2 heq12
            rcases hdich with ha1pow | ha2lo
            · -- largest slice is a power of two: box-fiber bound
              have hcardS1 : (sliceAt S s1).card = 2 ^ r := ha1pow
              have hdefS1pow : Claims.PaperLevel.defect (sliceAt S s1) =
                  E_seq (2 ^ r) := by
                rw [← hslice s1]
                exact congrArg E_seq ha1pow
              have hboxS1 : Claims.PaperLevel.IsBox r (sliceAt S s1) :=
                ((power_of_two_fracture_gap (m + 1) k r (sliceAt S s1)
                  hcardS1).1).mp hdefS1pow
              have hboxP : Claims.PaperLevel.IsBox r (projectionPool S) := by
                rw [← hQ1P]; exact hboxS1
              have hPcard : (projectionPool S).card = 2 ^ r := by
                rw [← hQ1P]; exact hcardS1
              have hboxb := hboxfiber (m := m) (k := k) (r := r) (b := a2) s2
                (sliceAt_subset_pool S s2)
                (fun w hw => sliceAt_avoids S s2 hw)
                hboxP hPcard rfl (hslice s2).symm
              have hQ1powcard : Q1.card = 2 ^ r := by
                rw [hQ1card, ha1pow]
              have hQ1powdef : Claims.PaperLevel.defect Q1 = E_seq (2 ^ r) := by
                rw [hQ1def, ha1pow]
              have hboxQ1 : Claims.PaperLevel.IsBox r Q1 :=
                ((power_of_two_fracture_gap m k r Q1 hQ1powcard).1).mp hQ1powdef
              have hXQ1zero : cross_collisions Q1 = 0 :=
                Claims.Conditional.IsBox.cross_collisions_eq_zero hboxQ1
              have hXSle : cross_collisions S ≤ r * a2 - 2 * E_seq a2 := by
                dsimp only [Q1, Q2] at hrec2 hXQ1zero hboxb
                rw [hrec2, hXQ1zero, hB1]
                omega
              have hrk : r < k + 1 := by
                have hp : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
                  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
                  simp
                  ring
                by_contra hnot
                have hle : k + 1 ≤ r := by omega
                have hpowle : 2 ^ (k + 1) ≤ 2 ^ r :=
                  Nat.pow_le_pow_right (by norm_num) hle
                have hpow2r : 2 ^ r = a1 := ha1pow.symm
                omega
              have ha2powle : a2 ≤ 2 ^ r := by
                rw [← ha1pow]; exact hle12
              have hXiR : Xi (k + 1) (a1 + a2) = r * a2 - 2 * E_seq a2 := by
                have h := Xi_two_pow_add_zero (k := k + 1) (r := r) hrk ha2powle
                rw [← ha1pow] at h
                exact h
              calc cross_collisions S ≤ r * a2 - 2 * E_seq a2 := hXSle
                _ = Xi (k + 1) (a1 + a2) := hXiR.symm
                _ = Xi (k + 1) R := by rw [hsum12]
            · -- both slices in the same top-bit band: budget identity
              have hrk : r ≤ k := by
                have hp : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
                  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
                  simp
                  ring
                by_contra hnot
                have hle : k + 1 ≤ r := by omega
                have hpowle : 2 ^ (k + 1) ≤ 2 ^ r :=
                  Nat.pow_le_pow_right (by norm_num) hle
                have ha1pow : 2 ^ r ≤ a1 := hlog.1
                omega
              have hPcard : (projectionPool S).card = a1 := by rw [← hQ1P]
              have hB2le : (sliceBoundary s2 (sliceAt S s2) ∩ projectionPool S).card
                  ≤ a1 - a2 := by
                have h1 := mdc_card_sliceBoundary_inter_le_sdiff s2
                  (sliceAt S s2) (projectionPool S)
                have h2 := Finset.card_sdiff_add_card_eq_card (sliceAt_subset_pool S s2)
                rw [hPcard] at h2
                have hQ2c : (sliceAt S s2).card = a2 := rfl
                rw [hQ2c] at h2
                omega
              have hXSle : cross_collisions S ≤ Xi k a1 + Xi k a2 + (a1 - a2) := by
                dsimp only [Q1, Q2] at hrec2 hX1 hX2
                rw [hrec2, hB1]
                omega
              have hXiEq := Xi_budget_same_band (k := k) (r := r) (a1 := a1) (a2 := a2)
                hk1 ha2pos hle12 ha2lo hlog.2 hrk ha1bound heq12
              calc cross_collisions S ≤ Xi k a1 + Xi k a2 + (a1 - a2) := hXSle
                _ = Xi (k + 1) (a1 + a2) := hXiEq
                _ = Xi (k + 1) R := by rw [hsum12]
          · -- three positive slices
            have hcardSS : (Finset.univ.filter
                (fun s : Fin (m + 1) => 0 < (sliceAt S s).card)).card = 3 := by
              omega
            obtain ⟨sA, sB, sC, hsAB, hsAC, hsBC, hSS⟩ :=
              Finset.card_eq_three.mp hcardSS
            have hposA : 0 < (sliceAt S sA).card := by
              have hmem : sA ∈ (Finset.univ.filter
                  (fun s : Fin (m + 1) => 0 < (sliceAt S s).card)) := by
                rw [hSS]; simp
              simpa using hmem
            have hposB : 0 < (sliceAt S sB).card := by
              have hmem : sB ∈ (Finset.univ.filter
                  (fun s : Fin (m + 1) => 0 < (sliceAt S s).card)) := by
                rw [hSS]; simp
              simpa using hmem
            have hposC : 0 < (sliceAt S sC).card := by
              have hmem : sC ∈ (Finset.univ.filter
                  (fun s : Fin (m + 1) => 0 < (sliceAt S s).card)) := by
                rw [hSS]; simp
              simpa using hmem
            have hzero_other : ∀ s, s ≠ sA → s ≠ sB → s ≠ sC →
                sliceAt S s = ∅ := by
              intro s hsA hsB hsC
              have hnot : s ∉ (Finset.univ.filter
                  (fun t : Fin (m + 1) => 0 < (sliceAt S t).card)) := by
                rw [hSS]; simp [hsA, hsB, hsC]
              have hnotpos : ¬ 0 < (sliceAt S s).card := by simpa using hnot
              exact Finset.card_eq_zero.mp (by omega)
            obtain ⟨s1, s2, s3, hperm123, h12le, h23le⟩ :=
              mdc_three_nat_sort sA sB sC (fun s => (sliceAt S s).card)
            have hnodupABC : [sA, sB, sC].Nodup := by
              simp [hsAB, hsAC, hsBC]
            have hnodup123 : [s1, s2, s3].Nodup :=
              (hperm123.nodup_iff).mpr hnodupABC
            have hs12 : s1 ≠ s2 := by
              intro h
              exact (List.nodup_cons.mp hnodup123).1 (by simp [h])
            have hs13 : s1 ≠ s3 := by
              intro h
              exact (List.nodup_cons.mp hnodup123).1 (by simp [h])
            have hs23 : s2 ≠ s3 := by
              intro h
              exact (List.nodup_cons.mp (List.nodup_cons.mp hnodup123).2).1 (by simp [h])
            have hzero_set : ∀ s, s ∉ ({s1, s2, s3} : Finset (Fin (m + 1))) →
                sliceAt S s = ∅ := by
              intro s hs
              have hsList : s ∉ [sA, sB, sC] := by
                intro h
                exact hs (by simpa using hperm123.mem_iff.mpr h)
              exact hzero_other s
                (by intro h; exact hsList (by simp [h]))
                (by intro h; exact hsList (by simp [h]))
                (by intro h; exact hsList (by simp [h]))
            let v1 := (sliceAt S s1).card
            let v2 := (sliceAt S s2).card
            let v3 := (sliceAt S s3).card
            have hposOrig : ∀ s, s ∈ [sA, sB, sC] →
                0 < (sliceAt S s).card := by
              intro s hs
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl | rfl <;> assumption
            have hv1pos : 0 < v1 :=
              hposOrig s1 (hperm123.mem_iff.mp (by simp))
            have hsum123 : v1 + (v2 + v3) = R := by
              have h := mdc_sum_card_sliceAt_subset S
                ({s1, s2, s3} : Finset (Fin (m + 1))) hzero_set
              rw [Finset.sum_insert (by simp [hs12, hs13]),
                Finset.sum_pair hs23] at h
              dsimp [v1, v2, v3]
              rw [h, hcard]
            have hE123 : E_seq v1 + (E_seq v2 + E_seq v3) =
                ∑ s : Fin (m + 1), E_seq (sliceAt S s).card := by
              have h := mdc_sum_E_sliceAt_subset S
                ({s1, s2, s3} : Finset (Fin (m + 1))) hzero_set
              rw [Finset.sum_insert (by simp [hs12, hs13]),
                Finset.sum_pair hs23] at h
              dsimp [v1, v2, v3]
              exact h
            have hM3 : maxSliceSize S = v3 := by
              have hmaxpred : ∀ s ∈ ({s1, s2, s3} : Finset (Fin (m + 1))),
                  (sliceAt S s).card ≤ (sliceAt S s3).card := by
                intro s hs
                simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                rcases hs with rfl | rfl | rfl
                · exact le_trans h12le h23le
                · exact h23le
                · exact le_rfl
              dsimp [v3]
              exact mdc_maxSliceSize_eq_of_subset S
                ({s1, s2, s3} : Finset (Fin (m + 1))) hzero_set s3 (by simp) hmaxpred
            have heqShape : E_seq (v1 + v2 + v3) + v3 =
                E_seq v1 + E_seq v2 + E_seq v3 + (v1 + v2 + v3) := by
              have hp := hpart
              rw [hM3, hcard, ← hsum123] at hp
              rw [← hE123] at hp
              have hsumAssoc : v1 + (v2 + v3) = v1 + v2 + v3 := by omega
              rw [hsumAssoc] at hp
              rw [show v1 + v2 + v3 - v3 = v1 + v2 by omega] at hp
              omega
            obtain ⟨j, hjpos, hv2eq, hv3eq⟩ :=
              three_slice_equality_shape hv1pos h12le h23le heqShape
            let r := j - 1
            have hv2pow : v2 = 2 ^ r := hv2eq
            have hv3pow : v3 = 2 ^ r := hv3eq
            have hMpow : maxSliceSize S = 2 ^ r := by
              rw [hM3, hv3pow]
            have hQ2P : sliceAt S s2 = projectionPool S := by
              apply zero_deficit_largest_slice_eq_pool S hzero s2
              rw [hMpow]
              exact hv2pow
            have hQ3P : sliceAt S s3 = projectionPool S := by
              apply zero_deficit_largest_slice_eq_pool S hzero s3
              rw [hMpow]
              exact hv3pow
            have hB2 : (sliceBoundary s2 (sliceAt S s2) ∩ projectionPool S).card = 0 := by
              rw [hQ2P]
              exact mdc_card_sliceBoundary_inter_self_zero s2 (projectionPool S)
            have hB3 : (sliceBoundary s3 (sliceAt S s3) ∩ projectionPool S).card = 0 := by
              rw [hQ3P]
              exact mdc_card_sliceBoundary_inter_self_zero s3 (projectionPool S)
            have hdefQ3pow : Claims.PaperLevel.defect (sliceAt S s3) =
                E_seq (2 ^ r) := by
              rw [← hslice s3]
              exact congrArg E_seq hv3pow
            have hboxQ3 : Claims.PaperLevel.IsBox r (sliceAt S s3) :=
              ((power_of_two_fracture_gap (m + 1) k r (sliceAt S s3)
                hv3pow).1).mp hdefQ3pow
            have hboxP : Claims.PaperLevel.IsBox r (projectionPool S) := by
              rw [← hQ3P]; exact hboxQ3
            have hPcard : (projectionPool S).card = 2 ^ r := by
              rw [← hQ3P]; exact hv3pow
            have hboxb := hboxfiber (m := m) (k := k) (r := r) (b := v1) s1
              (sliceAt_subset_pool S s1)
              (fun w hw => sliceAt_avoids S s1 hw)
              hboxP hPcard rfl (hslice s1).symm
            let Q1 := restrictFinset s1 (sliceAt S s1)
              (fun x hx => sliceAt_avoids S s1 hx)
            let Q2 := restrictFinset s2 (sliceAt S s2)
              (fun x hx => sliceAt_avoids S s2 hx)
            let Q3 := restrictFinset s3 (sliceAt S s3)
              (fun x hx => sliceAt_avoids S s3 hx)
            have hQ2cardR : Q2.card = 2 ^ r := by
              dsimp [Q2]; rw [card_restrictFinset]; exact hv2pow
            have hQ2defR : Claims.PaperLevel.defect Q2 = E_seq (2 ^ r) := by
              dsimp [Q2]
              rw [mdc_defect_restrictFinset]
              rw [← hslice s2]
              exact congrArg E_seq hv2pow
            have hboxQ2 : Claims.PaperLevel.IsBox r Q2 :=
              ((power_of_two_fracture_gap m k r Q2 hQ2cardR).1).mp hQ2defR
            have hXQ2zero : cross_collisions Q2 = 0 :=
              Claims.Conditional.IsBox.cross_collisions_eq_zero hboxQ2
            have hQ3cardR : Q3.card = 2 ^ r := by
              dsimp [Q3]; rw [card_restrictFinset]; exact hv3pow
            have hQ3defR : Claims.PaperLevel.defect Q3 = E_seq (2 ^ r) := by
              dsimp [Q3]
              rw [mdc_defect_restrictFinset]
              rw [← hslice s3]
              exact congrArg E_seq hv3pow
            have hboxQ3' : Claims.PaperLevel.IsBox r Q3 :=
              ((power_of_two_fracture_gap m k r Q3 hQ3cardR).1).mp hQ3defR
            have hXQ3zero : cross_collisions Q3 = 0 :=
              Claims.Conditional.IsBox.cross_collisions_eq_zero hboxQ3'
            have hrec := mdc_slice_recurrence_sum_subset S
              ({s1, s2, s3} : Finset (Fin (m + 1))) hzero_set
            have hrec3 : cross_collisions S =
                cross_collisions Q1 + cross_collisions Q2 + cross_collisions Q3 +
                  (sliceBoundary s1 (sliceAt S s1) ∩ projectionPool S).card +
                  (sliceBoundary s2 (sliceAt S s2) ∩ projectionPool S).card +
                  (sliceBoundary s3 (sliceAt S s3) ∩ projectionPool S).card := by
              rw [Finset.sum_insert (by simp [hs12, hs13]),
                Finset.sum_pair hs23] at hrec
              rw [Finset.sum_insert (by simp [hs12, hs13]),
                Finset.sum_pair hs23] at hrec
              dsimp only [Q1, Q2, Q3]
              omega
            have hXSle : cross_collisions S ≤ r * v1 - 2 * E_seq v1 := by
              dsimp only [Q1, Q2, Q3] at hrec3 hXQ2zero hXQ3zero hboxb
              rw [hrec3, hXQ2zero, hXQ3zero, hB2, hB3]
              omega
            have hv3bound : v3 ≤ 3 * 2 ^ (k - 1) := by
              have hdefS3 : Claims.PaperLevel.defect (sliceAt S s3) = E_seq v3 :=
                (hslice s3).symm
              have hraw := hdefS3
              unfold Claims.PaperLevel.defect at hraw
              exact defect_eq_E_seq_le_three_two_pow hk1 (sliceAt S s3) rfl hraw
            have hrk : r ≤ k := by
              have hp : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
                obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
                simp
                ring
              by_contra hnot
              have hle : k + 1 ≤ r := by omega
              have hpowle : 2 ^ (k + 1) ≤ 2 ^ r :=
                Nat.pow_le_pow_right (by norm_num) hle
              have hv3pow' : v3 = 2 ^ r := hv3pow
              omega
            have hv1le : v1 ≤ 2 ^ r := by
              rw [← hv2pow]; exact h12le
            have hR_eq : R = 2 ^ (r + 1) + v1 := by
              have hR123 : R = v1 + (v2 + v3) := hsum123.symm
              rw [hR123, hv2pow, hv3pow]
              have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
              rw [hpow]
              omega
            by_cases hrlt : r < k
            · have hXiR : Xi (k + 1) R = (r + 1) * v1 - 2 * E_seq v1 := by
                have h := Xi_two_pow_add_zero (k := k + 1) (r := r + 1)
                  (by omega) (by omega : v1 ≤ 2 ^ (r + 1))
                rw [← hR_eq] at h
                exact h
              have hstep : r * v1 - 2 * E_seq v1 ≤ Xi (k + 1) R := by
                rw [hXiR]
                have hnon := two_mul_E_seq_le_pow r v1 hv1le
                have hmul : (r + 1) * v1 = r * v1 + v1 := by ring
                rw [hmul]
                omega
              exact le_trans hXSle hstep
            · have hreq : r = k := by omega
              have hv1le_k : v1 ≤ 2 ^ k := by
                rw [← hreq]; exact hv1le
              have hXiR : Xi (k + 1) R = r * v1 - 2 * E_seq v1 := by
                have h := Xi_ternary_two_pow_add (k := k + 1) (by omega) (t := v1)
                  hv1le_k
                have hstep : Xi (k + 1) (2 ^ (k + 1) + v1) =
                    k * v1 - 2 * E_seq v1 := by
                  rw [h]
                  simp
                rw [hR_eq, hreq]
                exact hstep
              rw [hXiR]
              exact hXSle

end

end Arrangement
