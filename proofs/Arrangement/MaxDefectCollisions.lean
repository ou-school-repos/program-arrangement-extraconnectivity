import Arrangement.DefectCollisionHull
import Arrangement.EseqAttainmentResearch
import Arrangement.FractureGap
import Arrangement.Claims
import Arrangement.CrossTop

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

end

end Arrangement
