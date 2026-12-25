import Arrangement.KUniformTree
import Arrangement.HullK2Profile
import Arrangement.K2TelescopeGlue

/-!
# Section 4 of the `K`-uniform slope proof: base cases

This module starts the `R > 2^K` lane of `docs/k-uniform-slope.md`.  It records
the `K = 2` base bound, the low-volume branch `R ≤ 2^K` obtained from Theorem 2,
and the `K = 2` slope base for the eventual `μ*(K,R) ≤ 21300 R` induction.
-/

namespace Arrangement

open Finset Classical

noncomputable section

/-- Crude logarithmic bound: `log₂ d ≤ d` for every positive integer `d`. -/
lemma logb_two_le_self {d : ℕ} (hd : 1 ≤ d) :
    Real.logb 2 (d : ℝ) ≤ (d : ℝ) := by
  have hpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [show Real.logb 2 (d : ℝ) = Real.logb (2 : ℝ) (d : ℝ) from rfl]
  rw [Real.logb_le_iff_le_rpow (b := (2 : ℝ)) (by norm_num) hpos]
  rw [Real.rpow_natCast]
  have hle : ∀ m : ℕ, m ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
        have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        calc n + 1 ≤ 2 ^ n + 1 := Nat.add_le_add_right ih 1
          _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add_left hpow _
          _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
  exact_mod_cast hle d

/-- If `1 ≤ D ≤ R`, then `log₂ D ≤ ceil(log₂ R)`. -/
lemma logb_two_le_clog {D R : ℕ} (hD : 1 ≤ D) (hDR : D ≤ R) :
    Real.logb 2 (D : ℝ) ≤ (Nat.clog 2 R : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hmono : Real.logb 2 (D : ℝ) ≤ Real.logb 2 (R : ℝ) :=
    Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num) hDpos
      (by exact_mod_cast hDR)
  have hceil : Real.logb 2 (R : ℝ) ≤ (Nat.clog 2 R : ℝ) := by
    have hRpos : (0 : ℝ) < (R : ℝ) := by
      have : 0 < R := by omega
      exact_mod_cast this
    have hclogpow : R ≤ 2 ^ Nat.clog 2 R := Nat.le_pow_clog (by norm_num) R
    rw [Real.logb_le_iff_le_rpow (b := (2 : ℝ)) (by norm_num) hRpos]
    rw [Real.rpow_natCast]
    exact_mod_cast hclogpow
  exact hmono.trans hceil

/-- **Theorem 1 at `K = 2`.**  For every set in `A(n,2)` of size `R`,
`X(S) ≤ 16920 (CL(R) + Δ(S)^2)`. -/
theorem uniform_collision_bound_two {n : ℕ} (S : Finset (ArrVertex n 2)) :
    cross_collisions S ≤
      16920 * (S.card * Nat.clog 2 S.card +
        (sum_unique_roots S - sigma 2 S.card) ^ 2) := by
  classical
  set R := S.card
  set U := sum_unique_roots S
  set σ := sigma 2 R
  set D := U - σ
  have hsig : σ ≤ U := sigma_le_sum_unique_roots S
  have hUeq : U = σ + D := by omega
  have hgoal : cross_collisions S ≤ 16920 * (R * Nat.clog 2 R + D * D) := by
    by_cases hR0 : R = 0
    · have hX0 : cross_collisions S = 0 :=
        cross_collisions_eq_zero_of_card_le_one (by omega)
      rw [hX0]
      exact Nat.zero_le _
    · have hR1 : 1 ≤ R := by omega
      by_cases hR1' : R = 1
      · have hX0 : cross_collisions S = 0 :=
          cross_collisions_eq_zero_of_card_le_one (by omega)
        rw [hX0]
        exact Nat.zero_le _
      · have hR2 : 2 ≤ R := by omega
        have hsigma6 : σ * σ ≤ 6 * R := sigma2_sq_le_six R hR1
        have henv := four_mul_collisions_add_card_le_sq_roots_k2 S
        have hU2 : U * U ≤ 2 * (σ * σ) + 2 * (D * D) := by
          rw [hUeq]
          nlinarith [sq_nonneg ((σ : ℤ) - (D : ℤ))]
        have h4 : 4 * cross_collisions S + 4 * R ≤ 12 * R + 2 * (D * D) := by
          nlinarith [henv, hU2, hsigma6]
        have h2 : 2 * cross_collisions S ≤ 4 * R + D * D := by omega
        have hclog : 1 ≤ Nat.clog 2 R := Nat.clog_pos (by norm_num) hR2
        have hRle : R ≤ R * Nat.clog 2 R := Nat.le_mul_of_pos_right R hclog
        have hDle : D * D ≤ R * Nat.clog 2 R + D * D := Nat.le_add_left _ _
        have hRpart : 4 * R ≤ 16920 * (R * Nat.clog 2 R + D * D) := by
          have h1 : R ≤ R * Nat.clog 2 R + D * D :=
            hRle.trans (Nat.le_add_right _ _)
          have h2' : 4 * R ≤ 4 * (R * Nat.clog 2 R + D * D) :=
            Nat.mul_le_mul_left 4 h1
          have h3 : 4 * (R * Nat.clog 2 R + D * D) ≤
              16920 * (R * Nat.clog 2 R + D * D) :=
            Nat.mul_le_mul_right _ (by norm_num)
          exact h2'.trans h3
        have hDpart : D * D ≤ 16920 * (R * Nat.clog 2 R + D * D) := by
          exact hDle.trans (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 16920))
        have hsum : 4 * R + D * D ≤
            2 * (16920 * (R * Nat.clog 2 R + D * D)) := by
          have := Nat.add_le_add hRpart hDpart
          simpa [two_mul] using this
        omega
  simpa [pow_two] using hgoal

/-- **Low-volume branch of Theorem 1.**  If `K ≥ 1` and `R ≤ 2^K`, then
`S` lies in the ternary band, so Theorems 2 and 6 give
`X(S) ≤ 16920 (CL(R) + Δ(S)^2)`. -/
theorem uniform_collision_bound_le_two_pow {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n K)) (hband2 : S.card ≤ 2 ^ K) :
    cross_collisions S ≤
      16920 * (S.card * Nat.clog 2 S.card +
        (sum_unique_roots S - sigma K S.card) ^ 2) := by
  classical
  set R := S.card
  set D := sum_unique_roots S - sigma K S.card
  have hband : R ≤ 3 * 2 ^ (K - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    have hm : 0 ≤ 2 ^ m := Nat.zero_le _
    simp only [Nat.add_sub_cancel]
    omega
  by_cases hR0 : R = 0
  · have hX0 : cross_collisions S = 0 :=
      cross_collisions_eq_zero_of_card_le_one (by omega)
    rw [hX0]
    exact Nat.zero_le _
  · have hR1 : 1 ≤ R := by omega
    have hEq : D = starDefect S :=
      delta_eq_starDefect_of_ternary hK S hR1 hband
    by_cases hD0 : D = 0
    · have hstar0 : starDefect S = 0 := by omega
      have hX := cross_collisions_le_star S
      rw [hstar0] at hX
      have hX' : (cross_collisions S : ℝ) ≤
          37 * ((R * Nat.clog 2 S.card : ℕ) : ℝ) := by
        simpa using hX
      have hreal : (cross_collisions S : ℝ) ≤
          ((16920 * (R * Nat.clog 2 S.card + D ^ 2) : ℕ) : ℝ) := by
        have hnonneg : (0 : ℝ) ≤ ((D ^ 2 : ℕ) : ℝ) := by positivity
        have h37 : 37 * ((R * Nat.clog 2 S.card : ℕ) : ℝ) ≤
            ((16920 * (R * Nat.clog 2 S.card + D ^ 2) : ℕ) : ℝ) := by
          push_cast
          nlinarith [show (0 : ℝ) ≤ (R : ℝ) * Nat.clog 2 R by positivity]
        exact hX'.trans h37
      exact_mod_cast hreal
    · have hDpos : 1 ≤ D := by omega
      have hthm2 := theorem2_logfree hK S hband (by simpa [D] using hDpos)
      have hbound : (cross_collisions S : ℝ) ≤
          (R : ℝ) * (24 * Real.logb 2 (D : ℝ) + 42) + 12 * (D : ℝ) ^ 2 := by
        simpa [D, R] using hthm2
      have hlog := logb_two_le_self hDpos
      have hRD : (R : ℝ) * Real.logb 2 (D : ℝ) ≤ (R : ℝ) * (D : ℝ) := by
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
      have hRnonneg : (0 : ℝ) ≤ (R : ℝ) := by positivity
      have hDnonneg : (0 : ℝ) ≤ (D : ℝ) := by positivity
      have hmain : (cross_collisions S : ℝ) ≤
          ((16920 * (R * Nat.clog 2 S.card + D ^ 2) : ℕ) : ℝ) := by
        push_cast
        have hCLnonneg : (0 : ℝ) ≤ ((R * Nat.clog 2 S.card : ℕ) : ℝ) := by positivity
        have hD2nonneg : (0 : ℝ) ≤ (D : ℝ) ^ 2 := by positivity
        have hlogterm : (R : ℝ) * (24 * Real.logb 2 (D : ℝ)) ≤
            24 * ((R * Nat.clog 2 S.card : ℕ) : ℝ) + 24 * (D : ℝ) ^ 2 := by
          by_cases hDR : (D : ℝ) ≤ (R : ℝ)
          · have hDR' : D ≤ R := by exact_mod_cast hDR
            have hlogD : Real.logb 2 (D : ℝ) ≤ (Nat.clog 2 R : ℝ) :=
              logb_two_le_clog hDpos hDR'
            calc (R : ℝ) * (24 * Real.logb 2 (D : ℝ))
                = 24 * ((R : ℝ) * Real.logb 2 (D : ℝ)) := by ring
              _ ≤ 24 * ((R : ℝ) * (Nat.clog 2 R : ℝ)) := by
                  nlinarith [hRnonneg, hlogD]
              _ = 24 * ((R * Nat.clog 2 S.card : ℕ) : ℝ) := by
                  norm_cast
              _ ≤ 24 * ((R * Nat.clog 2 S.card : ℕ) : ℝ) + 24 * (D : ℝ) ^ 2 := by
                  nlinarith [hD2nonneg]
          · have hRDle : (R : ℝ) ≤ (D : ℝ) := by linarith
            have hprod : (R : ℝ) * (D : ℝ) ≤ (D : ℝ) * (D : ℝ) := by
              exact mul_le_mul_of_nonneg_right hRDle hDnonneg
            calc (R : ℝ) * (24 * Real.logb 2 (D : ℝ))
                = 24 * ((R : ℝ) * Real.logb 2 (D : ℝ)) := by ring
              _ ≤ 24 * ((R : ℝ) * (D : ℝ)) := by nlinarith [hRD]
              _ ≤ 24 * ((D : ℝ) * (D : ℝ)) := by nlinarith [hprod]
              _ ≤ 24 * ((R * Nat.clog 2 S.card : ℕ) : ℝ) + 24 * (D : ℝ) ^ 2 := by
                  nlinarith [hCLnonneg]
        have h42 : 42 * (R : ℝ) ≤
            42 * ((R * Nat.clog 2 S.card : ℕ) : ℝ) := by
          have hR2 : 2 ≤ R := by
            by_contra hlt
            have hRle1 : R ≤ 1 := by omega
            have hRone : R = 1 := by omega
            -- For `R = 1`, a nonzero deficit cannot occur; but this branch is
            -- only needed to invoke `Nat.clog_pos`.  We instead note that if
            -- `R = 1`, then every coordinate has one root and `D = 0`.
            have hScard : S.card = 1 := by simpa [R] using hRone
            obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hScard
            have hU : sum_unique_roots {v} = K := by
              rw [sum_unique_roots_eq_sum]
              calc ∑ p : Fin K, unique_roots p {v} = ∑ _p : Fin K, 1 := by
                    apply Finset.sum_congr rfl
                    intro p _
                    simp [unique_roots]
                _ = K := by simp
            have hsigone : sigma K 1 = K := by
              simpa using sigma_one (show 0 < K by omega)
            have : D = 0 := by simp [D, hU, hsigone]
            omega
          have hclog1 : 1 ≤ Nat.clog 2 R := Nat.clog_pos (by norm_num) hR2
          have hRR : (R : ℝ) ≤ ((R * Nat.clog 2 S.card : ℕ) : ℝ) := by
            have : R ≤ R * Nat.clog 2 R := Nat.le_mul_of_pos_right R hclog1
            exact_mod_cast this
          nlinarith [hRR]
        have hlogeq : (R : ℝ) * (24 * Real.logb 2 (D : ℝ) + 42) =
            (R : ℝ) * (24 * Real.logb 2 (D : ℝ)) + 42 * (R : ℝ) := by ring
        rw [hlogeq] at hbound
        push_cast at hlogterm h42
        nlinarith [hbound, hlogterm, h42, hCLnonneg, hD2nonneg]
      exact_mod_cast hmain

/-- **`K = 2` slope base for Corollary 3(b).**  For all `R ≥ 1`,
`μ*(2,R) ≤ 2R - 1 ≤ 21300 R`. -/
theorem slopeThreshold_two_le_21300 {R : ℕ} (hR : 1 ≤ R) :
    slopeThreshold 2 R ≤ 21300 * R := by
  by_cases hR1 : R = 1
  · subst hR1
    have hsub := slopeThreshold_le_charging_sub 2 1
    simp at hsub
    omega
  · have hR2 : 2 ≤ R := by omega
    have hle := slopeThreshold_two_le hR2
    have h2R : 2 * R - 1 ≤ 21300 * R := by omega
    exact (hle.trans h2R)

end

end Arrangement
