import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Arithmetic for the linear-slack vertex size cap

The inductive step of `3 (m+1)^k |A|^(k-1) ≤ 2^(k-2) |F|^k` when every slice is
light.  Only the arithmetic is here; the slicing and the `k = 2` base case are
not.  Below `k = j + 3`, `F` is the cut size and `q` the largest slice of `A`.
-/

namespace Arrangement.LinearSlack

open Finset

/-- A common power bound on the slices passes to their sums. -/
theorem sum_pow_le_of_slicewise {ι : Type*} (s : Finset ι) (a f : ι → ℕ) (D E r : ℕ)
    (hD : 0 < D) (hr : r ≠ 0) (h : ∀ i ∈ s, D * a i ^ r ≤ E * f i ^ r) :
    D * (∑ i ∈ s, a i) ^ r ≤ E * (∑ i ∈ s, f i) ^ r := by
  set c : ℝ := ((E : ℝ) / D) ^ ((r : ℝ)⁻¹) with hc
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have hcr : c ^ r = (E : ℝ) / D := Real.rpow_inv_natCast_pow (by positivity) hr
  have hone : ∀ i ∈ s, (a i : ℝ) ≤ c * f i := by
    intro i hi
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hr).mp
    rw [mul_pow, hcr, div_mul_eq_mul_div, le_div_iff₀ hDr, mul_comm]
    exact_mod_cast h i hi
  have hsum : (∑ i ∈ s, (a i : ℝ)) ≤ c * ∑ i ∈ s, (f i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hone
  have hpow := pow_le_pow_left₀ (by positivity) hsum r
  rw [mul_pow, hcr, div_mul_eq_mul_div, le_div_iff₀ hDr, mul_comm] at hpow
  exact_mod_cast hpow

/-- Close the all-light case: first `A < F`, then spend the slice identity
`(m+1) q ≤ F + A`. -/
theorem close_all_light {j m A F q : ℕ} (hm : 1 ≤ m) (hF : 10 * F < (m + 1) * m)
    (hq : q < F) (hslice : (m + 1) * q ≤ F + A)
    (hsum : 3 * (m + 1) ^ (j + 2) * A ^ (j + 2) ≤ 2 ^ j * q * F ^ (j + 2)) :
    3 * (m + 1) ^ (j + 3) * A ^ (j + 2) ≤ 2 ^ (j + 1) * F ^ (j + 3) := by
  have hF0 : 0 < F := by omega
  have hAF : A < F := by
    by_contra hcon
    have hFA : F ≤ A := by omega
    have h1 : 3 * (m + 1) ^ (j + 2) * F ^ (j + 2) ≤ (2 ^ j * F) * F ^ (j + 2) :=
      calc 3 * (m + 1) ^ (j + 2) * F ^ (j + 2)
          ≤ 3 * (m + 1) ^ (j + 2) * A ^ (j + 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hFA _)
        _ ≤ 2 ^ j * q * F ^ (j + 2) := hsum
        _ ≤ (2 ^ j * F) * F ^ (j + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq.le)
    have h2 : 3 * (m + 1) ^ (j + 2) ≤ 2 ^ j * F :=
      Nat.le_of_mul_le_mul_right h1 (pow_pos hF0 _)
    have h3 : 2 ^ j * F ≤ (m + 1) ^ (j + 2) := by
      have hF' : F ≤ (m + 1) ^ 2 := by nlinarith
      calc 2 ^ j * F ≤ (m + 1) ^ j * (m + 1) ^ 2 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hF'
        _ = (m + 1) ^ (j + 2) := (pow_add _ _ _).symm
    have h4 : 0 < (m + 1) ^ (j + 2) := pow_pos (by omega) _
    omega
  have hq2 : (m + 1) * q ≤ 2 * F := by omega
  calc 3 * (m + 1) ^ (j + 3) * A ^ (j + 2)
      = (m + 1) * (3 * (m + 1) ^ (j + 2) * A ^ (j + 2)) := by ring
    _ ≤ (m + 1) * (2 ^ j * q * F ^ (j + 2)) := Nat.mul_le_mul_left _ hsum
    _ = 2 ^ j * F ^ (j + 2) * ((m + 1) * q) := by ring
    _ ≤ 2 ^ j * F ^ (j + 2) * (2 * F) := Nat.mul_le_mul_left _ hq2
    _ = 2 ^ (j + 1) * F ^ (j + 3) := by ring

end Arrangement.LinearSlack
