import Arrangement.HullK2All
import Arrangement.Capstone

/-!
# Linear-slack vertex size cap, `k = 2`

If `A(m+2,2)` is split into non-adjacent sides `A`, `B` and a cut `F` with
`10 |F| < (m+1) m`, then `3 (m+1)^2 |A| ≤ |F|^2` for a side with
`2 |A| ≤ |V|`.
-/

namespace Arrangement.LinearSlack

open Arrangement Finset

set_option maxHeartbeats 0 in
/-- The `k = 2` case, stated through the external boundary of `A`. -/
theorem size_cap_two {m F : ℕ} (A : Finset (ArrVertex (m + 2) 2))
    (hhalf : 2 * A.card ≤ (m + 2) * (m + 1))
    (hbd : external_neighbors A ≤ F)
    (hF : 10 * F < (m + 1) * m) :
    3 * (m + 1) ^ 2 * A.card ≤ F ^ 2 := by
  set R := A.card with hR
  have hn : 2 ≤ m + 2 := by omega
  have hbp : boundary_profile R (m + 2) 2 ≤ F :=
    le_trans (boundary_profile_le A hR.symm) hbd
  have hn1 : m + 2 - 1 = m + 1 := by omega
  by_cases hsm : R ≤ G (m + 2)
  · have heq := boundary_profile_two_small (n := m + 2) (R := R) hn hsm
    rw [hn1] at heq
    set s := sStar R with hs
    set g := G s with hg
    have hg4 : g * 4 ≤ s * s := by
      rw [hg]; unfold G; exact Nat.div_mul_le_self _ _
    have hRg : R ≤ g := by rw [hg, hs]; exact R_le_G_sStar R
    have hsn : s ≤ m + 2 := by
      rw [hs]
      apply sStar_min
      unfold G at hsm
      have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).1 hsm
      omega
    clear_value s g R
    have hmain : 2 * ((m + 1) * s) ≤ 2 * F + s * s := by omega
    have hss : s * s ≤ (m + 2) * s := Nat.mul_le_mul_right _ hsn
    have hms : m * s ≤ 2 * F := by nlinarith only [hmain, hss]
    have h5 : 5 * s < m + 1 := by
      by_contra hc
      have : (m + 1) * m ≤ 5 * s * m := Nat.mul_le_mul_right _ (by omega)
      nlinarith only [this, hms, hF]
    have h9 : 9 * ((m + 1) * s) ≤ 10 * F := by
      have : 5 * s * s ≤ (m + 1) * s := Nat.mul_le_mul_right _ h5.le
      nlinarith only [this, hmain]
    have hsq : 81 * ((m + 1) * s) ^ 2 ≤ 100 * F ^ 2 := by
      have := Nat.pow_le_pow_left h9 2
      nlinarith only [this]
    have h4R : 4 * R ≤ s ^ 2 := by rw [sq]; omega
    have hR4 : 4 * ((m + 1) ^ 2 * R) ≤ ((m + 1) * s) ^ 2 := by
      have := Nat.mul_le_mul_left ((m + 1) ^ 2) h4R
      nlinarith only [this]
    nlinarith only [hsq, hR4]
  · exfalso
    have hRG : G (m + 2) < R := by omega
    have hRn : R ≤ (m + 2) * (m + 2 - 1) := by rw [hn1]; omega
    have heq := boundary_profile_two_large (n := m + 2) (R := R) hn hRG hRn
    rw [hn1] at heq
    set s := sStar (R + 1 - (m + 2)) with hs
    set g := G s with hg
    have hg4 : g * 4 ≤ s * s := by
      rw [hg]; unfold G; exact Nat.div_mul_le_self _ _
    have hGn : G (m + 2) = G m + (m + 1) := by
      rw [show m + 2 = m + 1 + 1 from rfl, G_succ, G_succ]
      omega
    have hRg : R + 1 - (m + 2) ≤ g := by rw [hg, hs]; exact R_le_G_sStar _
    have hslo : m + 1 ≤ s := by
      by_contra hc
      have := G_mono s m (by omega)
      omega
    have hshi : 2 * s ≤ 3 * (m + 1) := by
      have hst : s ≤ 3 * (m + 1) / 2 := by
        rw [hs]
        apply sStar_min
        set t := 3 * (m + 1) / 2 with ht
        have h2t : 3 * m + 2 ≤ 2 * t := by omega
        have h2R : 2 * (R + 1 - (m + 2)) ≤ m * (m + 1) := by
          have : (m + 2) * (m + 1) = m * (m + 1) + 2 * (m + 1) := by ring
          omega
        have h9 := Nat.pow_le_pow_left h2t 2
        clear_value t
        nlinarith only [h9, h2R]
      omega
    clear_value s g R
    have hmain : 2 * ((m + 1) * s) ≤ 2 * F + s * s := by
      have : (m + 1) * (s + 1) = (m + 1) * s + (m + 1) := by ring
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hslo
    have hdm : 2 * d ≤ m + 1 := by omega
    have hsq : (m + 1) ^ 2 ≤ 2 * F + d ^ 2 := by
      rw [hd] at hmain
      nlinarith only [hmain]
    have hd2 : 4 * d ^ 2 ≤ (m + 1) ^ 2 := by
      calc 4 * d ^ 2 = (2 * d) ^ 2 := by ring
        _ ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left hdm 2
    nlinarith only [hsq, hd2, hF]

end Arrangement.LinearSlack
