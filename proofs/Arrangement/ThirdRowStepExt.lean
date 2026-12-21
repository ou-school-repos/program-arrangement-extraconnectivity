import Arrangement.ThirdRowSlopeExt
import Arrangement.ThirdRowStep

/-!
# Third-row window at `s ∈ {m - 2, m - 1}`: slice bounds up to `3m`

Slices of at most `3m` words of `A(m + k', k')` have `GZ q ≤ (m + 1) q` (and `≤ (2m - 3) q`),
so they keep `((k' - 1) m - 1) q` and `3 q` boundary edges.
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowStepExt

open Finset Arrangement Arrangement.EdgeSmall Arrangement.EdgeConnectivity
  Arrangement.ThirdRowArith Arrangement.ThirdRowWindow Arrangement.ThirdRowProfile
  Arrangement.ThirdRowSlope Arrangement.ThirdRowSlopeExt
open scoped Classical

/-- `GZ q ≤ (2m - 3) q` for `q ≤ 3m`. -/
lemma GZ_le_lin (m q : ℤ) (hm : 4 ≤ m) (hq0 : 0 ≤ q) (hq : q ≤ 3 * m) :
    GZ m q ≤ (2 * m - 3) * q := by
  rcases le_or_gt q (m + 1) with h1 | h1
  · rw [GZ_p1 m q (by omega) h1]; nlinarith
  rcases le_or_gt q (2 * m + 1) with h2 | h2
  · rw [GZ_p2 m q (by omega) h2]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ q - m - 1 by omega) (show (0 : ℤ) ≤ 2 * m + 1 - q by omega),
      mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ 2 * m + 1 - q by omega)]
  · rw [GZ_p3 m q (by omega)]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ q - 2 * m - 2 by omega) (show (0 : ℤ) ≤ m - 2 - (q - 2 * m - 2) by omega),
      mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m - 4 by omega)]

/-- `GZ q ≤ (m + 1) q` for `q ≤ 3m`. -/
lemma GZ_le_m1 (m q : ℤ) (hm : 4 ≤ m) (hq0 : 0 ≤ q) (hq : q ≤ 3 * m) :
    GZ m q ≤ (m + 1) * q := by
  rcases le_or_gt q (m + 1) with h1 | h1
  · rw [GZ_p1 m q (by omega) h1]; nlinarith
  rcases le_or_gt q (2 * m + 1) with h2 | h2
  · rw [GZ_p2 m q (by omega) h2]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ q - m - 1 by omega) (show (0 : ℤ) ≤ 2 * m + 1 - q by omega)]
  · rw [GZ_p3 m q (by omega)]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ q - 2 * m - 2 by omega) (show (0 : ℤ) ≤ m - 2 - (q - 2 * m - 2) by omega),
      mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m - 4 by omega)]

/-- A slice of at most `3m` words keeps `3 q` boundary edges (`k' ≥ 2`, `m ≥ 4`). -/
lemma slice_bdry_three_ext (m k' : ℕ) (hm : 4 ≤ m) (hk' : 2 ≤ k')
    (U : Finset (ArrVertex (m + k') k')) (hU : U.card ≤ 3 * m) :
    3 * U.card ≤ (edgeBdry U).card := by
  obtain ⟨k0, rfl⟩ : ∃ k0, k' = k0 + 2 := ⟨k' - 2, by omega⟩
  have h1 := card_edgeBdry_add_inner U
  rw [Nat.add_sub_cancel] at h1
  have h1n : (edgeBdry U).card + inner2 U = U.card * ((k0 + 2) * m) := h1
  have h2 := le_GZ_upto1 m k0 hm U.card (by omega) U rfl
  have h3 := GZ_le_lin m U.card (by exact_mod_cast hm) (by positivity) (by exact_mod_cast hU)
  have h1z : ((edgeBdry U).card : ℤ) + inner2 U = U.card * ((k0 + 2) * m) := by exact_mod_cast h1n
  have hq : (0 : ℤ) ≤ U.card := by positivity
  have hk : (0 : ℤ) ≤ k0 := by positivity
  have : (3 : ℤ) * U.card ≤ (edgeBdry U).card := by
    nlinarith [mul_nonneg hq hk, mul_nonneg (mul_nonneg hq hk) (show (0 : ℤ) ≤ m by omega)]
  exact_mod_cast this

/-- A slice of at most `3m` words keeps `((k' - 1) m - 1) q` boundary edges. -/
lemma slice_bdry_ge_ext (m k' : ℕ) (hm : 4 ≤ m) (hk' : 2 ≤ k')
    (U : Finset (ArrVertex (m + k') k')) (hU : U.card ≤ 3 * m) :
    (((k' : ℤ) - 1) * m - 1) * U.card ≤ ((edgeBdry U).card : ℤ) := by
  obtain ⟨k0, rfl⟩ : ∃ k0, k' = k0 + 2 := ⟨k' - 2, by omega⟩
  have h1 := card_edgeBdry_add_inner U
  rw [Nat.add_sub_cancel] at h1
  have h1n : (edgeBdry U).card + inner2 U = U.card * ((k0 + 2) * m) := h1
  have h2 := le_GZ_upto1 m k0 hm U.card (by omega) U rfl
  have h3 := GZ_le_m1 m U.card (by exact_mod_cast hm) (by positivity) (by exact_mod_cast hU)
  have h1z : ((edgeBdry U).card : ℤ) + inner2 U = U.card * ((k0 + 2) * m) := by exact_mod_cast h1n
  push_cast at h1z ⊢
  have hq : (0 : ℤ) ≤ U.card := by positivity
  have hk : (0 : ℤ) ≤ k0 := by positivity
  nlinarith [mul_nonneg (mul_nonneg hq hk) (show (0 : ℤ) ≤ m by omega)]


/-! ### The `k = 2` middle bound (used for `s ∈ {m - 2, m - 1}`) -/

/-- **`k = 2` middle bound.**  Sets of at least `3m` words (at most half the graph) in
`A(m+2, 2)` have boundary at least `3m² - 3m`. -/
theorem window_two_M0 (m : ℕ) (hm : 4 ≤ m)
    (S : Finset (ArrVertex (2 + m) 2)) (hlo : 3 * m ≤ S.card)
    (hhalf : 2 * S.card ≤ (2 + m) * (m + 1)) :
    (3 * (m : ℤ) ^ 2 - 3 * m) ≤ ((edgeBdry S).card : ℤ) := by
  have hlt : S.card < (2 + m) * (2 + m - 1) := by
    rw [show 2 + m - 1 = m + 1 by omega]
    have : 0 < (2 + m) * (m + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have h := (Arrangement.A2Profile.edge_profile (n := 2 + m) (by omega) S.card hlt).2
    ⟨S, rfl, rfl⟩
  set R := S.card with hR
  set q := R / (m + 1) with hq
  set t := R % (m + 1) with ht
  have hdm : (m + 1) * q + t = R := Nat.div_add_mod R (m + 1)
  have htlt : t < m + 1 := Nat.mod_lt _ (by omega)
  have hprof : Arrangement.A2Profile.profile (2 + m) R =
      Arrangement.A2Profile.gq ((m : ℤ) + 2) q t := by
    rw [Arrangement.A2Profile.profile_eq (2 + m) R (by omega) q t (by positivity)
      (by positivity) (by push_cast; omega) (by
        push_cast
        have : ((m : ℤ) + 1) * q + t = R := by exact_mod_cast hdm
        linear_combination this)]
    congr 1
    push_cast
    ring
  rw [hprof] at h
  have hq2' : 2 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  have hq2 : 2 * q ≤ m + 2 := by
    by_contra hc
    have : (m + 3) * (m + 1) ≤ 2 * q * (m + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hR' : (R : ℤ) = ((m : ℤ) + 1) * q + t := by exact_mod_cast hdm.symm
  have hid : 2 * (((2 + m : ℕ) : ℤ) - 1) * R - Arrangement.A2Profile.gq ((m : ℤ) + 2) q t =
      (q : ℤ) * m * (m + 2 - q) + t * (2 * m + 3 - 2 * q - t) -
        2 * min (t : ℤ) (m + 1 - q) := by
    unfold Arrangement.A2Profile.gq
    rw [hR', show (m : ℤ) + 2 - 1 - q = m + 1 - q by ring]
    push_cast
    ring
  rw [hid] at h
  by_cases hq3 : 3 ≤ q
  · have hA : 3 * (m : ℤ) ^ 2 - 3 * m ≤ (q : ℤ) * m * (m + 2 - q) := by
      have h3 : (3 : ℤ) ≤ q := by exact_mod_cast hq3
      have h4 : 2 * (q : ℤ) ≤ m + 2 := by exact_mod_cast hq2
      have h5 : (4 : ℤ) ≤ m := by exact_mod_cast hm
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ q - 3 by omega) (show (0 : ℤ) ≤ m + 2 - 2 * q by omega),
        mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m + 2 - 2 * q by omega),
        sq_nonneg ((m : ℤ) - 4)]
    have hB : 0 ≤ (t : ℤ) * (2 * m + 3 - 2 * q - t) - 2 * min (t : ℤ) (m + 1 - q) := by
      have h3 : (3 : ℤ) ≤ q := by exact_mod_cast hq3
      have h4 : 2 * (q : ℤ) ≤ m + 2 := by exact_mod_cast hq2
      have h5 : (4 : ℤ) ≤ m := by exact_mod_cast hm
      have ht0 : (0 : ℤ) ≤ t := by positivity
      have htm : (t : ℤ) ≤ m := by exact_mod_cast (show t ≤ m by omega)
      by_cases hc : (t : ℤ) ≤ m - 1
      · have := min_le_left (t : ℤ) (m + 1 - q)
        nlinarith [mul_nonneg ht0 (show (0 : ℤ) ≤ 2 * m + 1 - 2 * q - t by omega)]
      · have htm' : (t : ℤ) = m := by omega
        have := min_le_right (t : ℤ) (m + 1 - q)
        rw [htm'] at this ⊢
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ m - 2 by omega) (show (0 : ℤ) ≤ m + 2 - 2 * q by omega)]
    linarith
  · have hq2e : q = 2 := by omega
    have hmq : (m + 1) * q = 2 * m + 2 := by rw [hq2e]; ring
    have hq2z : (q : ℤ) = 2 := by exact_mod_cast hq2e
    have htl : m - 2 ≤ t := by omega
    have h5 : (4 : ℤ) ≤ m := by exact_mod_cast hm
    have ht2 : (m : ℤ) - 2 ≤ t := by omega
    have htm : (t : ℤ) ≤ m := by exact_mod_cast (show t ≤ m by omega)
    rw [hq2z] at h
    have hmin : min (t : ℤ) (m + 1 - 2) ≤ m - 1 := by have := min_le_right (t : ℤ) (m + 1 - 2); linarith
    have hmin2 : min (t : ℤ) (m + 1 - 2) ≤ t := min_le_left _ _
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ t - (m - 2) by omega) (show (0 : ℤ) ≤ m - t by omega)]

end Arrangement.ThirdRowStepExt
