import Arrangement.ThirdRowProfile
import Arrangement.A2ExtraCuts
import Arrangement.EdgeNextWindow

/-!
# Third-row window: targets and the `k = 2` size-`2m+2+t` bound

`W_s(k) = (2m+2+s) k m - (2m² + 4m + s² + 3s)` is the claimed value of
`λ_(2m+1+s)(A(k+m,k))`.  Here: the target, its increment `m (2m+2+s)`, and the boundary bound
`|∂S| ≥ W_t(k)` for `|S| = 2m+2+t` in `A(m+k, k)` obtained from `inner2_le_GZ`.
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowWindow

open Finset Arrangement Arrangement.EdgeSmall Arrangement.EdgeConnectivity
  Arrangement.ThirdRowProfile Arrangement.ThirdRowArith
open scoped Classical

/-- The target `W_s(k)` as an integer. -/
def W (m s k : ℕ) : ℤ := (2 * m + 2 + s) * k * m - (2 * m ^ 2 + 4 * m + s ^ 2 + 3 * s)

lemma W_succ (m s k : ℕ) : W m s (k + 1) = W m s k + m * (2 * m + 2 + s) := by
  unfold W; push_cast; ring

/-- Boundary of a set of `2m+2+t` words, `1 ≤ t ≤ m-3`, in `A(m+(k+2), k+2)`. -/
theorem bdry_ge_W (m k t : ℕ) (hm : 4 ≤ m) (ht : 1 ≤ t) (htm : t + 3 ≤ m)
    (S : Finset (ArrVertex (m + (k + 2)) (k + 2))) (hS : S.card = 2 * m + 2 + t) :
    W m t (k + 2) ≤ ((edgeBdry S).card : ℤ) := by
  have h1 := card_edgeBdry_add_inner S
  rw [Nat.add_sub_cancel] at h1
  have h1n : (edgeBdry S).card + inner2 S = S.card * ((k + 2) * m) := h1
  have h2 := inner2_le_GZ m k hm (2 * m + 2 + t) (by omega) S hS
  have hG : GZ m ((2 * m + 2 + t : ℕ) : ℤ) = 2 * m ^ 2 + 4 * m + t ^ 2 + 3 * t := by
    unfold GZ
    split_ifs <;> first | (exfalso; push_cast at *; omega) | (push_cast; ring)
  rw [hG] at h2
  have h1' : ((edgeBdry S).card : ℤ) + inner2 S = ((2 * m + 2 + t : ℕ) : ℤ) * ((k + 2) * m) := by
    rw [← hS]; exact_mod_cast h1n
  unfold W
  push_cast at h1' ⊢
  nlinarith

/-- Core inequality for the `k = 2` base: row-filling value `q m (m+2-q) + t (2m+3-2q-t) -
2 min(t, m+1-q)` is at least `W_s(2)`. -/
lemma k2_core (m s q t : ℤ) (hm : 4 ≤ m) (_hs : 0 ≤ s) (hsm : s + 3 ≤ m) (hq : 2 ≤ q)
    (hq2 : 2 * q ≤ m + 2) (ht0 : 0 ≤ t) (htm : t ≤ m) (hst : q = 2 → s ≤ t) :
    (2 * m + 2 + s) * 2 * m - (2 * m ^ 2 + 4 * m + s ^ 2 + 3 * s) ≤
      q * m * (m + 2 - q) + t * (2 * m + 3 - 2 * q - t) - 2 * min t (m + 1 - q) := by
  rcases eq_or_lt_of_le hq with h2 | h3
  · subst h2
    have hs' := hst rfl.symm
    by_cases hc : t ≤ m - 1
    · rw [min_eq_left (by omega)]
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ t - s by omega) (show (0 : ℤ) ≤ 2 * m - 3 - s - t + 1 by
        nlinarith)]
    · have : t = m := by omega
      rw [this, min_eq_right (by omega)]
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ m - s by omega) (show (0 : ℤ) ≤ m - s - 3 by omega)]
  · have h3' : 3 ≤ q := h3
    have hW : (2 * m + 2 + s) * 2 * m - (2 * m ^ 2 + 4 * m + s ^ 2 + 3 * s) ≤ 3 * m ^ 2 - 3 * m := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ m - s - 3 by omega) (show (0 : ℤ) ≤ m - s by omega)]
    have hA : 3 * m ^ 2 - 3 * m ≤ q * m * (m + 2 - q) := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ q - 3 by omega) (show (0 : ℤ) ≤ m + 2 - 2 * q by omega),
        mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m + 2 - 2 * q by omega),
        sq_nonneg (m - 4)]
    have hB : 0 ≤ t * (2 * m + 3 - 2 * q - t) - 2 * min t (m + 1 - q) := by
      by_cases hc : t ≤ m - 1
      · have := min_le_left t (m + 1 - q)
        nlinarith [mul_nonneg ht0 (show (0 : ℤ) ≤ 2 * m + 1 - 2 * q - t by omega)]
      · have htm' : t = m := by omega
        have := min_le_right t (m + 1 - q)
        rw [htm'] at this ⊢
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ m - 2 by omega) (show (0 : ℤ) ≤ m + 2 - 2 * q by omega)]
    linarith

/-- **`k = 2` base.**  Sets of at least `2m+2+s` words (at most half the graph) in `A(m+2, 2)`
have boundary at least `W_s(2)`, for `0 ≤ s ≤ m-3`. -/
theorem window_two_third (m s : ℕ) (hm : 4 ≤ m) (hs : 0 ≤ s) (hsm : s + 3 ≤ m)
    (S : Finset (ArrVertex (2 + m) 2)) (hlo : 2 * m + 2 + s ≤ S.card)
    (hhalf : 2 * S.card ≤ (2 + m) * (m + 1)) :
    W m s 2 ≤ ((edgeBdry S).card : ℤ) := by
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
  have hst : q = 2 → s ≤ t := by
    intro h2
    rw [h2] at hdm
    omega
  have hR' : (R : ℤ) = ((m : ℤ) + 1) * q + t := by exact_mod_cast hdm.symm
  have hid : 2 * (((2 + m : ℕ) : ℤ) - 1) * R - Arrangement.A2Profile.gq ((m : ℤ) + 2) q t =
      (q : ℤ) * m * (m + 2 - q) + t * (2 * m + 3 - 2 * q - t) -
        2 * min (t : ℤ) (m + 1 - q) := by
    unfold Arrangement.A2Profile.gq
    rw [hR', show (m : ℤ) + 2 - 1 - q = m + 1 - q by ring]
    push_cast
    ring
  rw [hid] at h
  have key := k2_core m s q t (by exact_mod_cast hm) (by exact_mod_cast hs)
    (by exact_mod_cast hsm) (by exact_mod_cast hq2') (by exact_mod_cast hq2) (by positivity)
    (by exact_mod_cast (show t ≤ m by omega)) (by intro h2; exact_mod_cast hst (by exact_mod_cast h2))
  unfold W
  push_cast
  linarith

/-- Arithmetic of the all-slices-small case: `R ≥ 6m` words, `k ≥ 3`. -/
lemma all_small_arith (m s k R : ℤ) (hm : 4 ≤ m) (hs : 0 ≤ s) (hsm : s + 3 ≤ m) (hk : 3 ≤ k)
    (hR : 6 * m ≤ R) :
    (k - 1) * ((2 * m + 2 + s) * k * m - (2 * m ^ 2 + 4 * m + s ^ 2 + 3 * s)) ≤
      k * ((k - 2) * m * R - R) := by
  obtain ⟨u, rfl⟩ : ∃ u, k = 3 + u := ⟨k - 3, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, R = 6 * m + v := ⟨R - 6 * m, by ring⟩
  obtain ⟨w, rfl⟩ : ∃ w, m = s + 3 + w := ⟨m - s - 3, by ring⟩
  have hu : 0 ≤ u := by omega
  have hv : 0 ≤ v := by omega
  have hw : 0 ≤ w := by omega
  have hs0 : 0 ≤ s := by omega
  nlinarith [mul_nonneg hu hv, mul_nonneg hu hw, mul_nonneg hs0 hw, mul_nonneg hs0 hu,
    mul_nonneg hw hv, mul_nonneg hs0 hv, mul_nonneg (mul_nonneg hu hu) hw,
    mul_nonneg (mul_nonneg hu hu) hs0, mul_nonneg (mul_nonneg hu hw) hw,
    mul_nonneg (mul_nonneg hu hw) hs0, mul_nonneg (mul_nonneg hu hs0) hs0,
    mul_nonneg (mul_nonneg hw hw) hs0, mul_nonneg hw hw, mul_nonneg hs0 hs0]

/-- The slice loss: `GZ q ≤ m q + 2m` once `q ≥ 2m+1`, and `GZ q ≤ m q` below. -/
lemma GZ_le_loss (m q : ℤ) (hm : 4 ≤ m) (hq0 : 0 ≤ q) (hq : q ≤ 3 * m - 1) :
    GZ m q ≤ m * q + (if 2 * m + 1 ≤ q then 2 * m else 0) := by
  unfold GZ
  by_cases h2 : q ≤ 2 * m + 1
  · rw [ite_eq_left h2]
    by_cases h1 : q ≤ m + 1
    · rw [ite_eq_left h1]
      have h3 : ¬ 2 * m + 1 ≤ q := by omega
      rw [ite_eq_right h3]
      nlinarith [mul_nonneg hq0 (show (0 : ℤ) ≤ m + 1 - q by omega)]
    · rw [ite_eq_right h1]
      by_cases h3 : 2 * m + 1 ≤ q
      · rw [ite_eq_left h3]
        nlinarith
      · rw [ite_eq_right h3]
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 * m - q by omega)
          (show (0 : ℤ) ≤ q - m - 1 by omega)]
  · rw [ite_eq_right h2]
    have h3 : 2 * m + 1 ≤ q := by omega
    rw [ite_eq_left h3]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ q - 2 * m - 2 by omega)
      (show (0 : ℤ) ≤ m - 3 - (q - 2 * m - 2) by omega)]

/-- A slice of `q ≤ 3m-1` words of `A(m+k', k')` keeps `((k'-1)m - 1) q` boundary edges. -/
lemma slice_bdry_ge (m k' : ℕ) (hm : 4 ≤ m) (hk' : 2 ≤ k')
    (U : Finset (ArrVertex (m + k') k')) (hU : U.card ≤ 3 * m - 1) :
    (((k' : ℤ) - 1) * m - 1) * U.card ≤ ((edgeBdry U).card : ℤ) := by
  obtain ⟨k0, rfl⟩ : ∃ k0, k' = k0 + 2 := ⟨k' - 2, by omega⟩
  have h1 := card_edgeBdry_add_inner U
  rw [Nat.add_sub_cancel] at h1
  have h1n : (edgeBdry U).card + inner2 U = U.card * ((k0 + 2) * m) := h1
  have h2 := inner2_le_GZ m k0 hm U.card hU U rfl
  have h3 := GZ_le_loss m U.card (by exact_mod_cast hm) (by positivity) (by omega)
  have h1z : ((edgeBdry U).card : ℤ) + inner2 U = U.card * ((k0 + 2) * m) := by exact_mod_cast h1n
  have hl : (if 2 * (m : ℤ) + 1 ≤ U.card then 2 * (m : ℤ) else 0) ≤ U.card := by
    split_ifs <;> omega
  push_cast at h1z ⊢
  nlinarith

/-- **All slices small.**  `6m ≤ |S|` and every slice at most `2m+1+s` words. -/
theorem all_small_third (m s k' : ℕ) (hm : 4 ≤ m) (hs : 0 ≤ s) (hsm : s + 3 ≤ m) (hk' : 2 ≤ k')
    (S : Finset (ArrVertex (m + k' + 1) (k' + 1))) (hR : 6 * m ≤ S.card)
    (hsmall : ∀ (p : Fin (k' + 1)) (s' : Fin (m + k' + 1)),
      (sliceAt0 (front p S) s').card ≤ 2 * m + 1 + s) :
    W m s (k' + 1) ≤ ((edgeBdry S).card : ℤ) := by
  classical
  have hsum := sum_inSlice_front (n := m + k') (k := k') S
  have hper : ∀ p : Fin (k' + 1),
      (((k' : ℤ) - 1) * m - 1) * S.card ≤
        ∑ s' : Fin (m + k' + 1), ((edgeBdry (sliceAt0 (front p S) s')).card : ℤ) := by
    intro p
    have hq : (S.card : ℤ) = ∑ s' : Fin (m + k' + 1), ((sliceAt0 (front p S) s').card : ℤ) := by
      rw [← Nat.cast_sum, card_sliceAt0_sum, card_front]
    rw [hq, Finset.mul_sum]
    exact Finset.sum_le_sum fun s' _ =>
      slice_bdry_ge m k' hm hk' _ ((hsmall p s').trans (by omega))
  have htot : ((k' : ℤ) + 1) * ((((k' : ℤ) - 1) * m - 1) * S.card) ≤
      k' * ((edgeBdry S).card : ℤ) := by
    have e : (k' : ℤ) * (edgeBdry S).card = ∑ p : Fin (k' + 1),
        ∑ s' : Fin (m + k' + 1), ((edgeBdry (sliceAt0 (front p S) s')).card : ℤ) := by
      exact_mod_cast hsum.symm
    rw [e]
    calc ((k' : ℤ) + 1) * ((((k' : ℤ) - 1) * m - 1) * S.card)
        = ∑ p : Fin (k' + 1), (((k' : ℤ) - 1) * m - 1) * S.card := by simp
      _ ≤ _ := Finset.sum_le_sum fun p _ => hper p
  have harith := all_small_arith m s (k' + 1) S.card (by exact_mod_cast hm)
    (by exact_mod_cast hs) (by exact_mod_cast hsm) (by exact_mod_cast (by omega))
    (by exact_mod_cast hR)
  unfold W
  have hk0 : (0 : ℤ) < k' := by exact_mod_cast (show 0 < k' by omega)
  push_cast at harith ⊢
  by_contra hcon
  push Not at hcon
  nlinarith

end Arrangement.ThirdRowWindow
