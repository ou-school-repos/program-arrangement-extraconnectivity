import Arrangement.ThirdRowProfile
import Arrangement.A2ExtraCuts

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
lemma k2_core (m s q t : ℤ) (hm : 4 ≤ m) (_hs : 1 ≤ s) (hsm : s + 3 ≤ m) (hq : 2 ≤ q)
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
have boundary at least `W_s(2)`, for `1 ≤ s ≤ m-3`. -/
theorem window_two_third (m s : ℕ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m)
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

end Arrangement.ThirdRowWindow
