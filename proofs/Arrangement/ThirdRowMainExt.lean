import Arrangement.ThirdRowStepExt3
import Arrangement.ThirdRowSlopeExt
import Arrangement.ThirdRowMain

/-!
# Third-row lower bound at `s ∈ {m - 2, m - 1}`: induction from `k = 3`

For `m ≥ 4`, `s ∈ {m-2, m-1}`, `k ≥ 3`, `S ⊆ V(A(k+m,k))` with `2m+2+s ≤ |S|` and `2|S| ≤ |V|`,
the edge boundary has at least `W_s(k)` edges.  The base `k = 3` uses the `k = 2` middle bound
`3m² - 3m = W_s(2) - 2` (`window_two_M0`) and the exact value `W_s(2)` at `|T| = 2m+2+s`
(from the profile `GZ`).
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowMainExt

open Finset Arrangement Arrangement.EdgeSmall Arrangement.EdgeConnectivity
  Arrangement.ThirdRowWindow Arrangement.ThirdRowStep Arrangement.ThirdRowStepExt
  Arrangement.ThirdRowStepExt3 Arrangement.ThirdRowSlopeExt Arrangement.ThirdRowArith
open scoped Classical

lemma all_small_arith_ext (m s k R : ℤ) (hm : 4 ≤ m) (hs : m ≤ s + 2) (hsm : s + 1 ≤ m)
    (hk : 3 ≤ k) (hR : 6 * m ≤ R) :
    (k - 1) * ((2 * m + 2 + s) * k * m - (2 * m ^ 2 + 4 * m + s ^ 2 + 3 * s)) ≤
      k * ((k - 2) * m * R - R) := by
  obtain ⟨u, rfl⟩ : ∃ u, k = 3 + u := ⟨k - 3, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, R = 6 * m + v := ⟨R - 6 * m, by ring⟩
  obtain ⟨w, rfl⟩ : ∃ w, m = 4 + w := ⟨m - 4, by ring⟩
  have hu : 0 ≤ u := by omega
  have hv : 0 ≤ v := by omega
  have hw : 0 ≤ w := by omega
  rcases (by omega : s = 3 + w ∨ s = 2 + w) with rfl | rfl <;>
  nlinarith [mul_nonneg hu hv, mul_nonneg hu hw, mul_nonneg hw hv,
    mul_nonneg (mul_nonneg hu hu) hw, mul_nonneg (mul_nonneg hu hw) hw,
    mul_nonneg (mul_nonneg hw hw) hv, mul_nonneg (mul_nonneg hu hw) hv,
    mul_nonneg hw hw, mul_nonneg hu hu, mul_nonneg (mul_nonneg hu hu) hv,
    mul_nonneg (mul_nonneg hw hw) hw]

theorem all_small_ext (m s k' : ℕ) (hm : 4 ≤ m) (hs : m ≤ s + 2) (hsm : s + 1 ≤ m)
    (hk' : 2 ≤ k')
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
      slice_bdry_ge_ext m k' hm hk' _ ((hsmall p s').trans (by omega))
  have htot : ((k' : ℤ) + 1) * ((((k' : ℤ) - 1) * m - 1) * S.card) ≤
      k' * ((edgeBdry S).card : ℤ) := by
    have e : (k' : ℤ) * (edgeBdry S).card = ∑ p : Fin (k' + 1),
        ∑ s' : Fin (m + k' + 1), ((edgeBdry (sliceAt0 (front p S) s')).card : ℤ) := by
      exact_mod_cast hsum.symm
    rw [e]
    calc ((k' : ℤ) + 1) * ((((k' : ℤ) - 1) * m - 1) * S.card)
        = ∑ p : Fin (k' + 1), (((k' : ℤ) - 1) * m - 1) * S.card := by simp
      _ ≤ _ := Finset.sum_le_sum fun p _ => hper p
  have harith := all_small_arith_ext m s (k' + 1) S.card (by exact_mod_cast hm)
    (by exact_mod_cast hs) (by exact_mod_cast hsm) (by exact_mod_cast (by omega))
    (by exact_mod_cast hR)
  unfold W
  have hk0 : (0 : ℤ) < k' := by exact_mod_cast (show 0 < k' by omega)
  push_cast at harith ⊢
  by_contra hcon
  push Not at hcon
  nlinarith

private lemma slope_wrap_ext (m s j n : ℕ) (hm : 4 ≤ m) (hs : m ≤ s + 2) (hsm : s + 1 ≤ m)
    (hn : n = m + (j + 1 + 2)) (S : Finset (ArrVertex n (j + 1 + 2)))
    (hlo : 2 * m + 2 + s ≤ S.card) (hhi : S.card ≤ 6 * m) :
    W m s (j + 3) ≤ ((edgeBdry S).card : ℤ) := by
  subst hn
  have := bdry_ge_W_slope_ext m s j hm hs hsm S hlo hhi
  have h0 : (0 : ℤ) ≤ ((j : ℤ) * m) * (S.card - (2 * m + 2 + s)) :=
    mul_nonneg (by positivity) (by have : (2 * m + 2 + s : ℤ) ≤ S.card := by exact_mod_cast hlo
                                   linarith)
  linarith

private lemma W_two (m s : ℕ) (hm : 4 ≤ m) (hs : m ≤ s + 2) (hsm : s + 1 ≤ m) :
    W m s 2 - 2 = 3 * (m : ℤ) ^ 2 - 3 * m := by
  rcases (by omega : s = m - 1 ∨ s = m - 2) with h | h
  · have hm1 : ((m - 1 : ℕ) : ℤ) = m - 1 := by omega
    subst h; unfold W; push_cast [hm1]; ring
  · have hm1 : ((m - 2 : ℕ) : ℤ) = m - 2 := by omega
    subst h; unfold W; push_cast [hm1]; ring

lemma two_exact (m s : ℕ) (hm : 4 ≤ m) (hs : m ≤ s + 2) (hsm : s + 1 ≤ m) (n : ℕ)
    (hn : n = m + 2) (T : Finset (ArrVertex n 2)) (hcard : T.card = 2 * m + 2 + s) :
    W m s 2 ≤ ((edgeBdry T).card : ℤ) := by
  subst hn
  have h1 := card_edgeBdry_add_inner T
  have h2 := le_GZ_upto1 m 0 hm T.card (by omega) T rfl
  have h1z : ((edgeBdry T).card : ℤ) + inner2 T = T.card * ((0 + 2) * m) := by
    have := h1
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  rw [hcard] at h1z h2
  unfold GZ at h2
  unfold W
  rcases (by omega : s = m - 1 ∨ s = m - 2) with h | h
  · have hm1 : ((m - 1 : ℕ) : ℤ) = m - 1 := by omega
    subst h
    push_cast [hm1] at h1z h2 ⊢
    split_ifs at h2 <;> first | (exfalso; omega) | nlinarith
  · have hm1 : ((m - 2 : ℕ) : ℤ) = m - 2 := by omega
    subst h
    push_cast [hm1] at h1z h2 ⊢
    split_ifs at h2 <;> first | (exfalso; omega) | nlinarith

/-- The `k = 2` hypotheses of the step at `k = 3`. -/
lemma two_ih (m s : ℕ) (hm : 4 ≤ m) (hs : m ≤ s + 2) (hsm : s + 1 ≤ m) :
    (∀ T : Finset (ArrVertex (2 + m) 2), 2 * m + 2 + s ≤ T.card →
      2 * T.card ≤ (2 + m).descFactorial 2 → W m s 2 - (2 : ℕ) ≤ ((edgeBdry T).card : ℤ)) ∧
    (∀ T : Finset (ArrVertex (2 + m) 2), T.card = 2 * m + 2 + s →
      2 * T.card ≤ (2 + m).descFactorial 2 → W m s 2 ≤ ((edgeBdry T).card : ℤ)) := by
  have e : (2 + m).descFactorial 2 = (2 + m) * (m + 1) := by
    rw [show 2 + m = m + 2 by omega]
    simp [Nat.descFactorial_succ, Nat.mul_comm]
  constructor
  · intro T hlo hhalf
    have := window_two_M0 m hm T (by omega) (e ▸ hhalf)
    have h2 := W_two m s hm hs hsm
    push_cast
    linarith
  · intro T hcard hhalf
    exact two_exact m s hm hs hsm (2 + m) (by omega) T hcard

private lemma small_wrap_ext (m s k' n' : ℕ) (hm : 4 ≤ m) (hs : m ≤ s + 2) (hsm : s + 1 ≤ m)
    (hk' : 2 ≤ k') (hn : n' = m + k') (S : Finset (ArrVertex (n' + 1) (k' + 1)))
    (hR : 6 * m ≤ S.card)
    (hsmall : ∀ (p : Fin (k' + 1)) (s' : Fin (n' + 1)),
      (sliceAt0 (front p S) s').card ≤ 2 * m + 1 + s) :
    W m s (k' + 1) ≤ ((edgeBdry S).card : ℤ) := by
  subst hn
  exact all_small_ext m s k' hm hs hsm hk' S hR hsmall

/-- One induction step, for any middle-slice slack `e` of the previous level. -/
theorem succ_case (m s k' : ℕ) (hm : 4 ≤ m) (hs : m ≤ s + 2) (hsm : s + 1 ≤ m)
    (hk' : 2 ≤ k') (e : ℕ) (he : e = 0 ∨ (k' = 2 ∧ e = 2))
    (ih : ∀ T : Finset (ArrVertex (k' + m) k'), 2 * m + 2 + s ≤ T.card →
      2 * T.card ≤ (k' + m).descFactorial k' → W m s k' - e ≤ ((edgeBdry T).card : ℤ))
    (ihD : ∀ T : Finset (ArrVertex (k' + m) k'), T.card = 2 * m + 2 + s →
      2 * T.card ≤ (k' + m).descFactorial k' → W m s k' ≤ ((edgeBdry T).card : ℤ))
    (S : Finset (ArrVertex (k' + m + 1) (k' + 1))) (hlo : 2 * m + 2 + s ≤ S.card)
    (hhalf : 2 * S.card ≤ (k' + m + 1).descFactorial (k' + 1)) :
    W m s (k' + 1) ≤ ((edgeBdry S).card : ℤ) := by
  by_cases hle : S.card ≤ 6 * m
  · obtain ⟨j, rfl⟩ : ∃ j, k' = j + 2 := ⟨k' - 2, by omega⟩
    exact slope_wrap_ext m s j (j + 2 + m + 1) hm hs hsm (by omega) S hlo hle
  by_cases hbig : ∃ (p : Fin (k' + 1)) (s' : Fin (k' + m + 1)),
      2 * m + 2 + s ≤ (sliceAt0 (front p S) s').card
  · obtain ⟨p, s', hs'⟩ := hbig
    have hhalf' : 2 * S.card ≤ (k' + m + 1) * (k' + m).descFactorial k' := by
      rwa [Nat.succ_descFactorial_succ] at hhalf
    have h := third_window_step_ext m s k' hm hs hsm hk' e he ih ihD (front p S)
      (by rwa [card_front]) ⟨s', hs'⟩
    rwa [card_edgeBdry_front] at h
  · push Not at hbig
    exact small_wrap_ext m s k' (k' + m) hm hs hsm hk' (by omega) S (by omega)
      fun p s' => by have := hbig p s'; omega

/-- **Third-row lower bound at `s ∈ {m-2, m-1}`**, all `k ≥ 3`. -/
theorem third_window_all_ext (m s : ℕ) (hm : 4 ≤ m) (hs : m ≤ s + 2) (hsm : s + 1 ≤ m)
    (k : ℕ) (hk : 3 ≤ k) :
    ∀ n, n = k + m → ∀ S : Finset (ArrVertex n k), 2 * m + 2 + s ≤ S.card →
      2 * S.card ≤ n.descFactorial k → W m s k ≤ ((edgeBdry S).card : ℤ) := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    intro n hn S hlo hhalf
    obtain rfl : n = 2 + m + 1 := by omega
    obtain ⟨h1, h2⟩ := two_ih m s hm hs hsm
    exact succ_case m s 2 hm hs hsm (by omega) 2 (Or.inr ⟨rfl, rfl⟩) h1 h2 S hlo hhalf
  | succ k' hk' ih =>
    intro n hn S hlo hhalf
    obtain rfl : n = k' + m + 1 := by omega
    exact succ_case m s k' hm hs hsm (by omega) 0 (Or.inl rfl)
      (fun U h1 h2 => by have := ih (k' + m) rfl U h1 h2; simpa using this)
      (fun U h1 h2 => ih (k' + m) rfl U (by omega) h2) S hlo hhalf

end Arrangement.ThirdRowMainExt
