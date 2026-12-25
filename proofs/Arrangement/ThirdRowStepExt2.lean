import Arrangement.ThirdRowStepExt

/-!
# Third-row window step at `s ∈ {m - 2, m - 1}`: arithmetic

`W m s (j + 2) = 3 (j + 1) m² + (j - 3) m + 2` for `s = m - 1` and `3 (j + 1) m² - 3 m + 2` for
`s = m - 2`.  `e` is the slack of the middle-slice bound (`e = 2` only at `k' = 2`).
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowStepExt2

open Finset Arrangement Arrangement.ThirdRowWindow
open scoped Classical

private lemma Wform (m s j : ℕ) (hm : 4 ≤ m) (hs : m ≤ s + 2) (hsm : s + 1 ≤ m) :
    (s = m - 1 ∧ (W m s (j + 2) : ℤ) = 3 * (j + 1) * m ^ 2 + ((j : ℤ) - 3) * m + 2) ∨
    (s = m - 2 ∧ (W m s (j + 2) : ℤ) = 3 * (j + 1) * m ^ 2 - 3 * m + 2) := by
  rcases (by omega : s = m - 1 ∨ s = m - 2) with h | h
  · left
    refine ⟨h, ?_⟩
    have hm1 : ((m - 1 : ℕ) : ℤ) = m - 1 := by omega
    subst h
    unfold W; push_cast [hm1]; ring
  · right
    refine ⟨h, ?_⟩
    have hm1 : ((m - 2 : ℕ) : ℤ) = m - 2 := by omega
    subst h
    unfold W; push_cast [hm1]; ring

variable (m s j e : ℕ) (hm : 4 ≤ m) (hs : m ≤ s + 2) (hsm : s + 1 ≤ m)
  (he : e = 0 ∨ (j = 0 ∧ e = 2))

include hm hs hsm he

lemma ar1e : (m : ℤ) * (2 * m + 2 + s) + 3 * e ≤ 2 * W m s (j + 2) := by
  have hm' : (4 : ℤ) ≤ m := by exact_mod_cast hm
  have hj : (0 : ℤ) ≤ j := by positivity
  have hmm : (0 : ℤ) ≤ m * m := by nlinarith
  have hjm : (0 : ℤ) ≤ j * m := by positivity
  have hjmm : (0 : ℤ) ≤ j * (m * m) := by positivity
  have he' : (e : ℤ) = 0 ∨ (e : ℤ) = 2 := by
    rcases he with h | ⟨_, h⟩ <;> [left; right] <;> exact_mod_cast h
  rcases Wform m s j hm hs hsm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hs' : (s : ℤ) = m - 1 := by omega
    rw [h2, hs']
    rcases he' with h | h <;> rw [h] <;> nlinarith
  · have hs' : (s : ℤ) = m - 2 := by omega
    rw [h2, hs']
    rcases he' with h | h <;> rw [h] <;> nlinarith

omit he in
lemma ar2e (hj1 : 1 ≤ j) (_he0 : e = 0) : (m : ℤ) * (2 * m + 2 + s) ≤ W m s (j + 2) := by
  have hm' : (4 : ℤ) ≤ m := by exact_mod_cast hm
  have hj : (1 : ℤ) ≤ j := by exact_mod_cast hj1
  have hmm : (0 : ℤ) ≤ m * m := by nlinarith
  rcases Wform m s j hm hs hsm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hs' : (s : ℤ) = m - 1 := by omega
    rw [h2, hs']
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ j - 1 by omega) hmm, mul_nonneg (show (0 : ℤ) ≤ j - 1 by omega) (show (0 : ℤ) ≤ m by omega)]
  · have hs' : (s : ℤ) = m - 2 := by omega
    rw [h2, hs']
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ j - 1 by omega) hmm, mul_nonneg (show (0 : ℤ) ≤ j - 1 by omega) (show (0 : ℤ) ≤ m by omega)]

lemma ar3e : (e : ℤ) ≤ W m s (j + 2) := by
  have hm' : (4 : ℤ) ≤ m := by exact_mod_cast hm
  have hj : (0 : ℤ) ≤ j := by positivity
  have hmm : (0 : ℤ) ≤ m * m := by nlinarith
  have he' : (e : ℤ) ≤ 2 := by rcases he with h | ⟨_, h⟩ <;> subst h <;> norm_num
  rcases Wform m s j hm hs hsm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]; nlinarith [mul_nonneg hj hmm, mul_nonneg hj (show (0 : ℤ) ≤ m by omega)]
  · rw [h2]; nlinarith [mul_nonneg hj hmm, mul_nonneg hj (show (0 : ℤ) ≤ m by omega)]

lemma ar4e : (m : ℤ) * (2 * m + 2 + s) + 2 * e ≤ W m s (j + 2) + m * (m + 1) := by
  have hm' : (4 : ℤ) ≤ m := by exact_mod_cast hm
  have hj : (0 : ℤ) ≤ j := by positivity
  have hmm : (0 : ℤ) ≤ m * m := by nlinarith
  have he' : (e : ℤ) = 0 ∨ (e : ℤ) = 2 := by
    rcases he with h | ⟨_, h⟩ <;> [left; right] <;> exact_mod_cast h
  rcases Wform m s j hm hs hsm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hs' : (s : ℤ) = m - 1 := by omega
    rw [h2, hs']
    rcases he' with h | h <;> rw [h] <;> nlinarith [mul_nonneg hj hmm, mul_nonneg hj (show (0 : ℤ) ≤ m by omega)]
  · have hs' : (s : ℤ) = m - 2 := by omega
    rw [h2, hs']
    rcases he' with h | h <;> rw [h] <;> nlinarith [mul_nonneg hj hmm, mul_nonneg hj (show (0 : ℤ) ≤ m by omega)]

lemma ar5e : (m : ℤ) * (2 * m + 2 + s) + e ≤ 3 * ((m + 1) * m) := by
  have hm' : (4 : ℤ) ≤ m := by exact_mod_cast hm
  have he' : (e : ℤ) ≤ 2 := by rcases he with h | ⟨_, h⟩ <;> subst h <;> norm_num
  have hs' : (s : ℤ) ≤ m - 1 := by omega
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ m by omega) (show (0 : ℤ) ≤ m - 1 - s by omega)]

omit he in
lemma ar6e (N : ℕ) (hN : (m + j + 2) * ((m + 1) * (j + 1)) ≤ N) :
    W m s (j + 2) + m * (2 * m + 2 + s) + ((m : ℤ) - 3) * (2 * m + 1 + s) ≤ m * (N : ℤ) := by
  have hm' : (4 : ℤ) ≤ m := by exact_mod_cast hm
  have hj : (0 : ℤ) ≤ j := by positivity
  have hN' : ((m : ℤ) + j + 2) * (((m : ℤ) + 1) * (j + 1)) ≤ N := by exact_mod_cast hN
  have hmN : (m : ℤ) * (((m : ℤ) + j + 2) * (((m : ℤ) + 1) * (j + 1))) ≤ m * N :=
    mul_le_mul_of_nonneg_left hN' (by omega)
  have hmm : (0 : ℤ) ≤ m * m := by nlinarith
  rcases Wform m s j hm hs hsm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hs' : (s : ℤ) = m - 1 := by omega
    rw [h2, hs']
    nlinarith [mul_nonneg hj hmm, mul_nonneg hj (show (0 : ℤ) ≤ m by omega),
      mul_nonneg (mul_nonneg hj hmm) (show (0 : ℤ) ≤ m by omega),
      mul_nonneg hmm (show (0 : ℤ) ≤ m - 4 by omega), mul_nonneg (mul_nonneg hj hj) hmm]
  · have hs' : (s : ℤ) = m - 2 := by omega
    rw [h2, hs']
    nlinarith [mul_nonneg hj hmm, mul_nonneg hj (show (0 : ℤ) ≤ m by omega),
      mul_nonneg (mul_nonneg hj hmm) (show (0 : ℤ) ≤ m by omega),
      mul_nonneg hmm (show (0 : ℤ) ≤ m - 4 by omega), mul_nonneg (mul_nonneg hj hj) hmm]

omit he in
lemma ar7e (F : ℕ) (hF : (m + 1) * m * (j + 1) ≤ F) :
    W m s (j + 2) + m * (2 * m + 2 + s) ≤ 6 * (F : ℤ) := by
  have hm' : (4 : ℤ) ≤ m := by exact_mod_cast hm
  have hj : (0 : ℤ) ≤ j := by positivity
  have hF' : ((m : ℤ) + 1) * m * (j + 1) ≤ F := by exact_mod_cast hF
  have hmm : (0 : ℤ) ≤ m * m := by nlinarith
  rcases Wform m s j hm hs hsm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hs' : (s : ℤ) = m - 1 := by omega
    rw [h2, hs']
    nlinarith [mul_nonneg hj hmm, mul_nonneg hj (show (0 : ℤ) ≤ m by omega)]
  · have hs' : (s : ℤ) = m - 2 := by omega
    rw [h2, hs']
    nlinarith [mul_nonneg hj hmm, mul_nonneg hj (show (0 : ℤ) ≤ m by omega)]

omit he in
lemma ar8e (X N : ℕ) (hN : N = (m + 2) * (m + 1))
    (h1 : (m + 1) * (N - (2 * m + 1 + s)) + 2 * (2 * m + 2 + s) ≤ X)
    (h2 : 2 * X ≤ (m + 3) * N) : False := by
  have hle : 2 * m + 1 + s ≤ N := by subst hN; nlinarith
  have hm' : (4 : ℤ) ≤ m := by exact_mod_cast hm
  have hs' : (s : ℤ) ≤ m - 1 := by omega
  zify [hle] at h1 h2
  have hNz : (N : ℤ) = (m + 2) * (m + 1) := by exact_mod_cast hN
  rw [hNz] at h1 h2
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
    mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m * m by nlinarith),
    mul_nonneg (show (0 : ℤ) ≤ m by omega) (show (0 : ℤ) ≤ m - 1 - s by omega)]

end Arrangement.ThirdRowStepExt2
