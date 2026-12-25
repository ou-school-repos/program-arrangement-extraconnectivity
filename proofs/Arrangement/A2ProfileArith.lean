import Mathlib.Tactic

/-!
# The `A(n,2)` edge profile: arithmetic of row filling

`gq n q t` is `W = Σ r_i² + Σ c_j²` for the row-filled zero-diagonal matrix
with `q` full rows and `t` further ones. The two theorems here are the
induction step of the profile theorem: deleting the first index loses at most
`g_n(R) - g_{n-1}(R - a - f)`.
-/

set_option autoImplicit false

namespace Arrangement.A2Profile

/-- Sum of squared line sums of the row-filled matrix, `0 ≤ t ≤ n - 2`. -/
def gq (n q t : ℤ) : ℤ :=
  q * ((n - 1) ^ 2 + 1) + (n - 2) * q ^ 2 + t ^ 2 + (2 * q - 1) * t +
    2 * min t (n - 1 - q)

/-- Induction step when the largest row sum `a` is at most `n - 2`. -/
theorem step_short (n q t a p : ℤ) (hn : 4 ≤ n) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (ht2 : t ≤ n - 2) (ha : a ≤ n - 2) (hqa : q ≤ a) (ha1 : 1 ≤ a)
    (hp : p ≤ n) (haR : a ≤ q * (n - 1) + t) (hR : q * (n - 1) + t ≤ n * (a - 1) + p)
    (hhalf : 2 * (q * (n - 1) + t) ≤ n * (n - 1)) :
    ∃ q' t' : ℤ, 0 ≤ q' ∧ 0 ≤ t' ∧ t' < n - 2 ∧
      q' * (n - 2) + t' = q * (n - 1) + t - a ∧
      gq (n - 1) q' t' +
          (a ^ 2 - a + 2 * (q * (n - 1) + t) - 2 * max 0 (a + p - n)) ≤
        gq n q t := by
  have hmax : max 0 (q * (n - 1) + t - (n - 1) * a) ≤ max 0 (a + p - n) :=
    max_le_max le_rfl (by nlinarith)
  rcases lt_or_eq_of_le hqa with hlt | heq
  · obtain ⟨e, he⟩ : ∃ e, e = a - q := ⟨_, rfl⟩
    have ha' : a = q + e := by omega
    subst ha'
    have he1 : 1 ≤ e := by omega
    rcases lt_or_ge t e with hte | hte
    · have hq1 : 1 ≤ q := by
        by_contra h
        have hq0 : q = 0 := by omega
        rw [hq0] at haR
        omega
      refine ⟨q - 1, n - 2 - e + t, by omega, by omega, by omega, by ring, ?_⟩
      have hm0 : (0 : ℤ) ≤ max 0 (q + e + p - n) := le_max_left _ _
      have h1 : min t (n - 1 - q) = t := min_eq_left (by omega)
      have h2 : n - 1 - 1 - (q - 1) = n - 1 - q := by ring
      have key : gq n q t - gq (n - 1) (q - 1) (n - 2 - e + t) -
            ((q + e) ^ 2 - (q + e) + 2 * (q * (n - 1) + t)) =
          2 * ((n - 2 - e + t - min (n - 2 - e + t) (n - 1 - q)) -
            (e ^ 2 - e * n - e * t + 2 * e + n * t + q - 2 * t - 1)) := by
        unfold gq
        rw [h1, h2]
        ring
      have main : 0 ≤ (n - 2 - e + t - min (n - 2 - e + t) (n - 1 - q)) -
          (e ^ 2 - e * n - e * t + 2 * e + n * t + q - 2 * t - 1) := by
        have hen : 0 ≤ n - 2 - e := by omega
        rcases le_total (n - 2 - e + t) (n - 1 - q) with h | h
        · rw [min_eq_left h]
          nlinarith [mul_nonneg (show (0 : ℤ) ≤ e - 1 - t by omega) hen]
        · rw [min_eq_right h]
          nlinarith [mul_nonneg (show (0 : ℤ) ≤ e - 1 - t by omega)
            (show (0 : ℤ) ≤ n - e - 3 by omega)]
      linarith
    · refine ⟨q, t - e, hq, by omega, by omega, by ring, ?_⟩
      have hm1 : (0 : ℤ) ≤ max 0 (q + e + p - n) := le_max_left _ _
      have h1 : min t (n - 1 - q) = t - max 0 (q + t - n + 1) := by omega
      have h2 : min (t - e) (n - 1 - 1 - q) =
          t - e - max 0 (q + t - n + 1 - e + 1) := by omega
      have key : gq n q t - gq (n - 1) q (t - e) -
            ((q + e) ^ 2 - (q + e) + 2 * (q * (n - 1) + t)) =
          2 * ((t - e) * (e - 1) -
            (max 0 (q + t - n + 1) - max 0 (q + t - n + 1 - e + 1))) := by
        unfold gq
        rw [h1, h2]
        ring
      have main : max 0 (q + t - n + 1) - max 0 (q + t - n + 1 - e + 1) ≤
          (t - e) * (e - 1) := by
        rcases eq_or_lt_of_le hte with h | h
        · have h0 : (t - e) * (e - 1) = 0 := by rw [← h]; ring
          omega
        · have : e - 1 ≤ (t - e) * (e - 1) :=
            le_mul_of_one_le_left (by omega) (by omega)
          omega
      linarith
  · subst heq
    have ht3 : t ≤ n - 3 := by
      by_contra h
      have htn : t = n - 2 := by omega
      have han : q = n - 2 := by
        by_contra h'
        have : q ≤ n - 3 := by omega
        nlinarith
      subst han
      nlinarith
    refine ⟨q, t, hq, ht, by omega, by ring, ?_⟩
    have hm : max 0 (q * (n - 1) + t - (n - 1) * q) = t := by
      rw [show q * (n - 1) + t - (n - 1) * q = t by ring]
      exact max_eq_right ht
    rw [hm] at hmax
    have key : gq n q t - gq (n - 1) q t -
          (q ^ 2 - q + 2 * (q * (n - 1) + t) - 2 * t) =
        2 * (min t (n - 1 - q) - min t (n - 1 - 1 - q)) := by
      unfold gq
      ring
    have main : min t (n - 1 - 1 - q) ≤ min t (n - 1 - q) := by omega
    linarith

/-- Induction step when the largest row sum is `n - 1`, shared by `p` rows. -/
theorem step_full (n q t p : ℤ) (hn : 5 ≤ n) (ht : 0 ≤ t)
    (ht2 : t ≤ n - 2) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hhalf : 2 * (q * (n - 1) + t) ≤ n * (n - 1)) :
    ∃ q' t' : ℤ, 0 ≤ q' ∧ 0 ≤ t' ∧ t' < n - 2 ∧
      q' * (n - 2) + t' = q * (n - 1) + t - (n - 1) - (p - 1) ∧
      gq (n - 1) q' t' +
          ((n - 1) ^ 2 - (n - 1) + (p - 1) ^ 2 + (2 * n - 3) * (p - 1) +
            2 * (q * (n - 1) + t) - 2 * (p - 1)) ≤
        gq n q t := by
  have h2q : 2 * q ≤ n := by
    by_contra h
    nlinarith
  obtain ⟨m, hm⟩ : ∃ m, m = q - p := ⟨_, rfl⟩
  have hp' : p = q - m := by omega
  subst hp'
  have hm0 : 0 ≤ m := by omega
  have hmn : m ≤ n - 4 := by omega
  rcases lt_or_ge (t + m) (n - 2) with h | h
  · refine ⟨q - 1, t + m, by omega, by omega, h, by ring, ?_⟩
    have h2 : n - 1 - 1 - (q - 1) = n - 1 - q := by ring
    have key : gq n q t - gq (n - 1) (q - 1) (t + m) -
          ((n - 1) ^ 2 - (n - 1) + (q - m - 1) ^ 2 + (2 * n - 3) * (q - m - 1) +
            2 * (q * (n - 1) + t) - 2 * (q - m - 1)) =
        2 * (m * (n - 2 - m - t) -
          (min (t + m) (n - 1 - q) - min t (n - 1 - q))) := by
      unfold gq
      rw [h2]
      ring
    have h3 : min (t + m) (n - 1 - q) - min t (n - 1 - q) ≤ m := by omega
    have h4 : m ≤ m * (n - 2 - m - t) := le_mul_of_one_le_right hm0 (by omega)
    linarith
  · obtain ⟨s, hs⟩ : ∃ s, s = t + m - (n - 2) := ⟨_, rfl⟩
    refine ⟨q, s, by omega, by omega, by omega, by rw [hs]; ring, ?_⟩
    have key : gq n q t - gq (n - 1) q s -
          ((n - 1) ^ 2 - (n - 1) + (q - m - 1) ^ 2 + (2 * n - 3) * (q - m - 1) +
            2 * (q * (n - 1) + t) - 2 * (q - m - 1)) =
        2 * (s * (n - 3 - m) - n + q + 1 +
          (min t (n - 1 - q) - min s (n - 1 - 1 - q))) := by
      have ht' : t = s + (n - 2) - m := by omega
      unfold gq
      rw [ht']
      ring
    have h3 : min s (n - 1 - 1 - q) ≤ s := min_le_left _ _
    have h4 : 0 ≤ s * (n - 4 - m) := mul_nonneg (by omega) (by omega)
    have h5 : s * (n - 3 - m) = s * (n - 4 - m) + s := by ring
    rcases le_total t (n - 1 - q) with h1 | h1
    · rw [min_eq_left h1] at key
      omega
    · rw [min_eq_right h1] at key
      omega

end Arrangement.A2Profile
