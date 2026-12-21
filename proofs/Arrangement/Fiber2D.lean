import Mathlib

/-!
# 2D-fiber inequality at zero slice excess

A 2D fiber of a vertex set has `r` points with projection sizes `a = |π_q|`, `b = |π_p|`, so
`max a b ≤ r ≤ a * b`.  Its sum-of-projections excess is `δ = a + b - σ₂ r`, where `σ₂ r` is the
least `s` with `⌊s²/4⌋ ≥ r`.  When `δ = 0` (so `s = a + b`), the line-hole count `a * b - r` of the
fiber is at most the defect `r - b`: equivalently `a * b + b ≤ 2 * r`.
Equality occurs only at the 3-point corner `a = b = 2`, `r = 3`.
-/

namespace Arrangement

theorem fiber2d_zero_excess (a b r : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : r ≤ a * b)
    (hbr : b ≤ r) (h1 : r ≤ (a + b) ^ 2 / 4) (h2 : (a + b - 1) ^ 2 / 4 < r) :
    a * b + b ≤ 2 * r := by
  by_cases hs : a + b ≤ 5
  · have ha4 : a ≤ 4 := by omega
    have hb4 : b ≤ 4 := by omega
    interval_cases a <;> interval_cases b <;> simp_all <;> omega
  · push Not at hs
    have hx : (a + b - 1) ^ 2 + 1 ≤ 4 * r := by
      have hd := Nat.div_add_mod ((a + b - 1) ^ 2) 4
      have hm := Nat.mod_lt ((a + b - 1) ^ 2) (show 0 < 4 by norm_num)
      omega
    have hsub : (a + b - 1 : ℕ) = a + b - 1 := rfl
    have hz : (4 : ℤ) * r ≥ ((a : ℤ) + b - 1) ^ 2 + 1 := by
      have : ((a + b - 1 : ℕ) : ℤ) = (a : ℤ) + b - 1 := by omega
      have h := hx
      have h' : (((a + b - 1) ^ 2 + 1 : ℕ) : ℤ) ≤ ((4 * r : ℕ) : ℤ) := by exact_mod_cast h
      push_cast [this] at h'
      linarith
    have hamgm : (4 : ℤ) * b * (a + 1) ≤ ((a : ℤ) + b + 1) ^ 2 := by
      nlinarith [sq_nonneg ((a : ℤ) + 1 - b)]
    have hs6 : (6 : ℤ) ≤ (a : ℤ) + b := by exact_mod_cast hs
    have goalZ : (a : ℤ) * b + b ≤ 2 * r := by
      nlinarith [hz, hamgm, hs6]
    exact_mod_cast goalZ

end Arrangement
