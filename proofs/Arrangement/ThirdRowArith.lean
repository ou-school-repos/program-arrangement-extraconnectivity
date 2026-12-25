import Mathlib

/-!
# Arithmetic of the third-row profile lemma

`GZ m x` is the target profile: `P(x)` up to `2m+1` and `T(x - 2m - 2)` beyond.  For
`R = 2m + 2 + t` (`1 ≤ t ≤ m - 3`) and a proper split `R = a + b`, the deficit
`GZ R - GZ a - GZ b - 2b` is nonnegative except at `a = m + 1` (where it is `-2`) and `a = b`-type
degenerate cases are not needed.  Each regime is an explicit product-plus-constant.
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowArith

/-- Target profile as an integer function of the size. -/
def GZ (m x : ℤ) : ℤ :=
  if x ≤ 2 * m + 1 then
    (if x ≤ m + 1 then x * (x - 1) else (m + 1) * m + (x - m) * (x - m - 1))
  else 2 * m ^ 2 + 4 * m + (x - 2 * m - 2) ^ 2 + 3 * (x - 2 * m - 2)

/-- Deficit at `a = m + 1`. -/
theorem deficit_mid (m t : ℤ) (hm : 4 ≤ m) (ht : 1 ≤ t) (htm : t + 3 ≤ m) :
    GZ m (2 * m + 2 + t) - GZ m (m + 1) - GZ m (2 * m + 2 + t - (m + 1))
      - 2 * (2 * m + 2 + t - (m + 1)) = -2 := by
  unfold GZ
  split_ifs <;> first | (exfalso; omega) | ring

private lemma r1 (m t a : ℤ) (_hm : 4 ≤ m) (htm : t + 3 ≤ m) (ha : t + 3 ≤ a) (h1 : a ≤ m) :
    0 ≤ (2 * m ^ 2 + 4 * m + t ^ 2 + 3 * t) - a * (a - 1)
      - ((m + 1) * m + (2 * m + 2 + t - a - m) * (2 * m + 2 + t - a - m - 1))
      - 2 * (2 * m + 2 + t - a) := by
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ a - t - 3 by omega) (show (0 : ℤ) ≤ m - a by omega)]

private lemma r3 (m t a : ℤ) (_hm : 4 ≤ m) (ht : 1 ≤ t) (h2 : m + 2 ≤ a) (h3 : a ≤ m + 1 + t) :
    0 ≤ (2 * m ^ 2 + 4 * m + t ^ 2 + 3 * t) - ((m + 1) * m + (a - m) * (a - m - 1))
      - ((m + 1) * m + (2 * m + 2 + t - a - m) * (2 * m + 2 + t - a - m - 1))
      - 2 * (2 * m + 2 + t - a) := by
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ a - m - 2 by omega)
    (show (0 : ℤ) ≤ m + 1 + t - a by omega)]

private lemma r4 (m t a : ℤ) (hm : 4 ≤ m) (ht : 1 ≤ t) (h3 : m + 1 + t ≤ a) (h4 : a ≤ 2 * m + 1) :
    0 ≤ (2 * m ^ 2 + 4 * m + t ^ 2 + 3 * t) - ((m + 1) * m + (a - m) * (a - m - 1))
      - ((2 * m + 2 + t - a) * (2 * m + 2 + t - a - 1)) - 2 * (2 * m + 2 + t - a) := by
  by_cases h : a = m + 1 + t
  · subst h
    nlinarith
  · nlinarith [mul_nonneg (show (0 : ℤ) ≤ a - m - 2 - t by omega)
      (show (0 : ℤ) ≤ 2 * m + 1 - a by omega)]

private lemma r5 (m t a : ℤ) (h4 : 2 * m + 2 ≤ a) (hb : a ≤ 2 * m + 1 + t) :
    0 ≤ (2 * m ^ 2 + 4 * m + t ^ 2 + 3 * t)
      - (2 * m ^ 2 + 4 * m + (a - 2 * m - 2) ^ 2 + 3 * (a - 2 * m - 2))
      - ((2 * m + 2 + t - a) * (2 * m + 2 + t - a - 1)) - 2 * (2 * m + 2 + t - a) := by
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 * m + 2 + t - a by omega)
    (show (0 : ℤ) ≤ a - 2 * m - 2 + 1 by omega)]

/-- The regimes `a ≠ m + 1`, `a ≥ t + 3`, `1 ≤ b`. -/
theorem deficit_nonneg (m t a : ℤ) (hm : 4 ≤ m) (ht : 1 ≤ t) (htm : t + 3 ≤ m)
    (ha : t + 3 ≤ a) (hb : a ≤ 2 * m + 1 + t) (hne : a ≠ m + 1) :
    0 ≤ GZ m (2 * m + 2 + t) - GZ m a - GZ m (2 * m + 2 + t - a) - 2 * (2 * m + 2 + t - a) := by
  unfold GZ
  split_ifs <;>
    first
    | (exfalso; omega)
    | (have := r1 m t a hm htm ha (by omega); linarith)
    | (have := r3 m t a hm ht (by omega) (by omega); linarith)
    | (have := r4 m t a hm ht (by omega) (by omega); linarith)
    | (have := r5 m t a (by omega) hb; linarith)

/-- `deficit_mid` for the extended range `t ≤ m - 1` (`R ≤ 3m + 1`). -/
theorem deficit_mid_ext (m t : ℤ) (hm : 4 ≤ m) (ht : 1 ≤ t) (htm : t + 1 ≤ m) :
    GZ m (2 * m + 2 + t) - GZ m (m + 1) - GZ m (2 * m + 2 + t - (m + 1))
      - 2 * (2 * m + 2 + t - (m + 1)) = -2 := by
  unfold GZ
  split_ifs <;> first | (exfalso; omega) | ring

/-- `deficit_nonneg` for the extended range `t ≤ m - 1` (`R ≤ 3m + 1`). -/
theorem deficit_nonneg_ext (m t a : ℤ) (hm : 4 ≤ m) (ht : 1 ≤ t) (htm : t + 1 ≤ m)
    (ha : t + 3 ≤ a) (hb : a ≤ 2 * m + 1 + t) (hne : a ≠ m + 1) :
    0 ≤ GZ m (2 * m + 2 + t) - GZ m a - GZ m (2 * m + 2 + t - a) - 2 * (2 * m + 2 + t - a) := by
  unfold GZ
  split_ifs <;>
    first
    | (exfalso; omega)
    | (have := r1 m t a hm (by omega) ha (by omega); linarith)
    | (have := r3 m t a hm ht (by omega) (by omega); linarith)
    | (have := r4 m t a hm ht (by omega) (by omega); linarith)
    | (have := r5 m t a (by omega) hb; linarith)

end Arrangement.ThirdRowArith
