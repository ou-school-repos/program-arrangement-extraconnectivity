import Arrangement.ThirdRowWindow

/-!
# Shifted slope lemma: arithmetic

`FZ m s x = GZ m x` for `x ≤ R_s = 2m+2+s`, and `GZ m R_s + 3m (x - R_s)` beyond.
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowSlope

open Arrangement.ThirdRowArith Arrangement.ThirdRowWindow

/-- The shifted-slope profile anchored at `R_s = 2m + 2 + s`. -/
def FZ (m s x : ℤ) : ℤ :=
  if x ≤ 2 * m + 2 + s then GZ m x else GZ m (2 * m + 2 + s) + 3 * m * (x - (2 * m + 2 + s))

lemma GZ_p1 (m x : ℤ) (hm : 0 ≤ m) (h : x ≤ m + 1) : GZ m x = x * (x - 1) := by
  unfold GZ; split_ifs <;> first | rfl | (exfalso; omega)

lemma GZ_p2 (m x : ℤ) (h1 : m + 1 ≤ x) (h2 : x ≤ 2 * m + 1) :
    GZ m x = (m + 1) * m + (x - m) * (x - m - 1) := by
  unfold GZ
  by_cases h : x ≤ m + 1
  · have : x = m + 1 := by omega
    subst this
    split_ifs
    ring
  · split_ifs
    rfl

lemma GZ_p3 (m x : ℤ) (h : 2 * m + 2 ≤ x) :
    GZ m x = 2 * m ^ 2 + 4 * m + (x - 2 * m - 2) ^ 2 + 3 * (x - 2 * m - 2) := by
  unfold GZ; split_ifs <;> first | rfl | (exfalso; omega)

/-- Base of the slope split, `R = R_s + 1`: `G(u) + G(v) + 2v ≤ G(R_s) + 3m`, `u + v = R_s + 1`. -/
lemma slope_base (m s u v : ℤ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m)
    (huv : u + v = 2 * m + 3 + s) (hu : 3 * m + 5 ≤ 4 * u) (hv : 1 ≤ v) :
    GZ m u + GZ m v + 2 * v ≤ GZ m (2 * m + 2 + s) + 3 * m := by
  have hT := GZ_p3 m (2 * m + 2 + s) (by omega)
  rw [hT]
  rcases le_or_gt u (m + 1) with h1 | h1
  · rw [GZ_p1 m u (by omega) h1]
    rcases le_or_gt v (2 * m + 1) with h2 | h2
    · rw [GZ_p2 m v (by omega) h2]
      obtain rfl : v = 2 * m + 3 + s - u := by omega
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ 4 * u - 3 * m - 5 by omega) (show (0 : ℤ) ≤ m + 1 - u by omega),
        mul_nonneg (show (0 : ℤ) ≤ u - s - 2 by omega) (show (0 : ℤ) ≤ m + 1 - u by omega),
        mul_nonneg (show (0 : ℤ) ≤ m - s - 3 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
        mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega)]
    · rw [GZ_p3 m v (by omega)]
      obtain rfl : v = 2 * m + 3 + s - u := by omega
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ 4 * u - 3 * m - 5 by omega) (show (0 : ℤ) ≤ s + 1 - u by omega),
        mul_nonneg (show (0 : ℤ) ≤ m - s - 3 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
        mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
        mul_nonneg (show (0 : ℤ) ≤ s + 1 - u by omega) (show (0 : ℤ) ≤ m - s - 3 by omega)]
  · rcases le_or_gt u (2 * m + 1) with h2 | h2
    · rw [GZ_p2 m u (by omega) h2]
      rcases le_or_gt v (m + 1) with h3 | h3
      · rw [GZ_p1 m v (by omega) h3]
        obtain rfl : v = 2 * m + 3 + s - u := by omega
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ u - m - 2 by omega) (show (0 : ℤ) ≤ 2 * m + 1 - u by omega),
          mul_nonneg (show (0 : ℤ) ≤ m - s - 3 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
          mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
          mul_nonneg (show (0 : ℤ) ≤ u - m - 2 by omega) (show (0 : ℤ) ≤ m - s - 3 by omega)]
      · rw [GZ_p2 m v (by omega) (by omega)]
        obtain rfl : v = 2 * m + 3 + s - u := by omega
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ u - m - 2 by omega) (show (0 : ℤ) ≤ m + 1 + s - u by omega),
          mul_nonneg (show (0 : ℤ) ≤ m - s - 3 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
          mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega)]
    · rw [GZ_p3 m u (by omega), GZ_p1 m v (by omega) (by omega)]
      obtain rfl : v = 2 * m + 3 + s - u := by omega
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ u - 2 * m - 2 by omega) (show (0 : ℤ) ≤ 2 * m + 2 + s - u by omega),
        mul_nonneg (show (0 : ℤ) ≤ m - s - 3 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
        mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega)]

lemma FZ_le (m s x : ℤ) (h : x ≤ 2 * m + 2 + s) : FZ m s x = GZ m x := by
  unfold FZ; simp [h]

lemma FZ_gt (m s x : ℤ) (h : 2 * m + 2 + s < x) :
    FZ m s x = GZ m (2 * m + 2 + s) + 3 * m * (x - (2 * m + 2 + s)) := by
  unfold FZ; simp [not_le.mpr h]

/-- One step of `GZ` below `R_s` rises by at most `2m`. -/
lemma GZ_step (m s x : ℤ) (hm : 4 ≤ m) (hs : s + 3 ≤ m) (h0 : 0 ≤ x) (h : x < 2 * m + 2 + s) :
    GZ m (x + 1) - GZ m x ≤ 2 * m := by
  rcases le_or_gt (x + 1) (m + 1) with h1 | h1
  · rw [GZ_p1 m (x + 1) (by omega) h1, GZ_p1 m x (by omega) (by omega)]; nlinarith
  rcases le_or_gt (x + 1) (2 * m + 1) with h2 | h2
  · rw [GZ_p2 m (x + 1) (by omega) h2]
    rcases le_or_gt x (m + 1) with h3 | h3
    · rw [GZ_p1 m x (by omega) h3]
      have : x = m + 1 := by omega
      subst this; nlinarith
    · rw [GZ_p2 m x (by omega) (by omega)]; nlinarith
  · by_cases h4 : x = 2 * m + 1
    · subst h4
      rw [GZ_p3 m (2 * m + 1 + 1) (by omega), GZ_p2 m (2 * m + 1) (by omega) (by omega)]
      nlinarith
    · rw [GZ_p3 m (x + 1) (by omega), GZ_p3 m x (by omega)]
      nlinarith

lemma GZ_mono_step (m s x y : ℤ) (hm : 4 ≤ m) (hs : s + 3 ≤ m) (h0 : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 2 * m + 2 + s) : GZ m y - GZ m x ≤ 2 * m * (y - x) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, y = x + n := ⟨(y - x).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := GZ_step m s (x + n) hm hs (by omega) (by push_cast at hy; omega)
    have h2 := ih (by omega) (by push_cast at hy ⊢; omega)
    push_cast
    rw [← add_assoc]
    nlinarith

lemma G_small_b (m s b : ℤ) (hm : 4 ≤ m) (hb : 1 ≤ b) (hb2 : b ≤ 2 * m + 2 + s) (hsm : s + 3 ≤ m) :
    GZ m b + 2 * b ≤ 3 * m * b := by
  by_cases h1 : b = 1
  · subst h1; rw [GZ_p1 m 1 (by omega) (by omega)]; nlinarith
  · have := GZ_le_loss m b hm (by omega) (by omega)
    split_ifs at this <;> nlinarith

lemma G_big_a (m a : ℤ) (hm : 4 ≤ m) (ha : 3 * m + 5 ≤ 4 * a) (ha2 : a ≤ 3 * m - 1) (b : ℤ)
    (hb : b ≤ 6 * m - a) :
    GZ m a + 2 * b ≤ 3 * m * a := by
  rcases le_or_gt a (m + 1) with h1 | h1
  · rw [GZ_p1 m a (by omega) h1]
    by_cases h4 : m = 4
    · subst h4
      have : a = 5 := by omega
      subst this
      omega
    · have h5 : 5 ≤ m := by omega
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ 4 * a - 3 * m - 5 by omega)
        (show (0 : ℤ) ≤ m + 1 - a by omega),
        mul_nonneg (show (0 : ℤ) ≤ m - 5 by omega) (show (0 : ℤ) ≤ 4 * a - 3 * m - 5 by omega),
        mul_nonneg (show (0 : ℤ) ≤ m - 5 by omega) (show (0 : ℤ) ≤ m + 1 - a by omega),
        mul_nonneg (show (0 : ℤ) ≤ m - 5 by omega) (show (0 : ℤ) ≤ m - 5 by omega)]
  · have := GZ_le_loss m a hm (by omega) ha2
    split_ifs at this
    · nlinarith
    · nlinarith

/-- Split inequality `F(a) + F(b) + 2b ≤ F(R)` for `4a ≥ 3m+5`. -/
lemma slope_split (m s R a : ℤ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m)
    (hR1 : 2 * m + 2 + s < R) (hR2 : R ≤ 6 * m) (ha : 3 * m + 5 ≤ 4 * a) (haR : a < R) :
    FZ m s a + FZ m s (R - a) + 2 * (R - a) ≤ FZ m s R := by
  have hT := GZ_p3 m (2 * m + 2 + s) (by omega)
  rw [FZ_gt m s R hR1]
  by_cases hA : 2 * m + 2 + s < a
  · rw [FZ_gt m s a hA]
    by_cases hB : 2 * m + 2 + s < R - a
    · rw [FZ_gt m s _ hB, hT]
      nlinarith
    · rw [FZ_le m s _ (by omega)]
      have := G_small_b m s (R - a) hm (by omega) (by omega) hsm
      nlinarith
  · rw [FZ_le m s a (by omega)]
    by_cases hB : 2 * m + 2 + s < R - a
    · rw [FZ_gt m s _ hB]
      have := G_big_a m a hm ha (by omega) (R - a) (by omega)
      nlinarith
    · rw [FZ_le m s _ (by omega)]
      have hb' := slope_base m s a (2 * m + 3 + s - a) hm hs hsm (by ring) ha (by omega)
      have hstep := GZ_mono_step m s (2 * m + 3 + s - a) (R - a) hm hsm (by omega) (by omega)
        (by omega)
      nlinarith

end Arrangement.ThirdRowSlope
