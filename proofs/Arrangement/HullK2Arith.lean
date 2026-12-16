import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Convexity of `⌊t²/4⌋`

Pure arithmetic for the general `k = 2` hull: `G t = t*t/4` is convex on `ℕ`,
which turns a secant bound at the right endpoint into one at every interior
point.
-/

namespace Arrangement

/-- `G t = ⌊t²/4⌋`, the maximum product `a*b` with `a + b = t`. -/
def G (t : ℕ) : ℕ := t * t / 4

lemma G_succ (t : ℕ) : G (t + 1) = G t + (t + 1) / 2 := by
  unfold G
  obtain ⟨x, rfl | rfl⟩ := Nat.even_or_odd' t
  · have h1 : (2 * x + 1) * (2 * x + 1) = 4 * (x * x + x) + 1 := by ring
    have h2 : 2 * x * (2 * x) = 4 * (x * x) := by ring
    rw [h1, h2]
    generalize x * x = q
    omega
  · have h1 : (2 * x + 1 + 1) * (2 * x + 1 + 1) = 4 * (x * x + 2 * x + 1) := by ring
    have h2 : (2 * x + 1) * (2 * x + 1) = 4 * (x * x + x) + 1 := by ring
    rw [h1, h2]
    generalize x * x = q
    omega

lemma G_mono (a s : ℕ) (h : a ≤ s) : G a ≤ G s := by
  unfold G
  exact Nat.div_le_div_right (Nat.mul_le_mul h h)

/-- Upper secant piece: `G s - G a ≤ (s - a) * (s / 2)`. -/
lemma G_sub_le (a s : ℕ) (h : a ≤ s) : G s - G a ≤ (s - a) * (s / 2) := by
  induction s, h using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    rw [G_succ]
    have hmono : s / 2 ≤ (s + 1) / 2 := Nat.div_le_div_right (by omega)
    have h1 : (s + 1 - a) * ((s + 1) / 2) =
        (s - a) * ((s + 1) / 2) + (s + 1) / 2 := by
      have : s + 1 - a = (s - a) + 1 := by omega
      rw [this]; ring
    have h2 : (s - a) * (s / 2) ≤ (s - a) * ((s + 1) / 2) :=
      Nat.mul_le_mul_left _ hmono
    have hGm : G a ≤ G s := by
      have := G_mono a s hs
      omega
    omega

/-- Lower secant piece: `(b - s) * (s / 2) ≤ G b - G s`. -/
lemma sub_mul_le_G_sub (s b : ℕ) (h : s ≤ b) : (b - s) * (s / 2) ≤ G b - G s := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [G_succ]
    have hmono : s / 2 ≤ (b + 1) / 2 := Nat.div_le_div_right (by omega)
    have h1 : (b + 1 - s) * (s / 2) = (b - s) * (s / 2) + s / 2 := by
      have : b + 1 - s = (b - s) + 1 := by omega
      rw [this]; ring
    have hGm : G s ≤ G b := G_mono s b hb
    omega

/-- Convexity of `G`: the secant slope from `a` to `s` is at most the one from
`a` to `b`, for `a ≤ s ≤ b`. -/
lemma G_secant (a s b : ℕ) (h1 : a ≤ s) (h2 : s ≤ b) :
    (G s - G a) * (b - a) ≤ (G b - G a) * (s - a) := by
  have hA := G_sub_le a s h1
  have hB := sub_mul_le_G_sub s b h2
  have hsa := G_mono a s h1
  have hsb := G_mono s b h2
  set c := s / 2
  set A := G s - G a with hAdef
  set B := G b - G s with hBdef
  have hsplit : G b - G a = A + B := by omega
  have hba : b - a = (s - a) + (b - s) := by omega
  rw [hsplit, hba]
  have e1 : A * (b - s) ≤ (s - a) * c * (b - s) := Nat.mul_le_mul_right _ hA
  have e2 : (s - a) * ((b - s) * c) ≤ (s - a) * B := Nat.mul_le_mul_left _ hB
  nlinarith [e1, e2]

/-- If the secant to the right endpoint is bounded by `μ`, so is every interior
secant. -/
lemma G_sub_le_mul_of_endpoint {a s b μ : ℕ} (h1 : a ≤ s) (h2 : s ≤ b)
    (hμ : G b - G a ≤ μ * (b - a)) : G s - G a ≤ μ * (s - a) := by
  by_cases hsa : s = a
  · subst hsa; simp
  by_cases hba : b = a
  · omega
  have hpos : 0 < b - a := by omega
  have hsec := G_secant a s b h1 h2
  have : (G s - G a) * (b - a) ≤ (μ * (s - a)) * (b - a) := by
    calc (G s - G a) * (b - a) ≤ (G b - G a) * (s - a) := hsec
      _ ≤ (μ * (b - a)) * (s - a) := Nat.mul_le_mul_right _ hμ
      _ = (μ * (s - a)) * (b - a) := by ring
  exact Nat.le_of_mul_le_mul_right this hpos

end Arrangement
