import Arrangement.HullK2Rect
import Arrangement.LevRudnevSigma

/-!
# The semi-cube plateau for `K = 2`

`M = (s+1)^i s^(2-i)` with `i < 2`, i.e. `s²` or `s(s+1)`. On `M - s ≤ g < M`
the `g`-extra connectivity of `A(n,2)` is constant. No slack hypothesis is
needed beyond `M ≤ G n`; together with `kappa_semicube_plateau` this gives the
plateau for all `K ≥ 2` (at large slack).
-/

namespace Arrangement

open ExtraConnectivity

lemma sStar_semicube {s i r : ℕ} (hs : 1 ≤ s) (hi : i < 2)
    (h1 : (s + 1) ^ i * s ^ (2 - i) - s < r) (h2 : r ≤ (s + 1) ^ i * s ^ (2 - i)) :
    sStar r = 2 * s + i := by
  have hM : (s + 1) ^ i * s ^ (2 - i) = s * s + i * s := by
    interval_cases i <;> simp <;> ring
  rw [hM] at h1 h2
  have hsq : s ≤ s * s := Nat.le_mul_self s
  apply le_antisymm
  · apply sStar_min
    interval_cases i <;> nlinarith
  · by_contra hc
    have h3 := sStar_spec r
    have h4 : sStar r ≤ 2 * s + i - 1 := by omega
    have h5 := le_trans h3 (Nat.mul_le_mul h4 h4)
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
    interval_cases i
    · rw [show 2 * (u + 1) + 0 - 1 = 2 * u + 1 by omega] at h5
      have : (u + 1) * (u + 1) + 0 * (u + 1) - (u + 1) = u * u + u := by
        rw [Nat.zero_mul, Nat.add_zero, Nat.sub_eq_iff_eq_add (Nat.le_mul_self _)]; ring
      rw [this] at h1
      nlinarith
    · rw [show 2 * (u + 1) + 1 - 1 = 2 * u + 2 by omega] at h5
      have : (u + 1) * (u + 1) + 1 * (u + 1) - (u + 1) = u * u + 2 * u + 1 := by
        rw [Nat.one_mul, Nat.add_sub_cancel]; ring
      rw [this] at h1
      nlinarith

/-- **The `g`-extra connectivity plateau below every semi-cube, `K = 2`.** -/
theorem kappa_two_semicube_plateau {n s i g : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) (hi : i < 2)
    (hg1 : (s + 1) ^ i * s ^ (2 - i) - s ≤ g) (hg2 : g < (s + 1) ^ i * s ^ (2 - i))
    (hG : (s + 1) ^ i * s ^ (2 - i) ≤ G n) :
    kappa g n 2 = ((min (rectBoundary n (boxSigma 2 s i)) (rectBoundary n n) : ℕ) : ℕ∞) := by
  have hbox : boxSigma 2 s i = 2 * s + i := by
    interval_cases i <;> simp [boxSigma] <;> ring
  rw [kappa_two_formula hn (by omega), hbox,
    sStar_semicube hs hi (r := g + 1) (by omega) (by omega)]

end Arrangement
