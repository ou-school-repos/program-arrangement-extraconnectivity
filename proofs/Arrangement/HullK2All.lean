import Arrangement.HullK2Pool

/-!
# Closed form for `Φ_{n,2}(R)`, all `n ≥ 2` and `1 ≤ R ≤ n(n−1)`

From the pool form (`boundary_profile_two_pool`):
* `R ≤ ⌊n²/4⌋`: `Φ + R + G(s*(R)) = (n−1)·s*(R)`;
* `R > ⌊n²/4⌋`: with `R' = R+1−n`, `Φ + R + G(s*(R')) = (n−1)·(s*(R')+1)`.
(`G(t)=⌊t²/4⌋`, `s*(R)=⌈2√R⌉`.)
-/

namespace Arrangement

lemma G_lt_of_lt_sStar {R V : ℕ} (h : V < sStar R) : G V < R := by
  by_contra hc
  have h1 : R ≤ G V := by omega
  have h2 : 4 * R ≤ V * V := by
    unfold G at h1
    have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).1 h1
    omega
  have := sStar_min h2
  omega

lemma Hn_le_G (n U : ℕ) : Hn n U ≤ G U := Nat.sub_le _ _

lemma Hn_of_le {n U : ℕ} (h : U ≤ n) : Hn n U = G U := by
  unfold Hn; omega

lemma Hn_add_two {n t : ℕ} (h : n ≤ t + 2) : Hn n (t + 2) = G t + n - 1 := by
  unfold Hn
  rw [G_succ, G_succ]
  omega

/-- Small volume: `R ≤ ⌊n²/4⌋`. -/
theorem boundary_profile_two_small {n R : ℕ} (hn : 2 ≤ n)
    (hRn : R ≤ G n) :
    boundary_profile R n 2 + R + G (sStar R) = (n - 1) * sStar R := by
  have hs : sStar R ≤ n := by
    apply sStar_min
    unfold G at hRn
    have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).1 hRn
    omega
  have h := boundary_profile_two_pool (n := n) (R := R) (U := sStar R) hn
    (by omega) (by rw [Hn_of_le hs]; exact R_le_G_sStar R)
    (fun V hV => lt_of_le_of_lt (Hn_le_G n V) (G_lt_of_lt_sStar hV))
  rwa [Hn_of_le hs] at h

/-- Large volume: `⌊n²/4⌋ < R ≤ n(n−1)`. -/
theorem boundary_profile_two_large {n R : ℕ} (hn : 2 ≤ n) (hRG : G n < R)
    (hRn : R ≤ n * (n - 1)) :
    boundary_profile R n 2 + R + G (sStar (R + 1 - n)) =
      (n - 1) * (sStar (R + 1 - n) + 1) := by
  set R' := R + 1 - n with hR'
  set s := sStar R' with hs
  have hGn : G n = G (n - 2) + (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega, G_succ, G_succ]
    omega
  have hR'pos : 1 ≤ R' := by omega
  have hRs : R' ≤ G s := R_le_G_sStar R'
  have hs_ge : n - 1 ≤ s := by
    by_contra hc
    have := G_mono s (n - 2) (by omega)
    omega
  have hs_le : s ≤ 2 * n - 2 := by
    apply sStar_min
    have e1 : n * (n - 1) = (n - 1) * (n - 1) + (n - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    have h1 : R' ≤ (n - 1) * (n - 1) := by omega
    have e2 : (2 * n - 2) * (2 * n - 2) = 4 * ((n - 1) * (n - 1)) := by
      have : 2 * n - 2 = 2 * (n - 1) := by omega
      rw [this]; ring
    omega
  have hHn : Hn n (s + 2) = G s + n - 1 := Hn_add_two (by omega)
  have h := boundary_profile_two_pool (n := n) (R := R) (U := s + 2) hn
    (by omega)
    (by rw [hHn]; omega)
    (fun V hV => by
      by_cases hVn : V < n
      · have := Hn_le_G n V
        have := G_mono V n (by omega)
        omega
      · obtain ⟨t, rfl⟩ : ∃ t, V = t + 2 := ⟨V - 2, by omega⟩
        rw [Hn_add_two (by omega)]
        have := G_lt_of_lt_sStar (R := R') (V := t) (by omega)
        omega)
  rw [hHn] at h
  have e : (n - 1) * (s + 2) = (n - 1) * (s + 1) + (n - 1) := by ring
  omega

end Arrangement
