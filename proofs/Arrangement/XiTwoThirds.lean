import Arrangement.CollisionBoundClosed

/-!
# `Xi K R ≤ 2R/3` up to the ternary band

For `1 ≤ R ≤ 3·2^(K-1)` the top collision count is at most `2R/3`, uniformly in
`K`. Combined with `cross_collisions_le_Xi`, every `R`-set of defect `E(R)` has
`3X ≤ 2R`: no factor of `log R` in this range.
-/

namespace Arrangement

lemma E_seq_two_mul (t : ℕ) :
    E_seq (2 * t) = 2 * E_seq t + t ∧
      E_seq (2 * t + 1) = E_seq t + E_seq (t + 1) + t := by
  induction t with
  | zero => simp [E_seq, popcount]
  | succ t ih =>
      have he := popcount_odd t
      have h1 : E_seq (2 * t + 2) = E_seq (2 * t + 1) + popcount (2 * t + 1) := rfl
      have h2 : E_seq (2 * t + 3) = E_seq (2 * t + 2) + popcount (2 * t + 2) := rfl
      have h3 : popcount (2 * t + 2) = popcount (t + 1) := by
        rw [show 2 * t + 2 = 2 * (t + 1) by ring, popcount_even]
      have h4 : E_seq (t + 1) = E_seq t + popcount t := rfl
      have h5 : E_seq (t + 2) = E_seq (t + 1) + popcount (t + 1) := rfl
      constructor
      · rw [show 2 * (t + 1) = 2 * t + 2 by ring]; omega
      · rw [show 2 * (t + 1) + 1 = 2 * t + 3 by ring, show t + 1 + 1 = t + 2 by ring]
        omega

lemma two_pow_mod_three (r : ℕ) : 2 ^ r % 3 = 1 ∨ 2 ^ r % 3 = 2 := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ]; omega

/-- `g_r(b) = r b - 2 E(b)`: `3 g ≤ 2^(r+1) - 1`, and for adjacent arguments
`3 (g_r(b) + g_r(b+1)) ≤ 2^(r+2) - 4`. -/
lemma takagi_bounds (r : ℕ) :
    (∀ b, b ≤ 2 ^ r → 3 * (r * b) + 1 ≤ 2 ^ (r + 1) + 6 * E_seq b) ∧
      (∀ b, b < 2 ^ r →
        3 * (r * b + r * (b + 1)) + 4 ≤
          2 ^ (r + 2) + 6 * (E_seq b + E_seq (b + 1))) := by
  induction r with
  | zero =>
      refine ⟨fun b _ => ?_, fun b hb => ?_⟩
      · simp; omega
      · have : b = 0 := by simpa using hb
        subst this
        simp
  | succ r ih =>
      obtain ⟨hA, hB⟩ := ih
      have p1 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      have p2 : 2 ^ (r + 2) = 4 * 2 ^ r := by ring
      have p3 : 2 ^ (r + 1 + 2) = 8 * 2 ^ r := by ring
      have hmod := two_pow_mod_three r
      -- single values at the next level
      have A' : ∀ b, b ≤ 2 ^ (r + 1) →
          3 * ((r + 1) * b) + 1 ≤ 2 ^ (r + 2) + 6 * E_seq b := by
        intro b hb
        obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' b
        · have h := hA t (by omega)
          rw [(E_seq_two_mul t).1]
          have e : (r + 1) * (2 * t) = 2 * (r * t) + 2 * t := by ring
          omega
        · have h := hB t (by omega)
          rw [(E_seq_two_mul t).2]
          have e : (r + 1) * (2 * t + 1) = r * t + r * (t + 1) + 2 * t + 1 := by ring
          omega
      refine ⟨A', fun b hb => ?_⟩
      obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' b
      · have h1 := hA t (by omega)
        have h2 := hB t (by omega)
        rw [(E_seq_two_mul t).1, (E_seq_two_mul t).2]
        have e1 : (r + 1) * (2 * t) = 2 * (r * t) + 2 * t := by ring
        have e2 : (r + 1) * (2 * t + 1) = r * t + r * (t + 1) + 2 * t + 1 := by ring
        omega
      · have h1 := hA (t + 1) (by omega)
        have h2 := hB t (by omega)
        rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, (E_seq_two_mul t).2,
          (E_seq_two_mul (t + 1)).1]
        have e1 : (r + 1) * (2 * (t + 1)) = 2 * (r * (t + 1)) + 2 * t + 2 := by ring
        have e2 : (r + 1) * (2 * t + 1) = r * t + r * (t + 1) + 2 * t + 1 := by ring
        omega

theorem three_mul_Xi_le {k R : ℕ} (hk : 1 ≤ k) (hR : R ≤ 3 * 2 ^ (k - 1)) :
    3 * Xi k R ≤ 2 * R := by
  have hpk : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  rcases Nat.lt_or_ge (2 ^ k) R with hgt | hle
  · obtain ⟨t, rfl⟩ : ∃ t, R = 2 ^ k + t := ⟨R - 2 ^ k, by omega⟩
    have ht : t ≤ 2 ^ (k - 1) := by omega
    rw [Xi_ternary_two_pow_add hk ht]
    have h := (takagi_bounds (k - 1)).1 t ht
    rw [show k - 1 + 1 = k by omega] at h
    have e : 3 * ((k - 1) * t - 2 * E_seq t) = 3 * ((k - 1) * t) - 6 * E_seq t := by omega
    omega
  · rcases Nat.lt_or_ge R 2 with h1 | h2
    · interval_cases R
      · rw [Xi_of_le (by omega)]; simp [C_constant, E_seq, sum_bit_length]
      · have := Xi_two_pow (k := k) (r := 0) (by omega)
        simp at this
        omega
    · -- write `R = 2^r + b` with `1 ≤ b ≤ 2^r`
      set r := Nat.log 2 (R - 1) with hr
      have hlo : 2 ^ r ≤ R - 1 := Nat.pow_log_le_self 2 (by omega)
      have hhi : R - 1 < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have p1 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      have hrk : r < k := by
        by_contra hc
        have : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      obtain ⟨b, hb⟩ : ∃ b, R = 2 ^ r + b := ⟨R - 2 ^ r, by omega⟩
      have hb1 : 1 ≤ b := by omega
      have hb2 : b ≤ 2 ^ r := by omega
      rw [hb, Xi_two_pow_add hrk hb1 hb2]
      have h := (takagi_bounds r).1 b hb2
      omega

/-- **No logarithm up to the ternary band.** -/
theorem three_mul_cross_collisions_le {n K R : ℕ} (hK : 1 ≤ K)
    (hR : R ≤ 3 * 2 ^ (K - 1)) (S : Finset (ArrVertex n K)) (hS : S.card = R)
    (hd : Claims.PaperLevel.defect S = E_seq R) :
    3 * cross_collisions S ≤ 2 * R := by
  have h1 := cross_collisions_le_Xi K hK S hS hd
  have h2 := three_mul_Xi_le hK hR
  omega

end Arrangement
