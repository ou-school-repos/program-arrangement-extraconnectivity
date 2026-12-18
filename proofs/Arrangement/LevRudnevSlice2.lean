import Arrangement.LevRudnevSlice

/-!
# Slice sizes: closed-size formula and monotonicity in the prefix length
-/

namespace Arrangement

lemma alpha_closed (d c t : ℕ) (ht : d + 2 ≤ t) :
    alpha (d + 1) c (chainSize (d + 2) t) =
      if t % (d + 2) = 0 then (if c < t / (d + 2) then (t / (d + 2)) ^ (d + 1) else 0)
      else (if c ≤ t / (d + 2) then chainSize (d + 2) t / (t / (d + 2) + 1) else 0) := by
  have hN : 0 < d + 2 := by omega
  have hm := chainSize_pos hN ht
  have hci := chainIdx_chain hN ht
  have e : (d + 2) * (t / (d + 2)) + t % (d + 2) = t := Nat.div_add_mod t (d + 2)
  have hi : t % (d + 2) < d + 2 := Nat.mod_lt _ hN
  have := alpha_succ_unfold d c (chainSize (d + 2) t) hm (s := t / (d + 2)) (i := t % (d + 2)) hi
    (by rw [hci]; exact e.symm)
  rw [this, e, Nat.sub_self, alpha_zero_size]
  by_cases h0 : t % (d + 2) = 0
  · simp only [h0, ite_true]
    split_ifs <;> rfl
  · simp only [h0, ite_false]
    simp

/-- The slices of the full cube `(s+1)^(d+1)` in dimension `d+1`. -/
lemma alpha_cube (d c s : ℕ) :
    alpha d c ((s + 1) ^ (d + 1)) = if c < s + 1 then (s + 1) ^ d else 0 := by
  rcases d with _ | d
  · simp [alpha]
  · have hN : 0 < d + 2 := by omega
    have h1 : chainSize (d + 2) ((d + 2) * (s + 1) + 0) = (s + 1) ^ (d + 1 + 1) := by
      rw [chainSize_eq hN hN]; simp
    have := alpha_closed d c ((d + 2) * (s + 1) + 0) (by nlinarith)
    rw [h1] at this
    rw [this]
    have e1 : ((d + 2) * (s + 1) + 0) % (d + 2) = 0 := by simp
    have e2 : ((d + 2) * (s + 1) + 0) / (d + 2) = s + 1 := by
      rw [Nat.add_zero, Nat.mul_div_cancel_left _ hN]
    rw [e1, e2]; simp


theorem alpha_mono_succ : ∀ d c m, alpha d c m ≤ alpha d c (m + 1) := by
  intro d
  induction d with
  | zero => intro c m; simp only [alpha]; split_ifs <;> omega
  | succ d ih =>
    intro c m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [alpha_zero_size]
    obtain ⟨s, i, hi, hs, ht, hex, hB, hB2⟩ := shell_data d m hm
    have hN : 0 < d + 2 := by omega
    have hnt : d + 2 ≤ (d + 2) * s + i := by nlinarith
    have hsucc := chainSize_succ_eq (N := d + 2) (t := (d + 2) * s + i) hN
    set B := chainSize (d + 2) ((d + 2) * s + i) with hBd
    set F := fsz (d + 2) ((d + 2) * s + i) with hFd
    have hBe : B = (s + 1) ^ i * s ^ (d + 2 - i) := by rw [hBd, chainSize_eq hN hi]
    have hFe : F = (s + 1) ^ i * s ^ (d + 2 - 1 - i) := by rw [hFd, fsz_eq hN hi]
    rcases (show m + 1 < B + F ∨ m + 1 = B + F by omega) with hlt | heq
    · have hm1 : 1 ≤ m + 1 := by omega
      have ht1 : chainIdx (d + 2) (m + 1) = (d + 2) * s + i :=
        chainIdx_eq hN hnt (by rw [← hBd]; omega) (by rw [hsucc]; exact hlt)
      rw [alpha_succ_unfold d c m hm hi ht, alpha_succ_unfold d c (m + 1) hm1 hi ht1]
      simp only [← hBd]
      by_cases hi0 : i = 0
      · simp only [hi0, ite_true]; split_ifs <;> omega
      · simp only [hi0, ite_false]
        have := ih c (m - B)
        have e : m + 1 - B = m - B + 1 := by omega
        rw [e]; split_ifs <;> omega
    · have hm1 : m + 1 = chainSize (d + 2) ((d + 2) * s + i + 1) := by rw [hsucc]; omega
      have hnt1 : d + 2 ≤ (d + 2) * s + i + 1 := by omega
      have hcl := alpha_closed d c ((d + 2) * s + i + 1) hnt1
      rw [← hm1] at hcl
      rw [hcl, alpha_succ_unfold d c m hm hi ht]
      simp only [← hBd]
      have hmB : m - B = F - 1 := by omega
      by_cases hlast : i + 1 < d + 2
      · have e1 : ((d + 2) * s + i + 1) % (d + 2) = i + 1 := by
          rw [show (d+2)*s+i+1 = (d+2)*s+(i+1) by ring, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt hlast
        have e2 : ((d + 2) * s + i + 1) / (d + 2) = s := by
          rw [show (d+2)*s+i+1 = (d+2)*s+(i+1) by ring, Nat.mul_add_div hN,
            Nat.div_eq_of_lt hlast]; simp
        rw [e1, e2]
        have hne : i + 1 ≠ 0 := by omega
        simp only [hne, ite_false]
        rcases Nat.eq_zero_or_pos i with hi0 | hi0
        · subst hi0
          simp only [ite_true]
          have hB0 : B = s ^ (d + 2) := by rw [hBe]; simp
          have hF0 : F = s ^ (d + 1) := by rw [hFe]; simp
          have hq : (m + 1) / (s + 1) = s ^ (d + 1) := by
            have : m + 1 = (s + 1) * s ^ (d + 1) := by
              rw [heq, hB0, hF0]; ring
            rw [this]; exact Nat.mul_div_cancel_left _ (by omega)
          rw [hq]
          have hFp : 1 ≤ F := by rw [hF0]; exact Nat.one_le_pow _ _ (by omega)
          split_ifs <;> omega
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simp only [show j + 1 ≠ 0 by omega, ite_false]
          obtain ⟨q, hq2, hq3⟩ : ∃ q, d + 2 - (j + 1) = q + 2 ∧ d + 2 - 1 - (j + 1) = q + 1 :=
            ⟨d - j - 1, by omega, by omega⟩
          obtain ⟨X, hXd⟩ : ∃ X, X = (s + 1) ^ j * s ^ (q + 1) := ⟨_, rfl⟩
          have hBX : B = (s + 1) * (X * s) := by rw [hBe, hq2, hXd]; ring
          have hFX : F = (s + 1) * X := by rw [hFe, hq3, hXd]; ring
          have hBdiv : B / (s + 1) = X * s := by
            rw [hBX]; exact Nat.mul_div_cancel_left _ (by omega)
          have hFdiv : F / (s + 1) = X := by
            rw [hFX]; exact Nat.mul_div_cancel_left _ (by omega)
          have hMdiv : (m + 1) / (s + 1) = X * s + X := by
            have : m + 1 = (s + 1) * (X * s + X) := by rw [heq, hBX, hFX]; ring
            rw [this]; exact Nat.mul_div_cancel_left _ (by omega)
          obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          have hFc : F = chainSize (d' + 2) ((d' + 2) * s + (j + 1)) := by
            rw [chainSize_eq (by omega) (by omega), hFe]; congr 2; omega
          have hAF := alpha_closed d' c ((d' + 2) * s + (j + 1)) (by nlinarith)
          have hmod : ((d' + 2) * s + (j + 1)) % (d' + 2) = j + 1 := by
            rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
          have hdv : ((d' + 2) * s + (j + 1)) / (d' + 2) = s := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; simp
          rw [← hFc, hmod, hdv, hFdiv, ← hd'] at hAF
          simp only [show j + 1 ≠ 0 by omega, ite_false] at hAF
          have hX1 : 0 < X := by rw [hXd]; exact Nat.mul_pos (pow_pos (by omega) _) (pow_pos hs _)
          have hF1 : 1 ≤ F := by rw [hFX]; exact Nat.mul_pos (by omega) hX1
          have hih := ih c (F - 1)
          rw [Nat.sub_add_cancel hF1] at hih
          rw [hmB, hMdiv, hBdiv]
          split_ifs at hAF ⊢ <;> omega
      · have hid : i = d + 1 := by omega
        subst hid
        have e1 : ((d + 2) * s + (d + 1) + 1) % (d + 2) = 0 := by
          rw [show (d+2)*s+(d+1)+1 = (d+2)*(s+1)+0 by ring]; simp
        have e2 : ((d + 2) * s + (d + 1) + 1) / (d + 2) = s + 1 := by
          rw [show (d+2)*s+(d+1)+1 = (d+2)*(s+1)+0 by ring, Nat.add_zero,
            Nat.mul_div_cancel_left _ hN]
        rw [e1, e2]
        simp only [ite_true, show d + 1 ≠ 0 by omega, ite_false]
        have hB1 : B = (s + 1) ^ d * s * (s + 1) := by
          rw [hBe, show d + 2 - (d + 1) = 1 by omega]; ring
        have hF1 : F = (s + 1) ^ (d + 1) := by
          rw [hFe, show d + 2 - 1 - (d + 1) = 0 by omega]; simp
        have hBdiv : B / (s + 1) = (s + 1) ^ d * s := by
          rw [hB1]; exact Nat.mul_div_cancel _ (by omega)
        have hFp : 1 ≤ F := by rw [hF1]; exact Nat.one_le_pow _ _ (by omega)
        have hih := ih c (F - 1)
        rw [Nat.sub_add_cancel hFp, hF1, alpha_cube] at hih
        rw [hmB, hBdiv, hF1]
        have hp : (s + 1) ^ (d + 1) = (s + 1) ^ d * s + (s + 1) ^ d := by ring
        split_ifs at hih ⊢ <;> omega
end Arrangement
