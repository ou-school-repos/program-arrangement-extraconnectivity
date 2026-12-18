import Arrangement.DefectRecursionBound

/-!
# Attainment of the slice recursion (K = 2): arithmetic half

For the `K = 1` defect `F1 a = a - 1`, the partition optimum satisfies
`Gp F1 m c + q ≤ m` whenever `(q-1)*c < m` (i.e. `q ≤ ⌈m/c⌉`), and consequently
`Fk 2 R + U ≤ 2R` for every `U ≤ a + ⌈R/a⌉` (all `1 ≤ a ≤ R`).
-/

namespace Arrangement

open Finset

/-- `K = 1` defect function. -/
def F1 (a : ℕ) : ℕ := a - 1

lemma Gp_zero : ∀ m c, Gp (fun _ => 0) m c = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simp [Gp]
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Gp_succ]
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro a _
      have := ih (m' + 1 - a.1) (by have := Finset.mem_Icc.mp a.2; omega) a.1
      simp [this]

lemma Fk_one : Fk 1 = F1 := by
  funext R
  have h0 : Fk 0 = fun _ => 0 := rfl
  show Fb (Fk 0) R = F1 R
  rw [h0]
  unfold Fb F1
  simp only [Gp_zero, zero_add, add_zero]
  rcases Nat.eq_zero_or_pos R with hR | hpos
  · subst hR; simp
  · apply le_antisymm
    · apply Finset.sup_le
      intro a ha
      have := Finset.mem_Icc.mp ha
      omega
    · have h1 : (1 : ℕ) ∈ Finset.Icc 1 R := Finset.mem_Icc.mpr ⟨le_refl _, hpos⟩
      exact Finset.le_sup (f := fun a => R - a) h1

/-- Partition optimum for the `K = 1` defect. -/
theorem Gp_F1_le : ∀ (m c q : ℕ), 1 ≤ c → (q = 0 ∨ (q - 1) * c < m) → Gp F1 m c + q ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c q hc hq
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      rcases hq with hq | hq
      · subst hq; simp [Gp]
      · simp at hq
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Gp_succ]
      have : (Finset.Icc 1 (min c (m' + 1))).attach.sup
          (fun a => F1 a.1 + Gp F1 (m' + 1 - a.1) a.1) + q ≤ m' + 1 := by
        have hsup : (Finset.Icc 1 (min c (m' + 1))).attach.sup
            (fun a => F1 a.1 + Gp F1 (m' + 1 - a.1) a.1) ≤ m' + 1 - q := by
          apply Finset.sup_le
          intro a _
          have has := Finset.mem_Icc.mp a.2
          have ha1 : 1 ≤ a.1 := has.1
          have hac : a.1 ≤ c := le_trans has.2 (min_le_left _ _)
          have ham : a.1 ≤ m' + 1 := le_trans has.2 (min_le_right _ _)
          rcases hq with hq0 | hq1
          · subst hq0
            have := ih (m' + 1 - a.1) (by omega) a.1 0 ha1 (Or.inl rfl)
            have hF : F1 a.1 = a.1 - 1 := rfl
            rw [hF]
            omega
          · have hq' : (q - 1 - 1) * a.1 < m' + 1 - a.1 ∨ q - 1 = 0 := by
              rcases Nat.eq_zero_or_pos (q - 1) with h | h
              · exact Or.inr h
              · left
                have h1 : (q - 1) * a.1 ≤ (q - 1) * c := Nat.mul_le_mul_left _ hac
                have h2 : (q - 1) * a.1 = (q - 1 - 1) * a.1 + a.1 := by
                  obtain ⟨u, hu⟩ : ∃ u, q - 1 = u + 1 := ⟨q - 1 - 1, by omega⟩
                  rw [hu]; simp [Nat.add_mul]
                omega
            have hih := ih (m' + 1 - a.1) (by omega) a.1 (q - 1) ha1
              (by rcases hq' with h | h
                  · exact Or.inr h
                  · exact Or.inl h)
            have hF : F1 a.1 = a.1 - 1 := rfl
            rw [hF]
            have : q = 0 ∨ 1 ≤ q := by omega
            rcases this with h | h
            · subst h; omega
            · omega
        have hqle : q ≤ m' + 1 := by
          rcases hq with h | h
          · omega
          · have := Nat.le_mul_of_pos_right (q - 1) (by omega : 0 < c)
            omega
        omega
      exact this

/-- `Fk 2 R + U ≤ 2R` for every `U` below all `a + ⌈R/a⌉` (`1 ≤ a ≤ R`). -/
theorem Fk_two_add_le {R U : ℕ} (hR : 1 ≤ R)
    (hU : ∀ a, 1 ≤ a → a ≤ R → U ≤ a + (R + a - 1) / a) :
    Fk 2 R + U ≤ 2 * R := by
  have h2 : Fk 2 R = Fb F1 R := by
    show Fb (Fk 1) R = _
    rw [Fk_one]
  rw [h2]
  have hsup : Fb F1 R ≤ 2 * R - U := by
    unfold Fb
    apply Finset.sup_le
    intro a ha
    have has := Finset.mem_Icc.mp ha
    have hUa := hU a has.1 has.2
    set q := (R + a - 1) / a with hqdef
    have hq1 : 1 ≤ q := by
      have : a ≤ R + a - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hlt : (q - 1) * a < R := by
      have h1 : a * q + (R + a - 1) % a = R + a - 1 := Nat.div_add_mod _ _
      have h2 := Nat.mod_lt (R + a - 1) (by omega : 0 < a)
      have h3 : a * q = (q - 1) * a + a := by
        obtain ⟨u, hu⟩ : ∃ u, q = u + 1 := ⟨q - 1, by omega⟩
        rw [hu]; simp [Nat.mul_add, Nat.mul_comm]
      omega
    have hq' : q - 1 = 0 ∨ (q - 1 - 1) * a < R - a := by
      rcases Nat.eq_zero_or_pos (q - 1) with h | h
      · exact Or.inl h
      · right
        have h2 : (q - 1) * a = (q - 1 - 1) * a + a := by
          obtain ⟨u, hu⟩ : ∃ u, q - 1 = u + 1 := ⟨q - 1 - 1, by omega⟩
          rw [hu]; simp [Nat.add_mul]
        omega
    have hG := Gp_F1_le (R - a) a (q - 1) has.1
      (by rcases hq' with h | h
          · exact Or.inl h
          · exact Or.inr h)
    have hF : F1 a = a - 1 := rfl
    rw [hF]
    omega
  have hU1 := hU 1 le_rfl hR
  simp at hU1
  omega

end Arrangement
