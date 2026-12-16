import Arrangement.SquareShell

/-!
# The square-shell set attains `Fk 2`

`shellSet n a` is the first `a` cells of the square-shell order as vertices of `A(n,2)`
(coordinate 0 gets symbol `2x`, coordinate 1 gets `2y+1`, so injectivity is automatic).
Its projection sum is at most `U0 a`, hence `defect (shellSet n a) = Fk 2 a`.
-/

namespace Arrangement

open Finset

def mk2 (n x y : ℕ) (hx : 2 * x < n) (hy : 2 * y + 1 < n) : ArrVertex n 2 :=
  ⟨![⟨2 * x, hx⟩, ⟨2 * y + 1, hy⟩], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff] at h ⊢ <;> omega⟩

lemma mk2_inj {n x y x' y' : ℕ} {hx : 2 * x < n} {hy : 2 * y + 1 < n}
    {hx' : 2 * x' < n} {hy' : 2 * y' + 1 < n}
    (h : mk2 n x y hx hy = mk2 n x' y' hx' hy') : x = x' ∧ y = y' := by
  have h0 := congrArg (fun v : ArrVertex n 2 => (v.1 0).val) h
  have h1 := congrArg (fun v : ArrVertex n 2 => (v.1 1).val) h
  simp [mk2] at h0 h1
  omega

lemma psi_lt {a j : ℕ} (hj : j < a) : 2 * (psi j).1 < 2 * a ∧ 2 * (psi j).2 + 1 < 2 * a + 1 := by
  have h1 := (psi_le_sqrt j).1
  have h2 := (psi_le_sqrt j).2
  have h3 := Nat.sqrt_le_self j
  omega

def shellSet (n a : ℕ) (hn : 2 * a + 2 ≤ n) : Finset (ArrVertex n 2) :=
  (Finset.range a).attach.image (fun j =>
    mk2 n (psi j.1).1 (psi j.1).2
      (by have := psi_lt (Finset.mem_range.mp j.2); omega)
      (by have := psi_lt (Finset.mem_range.mp j.2); omega))

lemma card_shellSet (n a : ℕ) (hn : 2 * a + 2 ≤ n) : (shellSet n a hn).card = a := by
  unfold shellSet
  rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
  intro j j' h
  have := mk2_inj h
  apply Subtype.ext
  exact psi_inj (Prod.ext this.1 this.2)

lemma mem_shellSet {n a : ℕ} {hn : 2 * a + 2 ≤ n} {v : ArrVertex n 2} :
    v ∈ shellSet n a hn ↔ ∃ j, j < a ∧ (v.1 0).val = 2 * (psi j).1 ∧
      (v.1 1).val = 2 * (psi j).2 + 1 := by
  unfold shellSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, -, rfl⟩
    exact ⟨j.1, Finset.mem_range.mp j.2, by simp [mk2], by simp [mk2]⟩
  · rintro ⟨j, hj, h0, h1⟩
    refine ⟨⟨j, Finset.mem_range.mpr hj⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    funext i
    fin_cases i
    · apply Fin.ext; simp [mk2, h0]
    · apply Fin.ext; simp [mk2, h1]

/-- Projection counts of the shell set. -/
lemma unique_roots_shell_le {n a : ℕ} (hn : 2 * a + 2 ≤ n) (p : Fin 2) (B : ℕ)
    (hB : ∀ j, j < a → (if p = 0 then (psi j).2 else (psi j).1) ≤ B) :
    unique_roots p (shellSet n a hn) ≤ B + 1 := by
  unfold unique_roots
  -- the surviving coordinate
  let q : Fin 2 := if p = 0 then 1 else 0
  have hq : q ≠ p := by
    fin_cases p <;> simp [q]
  have key : ∀ v ∈ shellSet n a hn, ∃ j, j < a ∧
      ((v.1 q).val = 2 * (if p = 0 then (psi j).2 else (psi j).1) +
        (if p = 0 then 1 else 0)) := by
    intro v hv
    obtain ⟨j, hj, h0, h1⟩ := mem_shellSet.mp hv
    refine ⟨j, hj, ?_⟩
    fin_cases p <;> simp [q] <;> omega
  calc (((shellSet n a hn).image (fun v => drop_pos v p))).card
      ≤ (Finset.range (B + 1)).card := by
        apply Finset.card_le_card_of_injOn
          (fun w => (w ⟨q, hq⟩).val / 2)
        · intro w hw
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨j, hj, hval⟩ := key v hv
          have hb := hB j hj
          simp only [Finset.mem_coe, Finset.mem_range, drop_pos]
          have : (v.1 q).val / 2 ≤ B := by
            rw [hval]
            split_ifs with hp <;> simp [hp] at hb ⊢ <;> omega
          omega
        · intro w1 hw1 w2 hw2 heq
          obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp hw1
          obtain ⟨v2, hv2, rfl⟩ := Finset.mem_image.mp hw2
          obtain ⟨j1, hj1, hval1⟩ := key v1 hv1
          obtain ⟨j2, hj2, hval2⟩ := key v2 hv2
          simp only [drop_pos] at heq
          have hv : (v1.1 q).val = (v2.1 q).val := by
            split_ifs at hval1 hval2 <;> omega
          funext x
          have hx : x.1 = q := by
            apply Fin.ext
            have h1 : x.1.val ≠ p.val := fun h => x.2 (Fin.ext h)
            have h2 : q.val ≠ p.val := fun h => hq (Fin.ext h)
            have := x.1.isLt
            have := q.isLt
            have := p.isLt
            omega
          simp only [drop_pos]
          rw [hx]
          exact Fin.ext hv
    _ = B + 1 := by simp

lemma sum_unique_roots_shell_le {n a : ℕ} (ha : 1 ≤ a) (hn : 2 * a + 2 ≤ n) :
    sum_unique_roots (shellSet n a hn) ≤ U0 a := by
  rw [sum_unique_roots_eq_sum, Fin.sum_univ_two]
  have h0 := unique_roots_shell_le hn 0
    (if a - 1 - Nat.sqrt (a - 1) * Nat.sqrt (a - 1) < Nat.sqrt (a - 1)
      then Nat.sqrt (a - 1) - 1 else Nat.sqrt (a - 1))
    (fun j hj => by simpa using (psi_bounds ha hj).2)
  have h1 := unique_roots_shell_le hn 1 (Nat.sqrt (a - 1))
    (fun j hj => by simpa using (psi_bounds ha hj).1)
  unfold U0
  split_ifs at h0 ⊢ with ht <;> omega

/-- **K = 2 attainment.** The square-shell set realizes the slice-recursion value. -/
theorem defect_shellSet {n a : ℕ} (ha : 1 ≤ a) (hn : 2 * a + 2 ≤ n) :
    Claims.PaperLevel.defect (shellSet n a hn) = Fk 2 a := by
  have hle := defect_le_Fk 2 (shellSet n a hn)
  rw [card_shellSet] at hle
  have hU := sum_unique_roots_shell_le ha hn
  have hFk := Fk_two_add_le ha (U0_le ha)
  apply le_antisymm hle
  unfold Claims.PaperLevel.defect
  rw [card_shellSet]
  omega

end Arrangement
