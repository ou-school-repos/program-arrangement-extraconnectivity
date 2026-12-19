import Arrangement.HullSliceRecurrence

/-!
# One-way symbol shifting never grows a projection

For symbols `a`, `b`, move each word that uses `b` but not `a` to its image
under `(a b)`, unless that image is already in the set.  If no word of `S` uses
both symbols then every coordinate-deleted projection is at most as large after
the shift.  The boundary itself is not monotone; only the root counts are.
-/

namespace Arrangement.ShiftCompression

open Arrangement Finset

variable {n k : ℕ}

/-- The word uses the symbol `s`. -/
def Uses (s : Fin n) (v : ArrVertex n k) : Prop := ∃ i, v.val i = s

instance (s : Fin n) (v : ArrVertex n k) : Decidable (Uses s v) := by
  unfold Uses; infer_instance

/-- Exchange the symbols `a` and `b` in a word. -/
def swapWord (a b : Fin n) (v : ArrVertex n k) : ArrVertex n k :=
  ⟨fun i => Equiv.swap a b (v.val i), (Equiv.swap a b).injective.comp v.property⟩

/-- The guard under which a word moves. -/
def Moves (S : Finset (ArrVertex n k)) (a b : Fin n) (v : ArrVertex n k) : Prop :=
  Uses b v ∧ ¬ Uses a v ∧ swapWord a b v ∉ S

instance (S : Finset (ArrVertex n k)) (a b : Fin n) (v : ArrVertex n k) :
    Decidable (Moves S a b v) := by
  unfold Moves; infer_instance

def shiftWord (S : Finset (ArrVertex n k)) (a b : Fin n) (v : ArrVertex n k) :
    ArrVertex n k :=
  if Moves S a b v then swapWord a b v else v

def shift (S : Finset (ArrVertex n k)) (a b : Fin n) : Finset (ArrVertex n k) :=
  S.image (shiftWord S a b)

lemma swapWord_swapWord (a b : Fin n) (v : ArrVertex n k) :
    swapWord a b (swapWord a b v) = v := by
  apply Subtype.ext
  funext i
  exact Equiv.swap_apply_self a b (v.val i)

/-- Shifting preserves cardinality. -/
theorem card_shift (S : Finset (ArrVertex n k)) (a b : Fin n) :
    (shift S a b).card = S.card := by
  apply Finset.card_image_of_injOn
  intro v hv w hw h
  unfold shiftWord at h
  by_cases mv : Moves S a b v <;> by_cases mw : Moves S a b w
  · rw [ite_eq_left mv, ite_eq_left mw] at h
    have := congrArg (swapWord a b) h
    rwa [swapWord_swapWord, swapWord_swapWord] at this
  · rw [ite_eq_left mv, ite_eq_right mw] at h
    exact absurd (h ▸ Finset.mem_coe.mp hw) mv.2.2
  · rw [ite_eq_right mv, ite_eq_left mw] at h
    exact absurd (h ▸ Finset.mem_coe.mp hv) mw.2.2
  · rwa [ite_eq_right mv, ite_eq_right mw] at h

/-- No coordinate projection grows when no word uses both symbols. -/
theorem card_image_drop_shift_le (S : Finset (ArrVertex n k)) (a b : Fin n)
    (hfree : ∀ v ∈ S, Uses b v → ¬ Uses a v) (p : Fin k) :
    ((shift S a b).image (fun v => drop_pos v p)).card ≤
      (S.image (fun v => drop_pos v p)).card := by
  classical
  set P := S.image (fun v => drop_pos v p) with hP
  set Q := (shift S a b).image (fun v => drop_pos v p) with hQ
  set τ : ({q : Fin k // q ≠ p} → Fin n) → ({q : Fin k // q ≠ p} → Fin n) :=
    fun r q => Equiv.swap a b (r q) with hτ
  have hττ : ∀ r, τ (τ r) = r := by
    intro r
    funext q
    exact Equiv.swap_apply_self a b (r q)
  have hdrop : ∀ v : ArrVertex n k, drop_pos (swapWord a b v) p = τ (drop_pos v p) :=
    fun v => rfl
  -- A root that is new after the shift is the swap of an old one.
  have hnew : ∀ r ∈ Q, r ∉ P → ∃ w ∈ S, Moves S a b w ∧ r = τ (drop_pos w p) := by
    intro r hr hrP
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    by_cases mw : Moves S a b w
    · refine ⟨w, hw, mw, ?_⟩
      rw [shiftWord, ite_eq_left mw, hdrop]
    · rw [shiftWord, ite_eq_right mw] at hrP
      exact absurd (Finset.mem_image_of_mem _ hw) hrP
  have hτmem : ∀ r ∈ Q, r ∉ P → τ r ∈ P := by
    intro r hr hrP
    obtain ⟨w, hw, -, rfl⟩ := hnew r hr hrP
    rw [hττ]
    exact Finset.mem_image_of_mem _ hw
  -- An old root that survives cannot be the swap of a new one.
  have hsep : ∀ r₁ ∈ Q, r₁ ∈ P → ∀ r₂ ∈ Q, r₂ ∉ P → r₁ ≠ τ r₂ := by
    intro r₁ hr₁ hr₁P r₂ hr₂ hr₂P heq
    have h21 : r₂ = τ r₁ := by rw [heq, hττ]
    have hb : ∃ q, r₁ q = b := by
      by_contra hb
      obtain ⟨w, -, mw, hw⟩ := hnew r₂ hr₂ hr₂P
      have hr₁w : r₁ = drop_pos w p := by rw [heq, hw, hττ]
      have hfix : τ r₁ = r₁ := by
        funext q
        refine Equiv.swap_apply_of_ne_of_ne ?_ (fun h => hb ⟨q, h⟩)
        intro ha
        rw [hr₁w] at ha
        exact mw.2.1 ⟨q.1, ha⟩
      exact hr₂P (by rw [h21, hfix]; exact hr₁P)
    obtain ⟨q, hq⟩ := hb
    obtain ⟨u, hu, hur⟩ := Finset.mem_image.mp hr₁
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    by_cases mw : Moves S a b w
    · rw [shiftWord, ite_eq_left mw] at hur
      have hval : Equiv.swap a b (w.val q.1) = b := (congrFun hur q).trans hq
      have hwa : w.val q.1 = a := by
        have := congrArg (Equiv.swap a b) hval
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      exact mw.2.1 ⟨q.1, hwa⟩
    · rw [shiftWord, ite_eq_right mw] at hur
      have hwb : Uses b w := ⟨q.1, (congrFun hur q).trans hq⟩
      have hmem : swapWord a b w ∈ S := by
        by_contra h
        exact mw ⟨hwb, hfree w hw hwb, h⟩
      apply hr₂P
      rw [h21, ← hur, ← hdrop]
      exact Finset.mem_image_of_mem _ hmem
  apply Finset.card_le_card_of_injOn (fun r => if r ∈ P then r else τ r)
  · intro r hr
    simp only [Finset.mem_coe] at hr ⊢
    by_cases h : r ∈ P
    · rwa [ite_eq_left h]
    · rw [ite_eq_right h]; exact hτmem r hr h
  · intro r₁ hr₁ r₂ hr₂ h
    simp only [Finset.mem_coe] at hr₁ hr₂
    by_cases h1 : r₁ ∈ P <;> by_cases h2 : r₂ ∈ P
    · simpa [h1, h2] using h
    · simp only [ite_eq_left h1, ite_eq_right h2] at h
      exact absurd h (hsep r₁ hr₁ h1 r₂ hr₂ h2)
    · simp only [ite_eq_right h1, ite_eq_left h2] at h
      exact absurd h.symm (hsep r₂ hr₂ h2 r₁ hr₁ h1)
    · simp only [ite_eq_right h1, ite_eq_right h2] at h
      have := congrArg τ h
      rwa [hττ, hττ] at this

/-- Root count does not increase. -/
theorem sum_unique_roots_shift_le (S : Finset (ArrVertex n k)) (a b : Fin n)
    (hfree : ∀ v ∈ S, Uses b v → ¬ Uses a v) :
    sum_unique_roots (shift S a b) ≤ sum_unique_roots S := by
  rw [sum_unique_roots_eq_sum, sum_unique_roots_eq_sum]
  apply Finset.sum_le_sum
  intro p _
  exact card_image_drop_shift_le S a b hfree p

end Arrangement.ShiftCompression
