import Arrangement.SquareShellSet

/-!
# Stacking nested optimal slices

If a nested family `Qfam a ⊆ A(n,k)` realizes `Fk k a` for all `a ≤ A`, then the slice
recursion value `Fk (k+1) R` is realized in `A(n,k+1)` for `R ≤ A`, by placing
`Qfam (aᵢ)` in last-coordinate slice `B + i` for an optimal partition `a₁ ≥ aᵢ`.
-/

namespace Arrangement

open Finset Classical

/-- The partition optimum is realized by an actual list of parts. -/
theorem Gp_realized (f : ℕ → ℕ) :
    ∀ (m c : ℕ), (1 ≤ c ∨ m = 0) →
      ∃ l : List ℕ, l.sum = m ∧ (∀ x ∈ l, 1 ≤ x ∧ x ≤ c) ∧ (l.map f).sum = Gp f m c := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c hc
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; exact ⟨[], by simp, by simp, by simp [Gp]⟩
    · have hc1 : 1 ≤ c := by omega
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hne : (Finset.Icc 1 (min c (m' + 1))).attach.Nonempty :=
        ⟨⟨1, Finset.mem_Icc.mpr ⟨le_refl _, le_min hc1 (by omega)⟩⟩, Finset.mem_attach _ _⟩
      obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup _ hne
        (fun a : {x // x ∈ Finset.Icc 1 (min c (m' + 1))} => f a.1 + Gp f (m' + 1 - a.1) a.1)
      have has := Finset.mem_Icc.mp a.2
      have ha1 : 1 ≤ a.1 := has.1
      have hac : a.1 ≤ c := le_trans has.2 (min_le_left _ _)
      have ham : a.1 ≤ m' + 1 := le_trans has.2 (min_le_right _ _)
      obtain ⟨l, hs, hp, hv⟩ := ih (m' + 1 - a.1) (by omega) a.1 (Or.inl ha1)
      refine ⟨a.1 :: l, by simp [hs]; omega, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨ha1, hac⟩
        · exact ⟨(hp x hx).1, le_trans (hp x hx).2 hac⟩
      · rw [Gp_succ, ha]
        simp [hv]

/-- The slice recursion value is realized by an actual first part and list of parts. -/
theorem Fk_succ_realized (k R : ℕ) (hR : 1 ≤ R) :
    ∃ a1 : ℕ, 1 ≤ a1 ∧ a1 ≤ R ∧ ∃ l : List ℕ, l.sum = R - a1 ∧ (∀ x ∈ l, 1 ≤ x ∧ x ≤ a1) ∧
      Fk (k + 1) R = ((a1 :: l).map (Fk k)).sum + (R - a1) := by
  have hne : (Finset.Icc 1 R).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl _, hR⟩⟩
  obtain ⟨a1, ha1mem, ha1⟩ := Finset.exists_mem_eq_sup _ hne
    (fun a1 => Fk k a1 + Gp (Fk k) (R - a1) a1 + (R - a1))
  have h := Finset.mem_Icc.mp ha1mem
  obtain ⟨l, hs, hp, hv⟩ := Gp_realized (Fk k) (R - a1) a1 (Or.inl h.1)
  refine ⟨a1, h.1, h.2, l, hs, hp, ?_⟩
  show Fb (Fk k) R = _
  unfold Fb
  rw [ha1]
  simp [hv]

/-- Words whose last symbol lies in `T` and whose prefix lies in the slice `Q (last symbol)`. -/
def stackSet {n k : ℕ} (T : Finset (Fin n)) (Q : Fin n → Finset (ArrVertex n k)) :
    Finset (ArrVertex n (k + 1)) :=
  Finset.univ.filter (fun v => lastSym v ∈ T ∧ projLast v ∈ Q (lastSym v))

lemma sliceAt_stackSet {n k : ℕ} (T : Finset (Fin n)) (Q : Fin n → Finset (ArrVertex n k))
    (hQ : ∀ s ∈ T, ∀ w ∈ Q s, Avoids s w) (s : Fin n) :
    sliceAt (stackSet T Q) s = if s ∈ T then Q s else ∅ := by
  ext w
  rw [mem_sliceAt]
  by_cases hs : s ∈ T
  · rw [ite_eq_left hs]
    constructor
    · rintro ⟨v, hv, hl, rfl⟩
      simp only [stackSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [hl] at hv
      exact hv.2
    · intro hw
      refine ⟨appendLast w s (hQ s hs w hw), ?_, by simp, by simp⟩
      simp [stackSet, hs, hw]
  · rw [ite_eq_right hs]
    constructor
    · rintro ⟨v, hv, hl, -⟩
      simp only [stackSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [hl] at hv
      exact absurd hv.1 hs
    · intro h; simp at h

lemma pool_stackSet {n k : ℕ} (T : Finset (Fin n)) (Q : Fin n → Finset (ArrVertex n k))
    (hQ : ∀ s ∈ T, ∀ w ∈ Q s, Avoids s w) (t0 : Fin n) (ht0 : t0 ∈ T)
    (hnest : ∀ s ∈ T, Q s ⊆ Q t0) :
    projectionPool (stackSet T Q) = Q t0 := by
  ext w
  unfold projectionPool
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simp only [stackSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hnest _ hv.1 hv.2
  · intro hw
    refine ⟨appendLast w t0 (hQ t0 ht0 w hw), ?_, by simp⟩
    simp [stackSet, ht0, hw]

theorem defect_stackSet {n k : ℕ} (T : Finset (Fin n)) (Q : Fin n → Finset (ArrVertex n k))
    (hQ : ∀ s ∈ T, ∀ w ∈ Q s, Avoids s w) (t0 : Fin n) (ht0 : t0 ∈ T)
    (hnest : ∀ s ∈ T, Q s ⊆ Q t0) :
    (stackSet T Q).card = ∑ s ∈ T, (Q s).card ∧
    Claims.PaperLevel.defect (stackSet T Q) =
      (∑ s ∈ T, (Q s).card - (Q t0).card) + ∑ s ∈ T, Claims.PaperLevel.defect (Q s) := by
  set S := stackSet T Q with hS
  have hsl : ∀ s, sliceAt S s = if s ∈ T then Q s else ∅ := sliceAt_stackSet T Q hQ
  have hcard : S.card = ∑ s ∈ T, (Q s).card := by
    rw [← sum_card_sliceAt S]
    simp_rw [hsl]
    have : ∀ x : Fin n, (if x ∈ T then Q x else (∅ : Finset (ArrVertex n k))).card =
        if x ∈ T then (Q x).card else 0 := by
      intro x; by_cases h : x ∈ T <;> simp [h]
    simp_rw [this]
    rw [Finset.sum_ite_mem]
    simp
  refine ⟨hcard, ?_⟩
  have hrec := defect_slice_recurrence S
  have hpool : projectionPool S = Q t0 := pool_stackSet T Q hQ t0 ht0 hnest
  rw [hpool] at hrec
  unfold Claims.PaperLevel.defect
  rw [hrec]
  have hsum : ∑ s : Fin n, ((sliceAt S s).card * k - sum_unique_roots (sliceAt S s)) =
      ∑ s ∈ T, ((Q s).card * k - sum_unique_roots (Q s)) := by
    simp_rw [hsl]
    have : ∀ s : Fin n, ((if s ∈ T then Q s else ∅ : Finset (ArrVertex n k)).card * k -
        sum_unique_roots (if s ∈ T then Q s else ∅)) =
        if s ∈ T then ((Q s).card * k - sum_unique_roots (Q s)) else 0 := by
      intro s
      by_cases h : s ∈ T <;> simp [h, sum_unique_roots, unique_roots]
    simp_rw [this]
    rw [Finset.sum_ite_mem]
    simp
  rw [hsum, hcard]

lemma sum_range_getD (g : ℕ → ℕ) : ∀ L : List ℕ,
    ∑ i ∈ Finset.range L.length, g (L.getD i 0) = (L.map g).sum := by
  intro L
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    have hshift : ∀ i, (a :: t).getD (i + 1) 0 = t.getD i 0 := fun i => rfl
    simp only [hshift, ih]
    simp
    omega

lemma length_le_sum_of_pos : ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x) → L.length ≤ L.sum := by
  intro L
  induction L with
  | nil => simp
  | cons a t ih =>
    intro h
    have := ih (fun x hx => h x (by simp [hx]))
    have := h a (by simp)
    simp; omega

/-- **Stacking step.** A nested optimal family at level `k` gives the slice-recursion value at
level `k+1` for every `R ≤ A`. -/
theorem attain_succ {n k A : ℕ} (Qfam : ℕ → Finset (ArrVertex n k))
    (hcard : ∀ a ≤ A, (Qfam a).card = a)
    (hdef : ∀ a ≤ A, Claims.PaperLevel.defect (Qfam a) = Fk k a)
    (hmono : ∀ a a', a ≤ a' → a' ≤ A → Qfam a ⊆ Qfam a')
    (B : ℕ) (hB : ∀ a ≤ A, ∀ w ∈ Qfam a, ∀ i, (w.1 i).val < B)
    {R : ℕ} (hR : 1 ≤ R) (hRA : R ≤ A) (hn : B + R ≤ n) :
    ∃ S : Finset (ArrVertex n (k + 1)), S.card = R ∧
      Claims.PaperLevel.defect S = Fk (k + 1) R := by
  obtain ⟨a1, ha1, ha1R, l, hs, hp, hFk⟩ := Fk_succ_realized k R hR
  set L := a1 :: l with hL
  have hLlen : L.length ≤ R := by
    have := length_le_sum_of_pos L (by
      intro x hx
      simp only [hL, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ha1
      · exact (hp x hx).1)
    have hsum : L.sum = R := by simp [hL, hs]; omega
    omega
  have hLpos : 0 < L.length := by simp [hL]
  have hLle : ∀ i, L.getD i 0 ≤ a1 := by
    intro i
    simp only [hL]
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getD_cons_succ]
      by_cases h : i < l.length
      · have := List.getD_eq_getElem l 0 h
        rw [this]; exact (hp _ (List.getElem_mem h)).2
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  have hBn : B < n := by omega
  let Q : Fin n → Finset (ArrVertex n k) := fun s => Qfam (L.getD (s.val - B) 0)
  let T : Finset (Fin n) := Finset.univ.filter (fun s => B ≤ s.val ∧ s.val - B < L.length)
  have hT : ∀ s ∈ T, B ≤ s.val ∧ s.val - B < L.length := by
    intro s hs'; simpa [T] using hs'
  have ht0 : (⟨B, hBn⟩ : Fin n) ∈ T := by simp [T, hLpos]
  have hQavoid : ∀ s ∈ T, ∀ w ∈ Q s, Avoids s w := by
    intro s hs' w hw i hi
    have := hT s hs'
    have hb := hB (L.getD (s.val - B) 0) (by have := hLle (s.val - B); omega) w hw i
    rw [hi] at hb
    omega
  have hnest : ∀ s ∈ T, Q s ⊆ Q ⟨B, hBn⟩ := by
    intro s hs'
    simp only [Q, Nat.sub_self]
    have h0 : L.getD 0 0 = a1 := by simp [hL]
    rw [h0]
    exact hmono _ _ (hLle _) (by omega)
  obtain ⟨hc, hd⟩ := defect_stackSet T Q hQavoid ⟨B, hBn⟩ ht0 hnest
  have hreindex : ∀ g : ℕ → ℕ, ∑ s ∈ T, g (s.val - B) = ∑ i ∈ Finset.range L.length, g i := by
    intro g
    apply Finset.sum_bij (fun s _ => s.val - B)
    · intro s hs'; simpa using (hT s hs').2
    · intro s hs' t ht' h
      have := hT s hs'; have := hT t ht'
      apply Fin.ext; omega
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      refine ⟨⟨B + i, by omega⟩, ?_, by simp⟩
      simp [T]; omega
    · intro s _; rfl
  have hsumL : L.sum = R := by simp [hL, hs]; omega
  refine ⟨stackSet T Q, ?_, ?_⟩
  · rw [hc]
    have : ∑ s ∈ T, (Q s).card = ∑ s ∈ T, (L.getD (s.val - B) 0) := by
      apply Finset.sum_congr rfl
      intro s hs'
      exact hcard _ (by have := hLle (s.val - B); omega)
    rw [this, hreindex (fun i => L.getD i 0), ← hsumL]
    have := sum_range_getD id L
    simpa using this
  · rw [hd, hFk]
    have h1 : ∑ s ∈ T, (Q s).card = R := by
      have : ∑ s ∈ T, (Q s).card = ∑ s ∈ T, (L.getD (s.val - B) 0) := by
        apply Finset.sum_congr rfl
        intro s hs'
        exact hcard _ (by have := hLle (s.val - B); omega)
      rw [this, hreindex (fun i => L.getD i 0), ← hsumL]
      have := sum_range_getD id L
      simpa using this
    have h2 : (Q ⟨B, hBn⟩).card = a1 := by
      simp only [Q, Nat.sub_self]
      have h0 : L.getD 0 0 = a1 := by simp [hL]
      rw [h0]; exact hcard _ (by omega)
    have h3 : ∑ s ∈ T, Claims.PaperLevel.defect (Q s) = (L.map (Fk k)).sum := by
      have : ∑ s ∈ T, Claims.PaperLevel.defect (Q s) = ∑ s ∈ T, Fk k (L.getD (s.val - B) 0) := by
        apply Finset.sum_congr rfl
        intro s hs'
        exact hdef _ (by have := hLle (s.val - B); omega)
      rw [this, hreindex (fun i => Fk k (L.getD i 0))]
      exact sum_range_getD (Fk k) L
    rw [h1, h2, h3]
    simp [hL]
    omega

end Arrangement
