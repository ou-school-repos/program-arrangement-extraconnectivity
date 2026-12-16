import Arrangement.Claims
import Arrangement.FractureArith
import Arrangement.HullSliceRecurrence

/-!
# Geometric part of the power-of-two fracture gap

For `S ⊆ A(n, k+1)` with `|S| = 2^d`, slice by the last coordinate.  The
deficit decomposition (`HullSliceRecurrence`) together with the partition gap
(`FractureArith`) gives `defect S + (d−1) ≤ E(2^d)` whenever the positive slice
sizes form at least two parts other than `(2^(d-1), 2^(d-1))`.

This module imports `Claims` one-way (for `defect`, `IsBox`) and is not imported
by it.
-/

namespace Arrangement

open Finset

noncomputable section
open Classical

variable {n k : ℕ}

/-- The positive last-coordinate slice sizes of `S`, in symbol order. -/
def posSliceSizes (S : Finset (ArrVertex n (k + 1))) : List ℕ :=
  ((List.finRange n).map (fun s => (sliceAt S s).card)).filter (fun a => 0 < a)

lemma fg_sum_filter_pos (l : List ℕ) : (l.filter (fun a => 0 < a)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : 0 < a
    · simp [h, ih]
    · have : a = 0 := by omega
      subst this; simp [ih]

lemma fg_foldr_max_filter_pos (l : List ℕ) :
    (l.filter (fun a => 0 < a)).foldr max 0 = l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : 0 < a
    · simp [h, ih]
    · have : a = 0 := by omega
      subst this; simp [ih]

lemma fg_map_E_sum_filter_pos (l : List ℕ) :
    ((l.filter (fun a => 0 < a)).map E_seq).sum = (l.map E_seq).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : 0 < a
    · simp [h, ih]
    · have : a = 0 := by omega
      subst this; simp [ih, E_seq]

lemma posSliceSizes_pos (S : Finset (ArrVertex n (k + 1))) :
    ∀ a ∈ posSliceSizes S, 0 < a := by
  intro a ha
  unfold posSliceSizes at ha
  simpa using (List.mem_filter.mp ha).2

lemma posSliceSizes_sum (S : Finset (ArrVertex n (k + 1))) :
    (posSliceSizes S).sum = S.card := by
  unfold posSliceSizes
  rw [fg_sum_filter_pos, ← Fin.sum_univ_def]
  exact sum_card_sliceAt S

lemma posSliceSizes_max (S : Finset (ArrVertex n (k + 1))) :
    (posSliceSizes S).foldr max 0 = maxSliceSize S := by
  unfold posSliceSizes maxSliceSize
  rw [fg_foldr_max_filter_pos]

lemma posSliceSizes_E (S : Finset (ArrVertex n (k + 1))) :
    ((posSliceSizes S).map E_seq).sum = ∑ s : Fin n, E_seq (sliceAt S s).card := by
  unfold posSliceSizes
  rw [fg_map_E_sum_filter_pos, Fin.sum_univ_def, List.map_map]
  rfl

/-- **Many-slice case.** If `|S| = 2^d`, `d ≥ 1`, and the positive last-coordinate
slice sizes form at least two parts other than `(2^(d-1), 2^(d-1))`, then
`defect S + (d−1) ≤ E(2^d)`. -/
theorem many_slice_deficit (d : ℕ) (S : Finset (ArrVertex n (k + 1))) (hd : 1 ≤ d)
    (hS : S.card = 2 ^ d) (hlen : 2 ≤ (posSliceSizes S).length)
    (hne : posSliceSizes S ≠ [2 ^ (d - 1), 2 ^ (d - 1)]) :
    Claims.PaperLevel.defect S + (d - 1) ≤ E_seq (2 ^ d) := by
  have hgap := partition_gap_arith d (posSliceSizes S) hd (posSliceSizes_pos S)
    hlen (by rw [posSliceSizes_sum, hS]) hne
  rw [posSliceSizes_E, posSliceSizes_max] at hgap
  obtain ⟨hM, hsum, hdec⟩ := deficit_slice_decomposition S
  have hbound := sum_unique_roots_lower_bound S.card S rfl
  have hMR : maxSliceSize S ≤ S.card := hM.trans (card_pool_le S)
  unfold Claims.PaperLevel.defect
  rw [hS] at hdec hsum hMR hbound ⊢
  omega

/-! ## Boxes of size `2^d` are full products of disjoint pools -/

lemma card_pool_prod {k d : ℕ} (J : Finset (Fin k)) (P : Fin k → Finset (Fin n))
    (hJ : J.card = d) (h2 : ∀ p ∈ J, (P p).card = 2) (h1 : ∀ p ∉ J, (P p).card = 1) :
    (Fintype.piFinset P).card = 2 ^ d := by
  rw [Fintype.card_piFinset, ← Finset.prod_mul_prod_compl J]
  have hA : ∏ p ∈ J, (P p).card = 2 ^ d := by
    rw [Finset.prod_congr rfl h2]; simp [hJ]
  have hB : ∏ p ∈ Jᶜ, (P p).card = 1 := by
    rw [Finset.prod_congr rfl (fun p hp => h1 p (Finset.mem_compl.mp hp))]; simp
  rw [hA, hB, mul_one]

/-- A box of size `2^d` is the full product of its pools: every choice function is
an injective tuple, and `S.image val = piFinset P`. -/
lemma box_image_eq {k d : ℕ} {S : Finset (ArrVertex n k)} {J : Finset (Fin k)}
    {P : Fin k → Finset (Fin n)} (hJ : J.card = d) (h2 : ∀ p ∈ J, (P p).card = 2)
    (h1 : ∀ p ∉ J, (P p).card = 1) (hmem : ∀ v : ArrVertex n k, v ∈ S ↔ ∀ p, v.1 p ∈ P p)
    (hS : S.card = 2 ^ d) :
    S.image (fun v : ArrVertex n k => v.1) = Fintype.piFinset P := by
  have hsub : S.image (fun v : ArrVertex n k => v.1) ⊆ Fintype.piFinset P := by
    intro f hf
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hf
    exact Fintype.mem_piFinset.mpr ((hmem v).mp hv)
  apply Finset.eq_of_subset_of_card_le hsub
  have hinj : Function.Injective (fun v : ArrVertex n k => v.1) :=
    fun a b h => Subtype.ext h
  rw [card_pool_prod J P hJ h2 h1, Finset.card_image_of_injective _ hinj, hS]

lemma box_combos_injective {k d : ℕ} {S : Finset (ArrVertex n k)} {J : Finset (Fin k)}
    {P : Fin k → Finset (Fin n)} (hJ : J.card = d) (h2 : ∀ p ∈ J, (P p).card = 2)
    (h1 : ∀ p ∉ J, (P p).card = 1) (hmem : ∀ v : ArrVertex n k, v ∈ S ↔ ∀ p, v.1 p ∈ P p)
    (hS : S.card = 2 ^ d) (f : Fin k → Fin n) (hf : ∀ p, f p ∈ P p) :
    Function.Injective f := by
  have := box_image_eq hJ h2 h1 hmem hS
  have hmem' : f ∈ S.image (fun v : ArrVertex n k => v.1) := by
    rw [this]; exact Fintype.mem_piFinset.mpr hf
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hmem'
  exact v.2

/-- In a box of size `2^d`, a doubled coordinate `p ∈ J` has root fibers of size ≥ 2
(swap the `p`-symbol), so `2·|π_p S| ≤ |S|`. -/
lemma box_two_mul_unique_roots_le {k d : ℕ} {S : Finset (ArrVertex n k)}
    {J : Finset (Fin k)} {P : Fin k → Finset (Fin n)} (hJ : J.card = d)
    (h2 : ∀ p ∈ J, (P p).card = 2) (h1 : ∀ p ∉ J, (P p).card = 1)
    (hmem : ∀ v : ArrVertex n k, v ∈ S ↔ ∀ p, v.1 p ∈ P p) (hS : S.card = 2 ^ d)
    (p : Fin k) (hp : p ∈ J) : 2 * unique_roots p S ≤ S.card := by
  have hinj := box_combos_injective hJ h2 h1 hmem hS
  unfold unique_roots
  apply Finset.mul_card_image_le_card
  intro a ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
  have hcard : 1 < (P p).card := by rw [h2 p hp]; norm_num
  obtain ⟨y, hyP, hyv⟩ := Finset.exists_mem_ne hcard (v.1 p)
  set w : Fin k → Fin n := Function.update v.1 p y with hw
  have hwP : ∀ q, w q ∈ P q := by
    intro q
    by_cases hq : q = p
    · subst hq; simpa [hw] using hyP
    · simpa [hw, Function.update_of_ne hq] using (hmem v).mp hv q
  have hwinj : Function.Injective w := hinj w hwP
  let w' : ArrVertex n k := ⟨w, hwinj⟩
  have hw'S : w' ∈ S := (hmem w').mpr hwP
  have hne : w' ≠ v := by
    intro h
    have := congrArg (fun u : ArrVertex n k => u.1 p) h
    simp [w', hw] at this
    exact hyv this
  have hroot : drop_pos w' p = drop_pos v p := by
    funext q
    simp [drop_pos, w', hw, Function.update_of_ne q.2]
  have hsub : ({v, w'} : Finset (ArrVertex n k)) ⊆
      S.filter (fun x => drop_pos x p = drop_pos v p) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨hv, rfl⟩
    · rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_filter.mpr ⟨hw'S, hroot⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair hne.symm] at this

/-- **A box of size `2^d` has maximal defect.** -/
theorem box_defect {k d : ℕ} (S : Finset (ArrVertex n k)) (hS : S.card = 2 ^ d)
    (hbox : Claims.PaperLevel.IsBox d S) :
    Claims.PaperLevel.defect S = E_seq (2 ^ d) := by
  obtain ⟨J, P, hJ, h2, h1, hmem⟩ := hbox
  have hup := sum_unique_roots_lower_bound S.card S rfl
  have hpow : 2 * E_seq (2 ^ d) = d * 2 ^ d := E_seq_pow d
  have hle : ∀ p : Fin k, 2 * unique_roots p S +
      (if p ∈ J then S.card else 0) ≤ 2 * S.card := by
    intro p
    by_cases hp : p ∈ J
    · have := box_two_mul_unique_roots_le hJ h2 h1 hmem hS p hp
      simp only [hp, ite_true]; omega
    · have := unique_roots_le_card_gen p S
      simp only [hp, ite_false]; omega
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset (Fin k))) => hle p)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, hJ, smul_eq_mul, ← sum_unique_roots_eq_sum] at hsum
  have hroots := sum_unique_roots_le_card_mul S
  unfold Claims.PaperLevel.defect
  rw [hS] at hup hroots hsum ⊢
  have hd : d * 2 ^ d = 2 * E_seq (2 ^ d) := hpow.symm
  have hk : k * (2 * 2 ^ d) = 2 * (2 ^ d * k) := by ring
  generalize 2 ^ d * k = M at *
  omega

/-! ## Slices and lifting boxes -/

lemma mem_iff_slice (S : Finset (ArrVertex n (k + 1))) (v : ArrVertex n (k + 1)) :
    v ∈ S ↔ projLast v ∈ sliceAt S (lastSym v) := by
  constructor
  · intro hv; exact mem_sliceAt.mpr ⟨v, hv, rfl, rfl⟩
  · intro h
    obtain ⟨u, hu, hs, hp⟩ := mem_sliceAt.mp h
    have : u = v := eq_of_projLast_eq_of_lastSym_eq hp hs
    exact this ▸ hu

lemma slice_card_le_max (S : Finset (ArrVertex n (k + 1))) (s : Fin n) :
    (sliceAt S s).card ≤ maxSliceSize S := by
  unfold maxSliceSize
  exact fz_le_foldr_max _ _ (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)

/-- A single nonempty slice that is a `d`-box lifts to a `d`-box. -/
lemma isBox_lift_single {d : ℕ} {S : Finset (ArrVertex n (k + 1))} {Q : Finset (ArrVertex n k)}
    (s0 : Fin n) (hS : ∀ v, v ∈ S ↔ lastSym v = s0 ∧ projLast v ∈ Q)
    (hQ : Claims.PaperLevel.IsBox d Q) : Claims.PaperLevel.IsBox d S := by
  obtain ⟨J, P, hJ, h2, h1, hm⟩ := hQ
  refine ⟨J.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩,
    Fin.lastCases (motive := fun _ => Finset (Fin n)) {s0} P, ?_, ?_, ?_, ?_⟩
  · simpa using hJ
  · intro p hp
    induction p using Fin.lastCases with
    | last => simp at hp
    | cast j =>
      have : j ∈ J := by simpa using hp
      simpa using h2 j this
  · intro p hp
    induction p using Fin.lastCases with
    | last => simp
    | cast j =>
      have : j ∉ J := by simpa using hp
      simpa using h1 j this
  · intro v
    rw [hS v, Fin.forall_fin_succ']
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Finset.mem_singleton]
    constructor
    · rintro ⟨hl, hq⟩
      exact ⟨fun j => (hm (projLast v)).mp hq j, hl⟩
    · rintro ⟨hj, hl⟩
      exact ⟨hl, (hm (projLast v)).mpr hj⟩

/-- Two equal nonempty slices that are `(d−1)`-boxes lift to a `d`-box. -/
lemma isBox_lift_double {d : ℕ} {S : Finset (ArrVertex n (k + 1))} {Q : Finset (ArrVertex n k)}
    (s1 s2 : Fin n) (h12 : s1 ≠ s2)
    (hS : ∀ v, v ∈ S ↔ (lastSym v = s1 ∨ lastSym v = s2) ∧ projLast v ∈ Q)
    (hQ : Claims.PaperLevel.IsBox d Q) : Claims.PaperLevel.IsBox (d + 1) S := by
  obtain ⟨J, P, hJ, h2, h1, hm⟩ := hQ
  refine ⟨insert (Fin.last k) (J.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩),
    Fin.lastCases (motive := fun _ => Finset (Fin n)) {s1, s2} P, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp)]; simpa using hJ
  · intro p hp
    induction p using Fin.lastCases with
    | last => simpa using Finset.card_pair h12
    | cast j =>
      have : j ∈ J := by simpa using hp
      simpa using h2 j this
  · intro p hp
    induction p using Fin.lastCases with
    | last => simp at hp
    | cast j =>
      have : j ∉ J := by simpa using hp
      simpa using h1 j this
  · intro v
    rw [hS v, Fin.forall_fin_succ']
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hl, hq⟩
      exact ⟨fun j => (hm (projLast v)).mp hq j, hl⟩
    · rintro ⟨hj, hl⟩
      exact ⟨hl, (hm (projLast v)).mpr hj⟩

end

end Arrangement
