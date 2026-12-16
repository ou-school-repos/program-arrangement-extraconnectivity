import Arrangement.FractureDefs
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

/-- Two distinct boxes of the same size `2^e` overlap in at most half of it. -/
lemma box_inter_le_half {k e : ℕ} {Q1 Q2 : Finset (ArrVertex n k)}
    (hQ1 : Claims.PaperLevel.IsBox e Q1) (hQ2 : Claims.PaperLevel.IsBox e Q2)
    (hc1 : Q1.card = 2 ^ e) (hc2 : Q2.card = 2 ^ e) (hne : Q1 ≠ Q2) :
    2 * (Q1 ∩ Q2).card ≤ 2 ^ e := by
  obtain ⟨J1, P1, hJ1, h21, h11, hm1⟩ := hQ1
  obtain ⟨J2, P2, hJ2, h22, h12, hm2⟩ := hQ2
  have hnsub : ¬ Q1 ⊆ Q2 := by
    intro h
    exact hne (Finset.eq_of_subset_of_card_le h (by omega))
  obtain ⟨v, hv1, hv2⟩ := Finset.not_subset.mp hnsub
  have : ∃ j0, v.1 j0 ∉ P2 j0 := by
    by_contra hall
    exact hv2 ((hm2 v).mpr (fun j => by_contra (fun h => hall ⟨j, h⟩)))
  obtain ⟨j0, hj0⟩ := this
  have hj01 : v.1 j0 ∈ P1 j0 := (hm1 v).mp hv1 j0
  have hP1card : (P1 j0).card = 1 ∨ (P1 j0).card = 2 := by
    by_cases hj : j0 ∈ J1
    · right; exact h21 j0 hj
    · left; exact h11 j0 hj
  have hhalf : 2 * (P1 j0 ∩ P2 j0).card ≤ (P1 j0).card := by
    have hlt : (P1 j0 ∩ P2 j0).card < (P1 j0).card := by
      apply Finset.card_lt_card
      refine ⟨Finset.inter_subset_left, fun h => hj0 ?_⟩
      exact (Finset.mem_inter.mp (h hj01)).2
    omega
  have hsub : (Q1 ∩ Q2).image (fun w : ArrVertex n k => w.1) ⊆
      Fintype.piFinset (fun j => P1 j ∩ P2 j) := by
    intro f hf
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hf
    rw [Finset.mem_inter] at hw
    exact Fintype.mem_piFinset.mpr (fun j => Finset.mem_inter.mpr
      ⟨(hm1 w).mp hw.1 j, (hm2 w).mp hw.2 j⟩)
  have hinj : Function.Injective (fun w : ArrVertex n k => w.1) := fun a b h => Subtype.ext h
  have hcard : (Q1 ∩ Q2).card ≤ ∏ j, (P1 j ∩ P2 j).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj, Fintype.card_piFinset] at this
  have hP1 : ∏ j, (P1 j).card = 2 ^ e := by
    rw [← Fintype.card_piFinset]; exact card_pool_prod J1 P1 hJ1 h21 h11
  have hrest : ∏ j ∈ Finset.univ.erase j0, (P1 j ∩ P2 j).card ≤
      ∏ j ∈ Finset.univ.erase j0, (P1 j).card :=
    Finset.prod_le_prod (fun j _ => Finset.card_le_card Finset.inter_subset_left)
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (P1 j ∩ P2 j).card) (Finset.mem_univ j0)]
    at hcard
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (P1 j).card) (Finset.mem_univ j0)] at hP1
  calc 2 * (Q1 ∩ Q2).card
      ≤ 2 * ((P1 j0 ∩ P2 j0).card * ∏ j ∈ Finset.univ.erase j0, (P1 j ∩ P2 j).card) :=
        Nat.mul_le_mul_left 2 hcard
    _ = (2 * (P1 j0 ∩ P2 j0).card) * ∏ j ∈ Finset.univ.erase j0, (P1 j ∩ P2 j).card := by ring
    _ ≤ (P1 j0).card * ∏ j ∈ Finset.univ.erase j0, (P1 j).card :=
        Nat.mul_le_mul hhalf hrest
    _ = 2 ^ e := hP1

/-! ## Basic facts feeding the induction -/

lemma defect_le_E {m : ℕ} (W : Finset (ArrVertex n m)) :
    Claims.PaperLevel.defect W ≤ E_seq W.card := by
  have := sum_unique_roots_lower_bound W.card W rfl
  unfold Claims.PaperLevel.defect
  omega

lemma defect_empty {m : ℕ} : Claims.PaperLevel.defect (∅ : Finset (ArrVertex n m)) = 0 := by
  simp [Claims.PaperLevel.defect]

/-- Singletons are `0`-boxes. -/
lemma isBox_zero_of_card_one {m : ℕ} {S : Finset (ArrVertex n m)} (h : S.card = 1) :
    Claims.PaperLevel.IsBox 0 S := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
  refine ⟨∅, fun p => {v.1 p}, by simp, by simp, by simp, ?_⟩
  intro w
  simp only [Finset.mem_singleton, Finset.mem_singleton]
  constructor
  · rintro rfl p; rfl
  · intro hw; exact Subtype.ext (funext hw)

lemma card_le_one_arr_zero (S : Finset (ArrVertex n 0)) : S.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a _ b _
  exact Subtype.ext (funext fun i => i.elim0)

/-- Exact decomposition of the deficit along the last coordinate, without
truncated subtraction on the left. -/
lemma delta_decomp (S : Finset (ArrVertex n (k + 1))) :
    E_seq S.card = Claims.PaperLevel.defect S +
      (((projectionPool S).card - maxSliceSize S) +
        (E_seq S.card - ((S.card - maxSliceSize S) + ∑ s : Fin n, E_seq (sliceAt S s).card)) +
        ∑ s : Fin n, (E_seq (sliceAt S s).card - Claims.PaperLevel.defect (sliceAt S s))) := by
  obtain ⟨-, -, hdec⟩ := deficit_slice_decomposition S
  have hD := defect_le_E S
  unfold Claims.PaperLevel.defect at hD ⊢
  omega

/-! ## The induction step, by number of nonempty slices -/

/-- Induction hypothesis shape, one coordinate lower. -/
def GapIH (n k : ℕ) : Prop :=
  ∀ (d : ℕ) (W : Finset (ArrVertex n k)), W.card = 2 ^ d → ¬ Claims.PaperLevel.IsBox d W →
    Claims.PaperLevel.defect W + max 1 (d - 1) ≤ E_seq (2 ^ d)

lemma slice_card_sum_single (S : Finset (ArrVertex n (k + 1))) (s0 : Fin n)
    (hz : ∀ s, s ≠ s0 → sliceAt S s = ∅) : (sliceAt S s0).card = S.card := by
  rw [← sum_card_sliceAt S, Finset.sum_eq_single s0]
  · intro s _ hs; rw [hz s hs]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mem_iff_single (S : Finset (ArrVertex n (k + 1))) (s0 : Fin n)
    (hz : ∀ s, s ≠ s0 → sliceAt S s = ∅) (v : ArrVertex n (k + 1)) :
    v ∈ S ↔ lastSym v = s0 ∧ projLast v ∈ sliceAt S s0 := by
  rw [mem_iff_slice S v]
  by_cases h : lastSym v = s0
  · rw [h]; simp
  · rw [hz _ h]; simp [h]

theorem case_single (IH : GapIH n k) {d : ℕ} (S : Finset (ArrVertex n (k + 1)))
    (hS : S.card = 2 ^ d) (hnb : ¬ Claims.PaperLevel.IsBox d S) (s0 : Fin n)
    (hz : ∀ s, s ≠ s0 → sliceAt S s = ∅) :
    Claims.PaperLevel.defect S + max 1 (d - 1) ≤ E_seq (2 ^ d) := by
  have hQ : (sliceAt S s0).card = 2 ^ d := (slice_card_sum_single S s0 hz).trans hS
  have hQnb : ¬ Claims.PaperLevel.IsBox d (sliceAt S s0) := fun hb =>
    hnb (isBox_lift_single s0 (mem_iff_single S s0 hz) hb)
  have hih := IH d _ hQ hQnb
  have hdec := delta_decomp S
  have hMge : 2 ^ d ≤ maxSliceSize S := hQ ▸ slice_card_le_max S s0
  have hPle : (projectionPool S).card ≤ 2 ^ d := hS ▸ card_pool_le S
  have hsumE : ∑ s : Fin n, E_seq (sliceAt S s).card = E_seq (2 ^ d) := by
    rw [Finset.sum_eq_single s0, hQ]
    · intro s _ hs; rw [hz s hs]; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsumD : ∑ s : Fin n, (E_seq (sliceAt S s).card - Claims.PaperLevel.defect (sliceAt S s))
      = E_seq (2 ^ d) - Claims.PaperLevel.defect (sliceAt S s0) := by
    rw [Finset.sum_eq_single s0, hQ]
    · intro s _ hs; rw [hz s hs]; simp [defect_empty, E_seq]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hS] at hdec
  rw [hsumE, hsumD] at hdec
  have hdQ := defect_le_E (sliceAt S s0)
  rw [hQ] at hdQ
  omega

lemma two_unequal_arith (d a b M : ℕ) (hab : a + b = 2 ^ d) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hne : a ≠ b) (hM : max a b ≤ M) (hMN : M ≤ 2 ^ d) :
    2 ≤ d ∧ (2 ^ d - M) + E_seq a + E_seq b + (d - 1) ≤ E_seq (2 ^ d) := by
  have hd2 : 2 ≤ d := by
    by_contra h
    have : d ≤ 1 := by omega
    have h2 : 2 ^ d ≤ 2 := by
      calc 2 ^ d ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) this
        _ = 2 := by norm_num
    omega
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have hpow : 2 ^ (e + 2) = 2 * 2 ^ (e + 1) := by ring
  refine ⟨hd2, ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · -- a < b, lo = a
    have := two_part_gap e b a (by omega) ha (by omega)
    have hMb : b ≤ M := le_trans (le_max_right _ _) hM
    omega
  · have := two_part_gap e a b hab hb (by omega)
    have hMa : a ≤ M := le_trans (le_max_left _ _) hM
    omega

lemma sum_two_support {f : Fin n → ℕ} (s1 s2 : Fin n) (h12 : s1 ≠ s2)
    (hf : ∀ s, s ≠ s1 → s ≠ s2 → f s = 0) : ∑ s, f s = f s1 + f s2 := by
  rw [← Finset.sum_pair h12]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro s _ hs
  apply hf s <;> (intro h; apply hs; simp [h])

theorem case_two_unequal {d : ℕ} (S : Finset (ArrVertex n (k + 1)))
    (hS : S.card = 2 ^ d) (s1 s2 : Fin n) (h12 : s1 ≠ s2)
    (hz : ∀ s, s ≠ s1 → s ≠ s2 → sliceAt S s = ∅)
    (ha : 1 ≤ (sliceAt S s1).card) (hb : 1 ≤ (sliceAt S s2).card)
    (hne : (sliceAt S s1).card ≠ (sliceAt S s2).card) :
    Claims.PaperLevel.defect S + max 1 (d - 1) ≤ E_seq (2 ^ d) := by
  have hcard : (sliceAt S s1).card + (sliceAt S s2).card = 2 ^ d := by
    rw [← hS, ← sum_card_sliceAt S]
    symm
    apply sum_two_support s1 s2 h12
    intro s h1 h2; rw [hz s h1 h2]; rfl
  have hE : ∑ s : Fin n, E_seq (sliceAt S s).card =
      E_seq (sliceAt S s1).card + E_seq (sliceAt S s2).card := by
    apply sum_two_support (f := fun s => E_seq (sliceAt S s).card) s1 s2 h12
    intro s h1 h2; simp [hz s h1 h2, E_seq]
  have hM1 := slice_card_le_max S s1
  have hM2 := slice_card_le_max S s2
  have hMN : maxSliceSize S ≤ 2 ^ d := hS ▸ (maxSliceSize_le_pool S).trans (card_pool_le S)
  obtain ⟨hd2, harith⟩ := two_unequal_arith d _ _ (maxSliceSize S) hcard ha hb hne
    (max_le hM1 hM2) hMN
  have hdec := delta_decomp S
  rw [hS, hE] at hdec
  omega

lemma half_arith (e i : ℕ) (hi : 2 * i ≤ 2 ^ e) : max 1 e ≤ 2 ^ e - i := by
  rcases Nat.lt_or_ge e 2 with he | he
  · interval_cases e <;> simp <;> omega
  · obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    have hp : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
    have hlt := Nat.lt_two_pow_self (n := f)
    omega

lemma slice_support_eq (S : Finset (ArrVertex n (k + 1))) (s1 s2 : Fin n)
    (hz : ∀ s, s ≠ s1 → s ≠ s2 → sliceAt S s = ∅) :
    projectionPool S = sliceAt S s1 ∪ sliceAt S s2 := by
  apply Finset.Subset.antisymm
  · intro q hq
    obtain ⟨v, hv, rfl⟩ := mem_projectionPool.mp hq
    have := (mem_iff_slice S v).mp hv
    by_cases h1 : lastSym v = s1
    · rw [h1] at this; exact Finset.mem_union_left _ this
    · by_cases h2 : lastSym v = s2
      · rw [h2] at this; exact Finset.mem_union_right _ this
      · rw [hz _ h1 h2] at this; simp at this
  · exact Finset.union_subset (sliceAt_subset_pool S s1) (sliceAt_subset_pool S s2)

theorem case_equal_half (IH : GapIH n k) {d : ℕ} (S : Finset (ArrVertex n (k + 1)))
    (hS : S.card = 2 ^ d) (hnb : ¬ Claims.PaperLevel.IsBox d S) (s1 s2 : Fin n)
    (h12 : s1 ≠ s2) (hz : ∀ s, s ≠ s1 → s ≠ s2 → sliceAt S s = ∅)
    (ha : 1 ≤ (sliceAt S s1).card) (hEq : (sliceAt S s1).card = (sliceAt S s2).card) :
    Claims.PaperLevel.defect S + max 1 (d - 1) ≤ E_seq (2 ^ d) := by
  have hsum : (sliceAt S s1).card + (sliceAt S s2).card = 2 ^ d := by
    rw [← hS, ← sum_card_sliceAt S]
    symm
    apply sum_two_support s1 s2 h12
    intro s h1 h2; rw [hz s h1 h2]; rfl
  have hd1 : 1 ≤ d := by
    by_contra h
    have : d = 0 := by omega
    subst this
    simp at hsum; omega
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hh : (sliceAt S s1).card = 2 ^ e := by
    have : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
    omega
  have hh2 : (sliceAt S s2).card = 2 ^ e := by omega
  have hE : ∑ s : Fin n, E_seq (sliceAt S s).card =
      E_seq (sliceAt S s1).card + E_seq (sliceAt S s2).card := by
    apply sum_two_support (f := fun s => E_seq (sliceAt S s).card) s1 s2 h12
    intro s h1 h2; simp [hz s h1 h2, E_seq]
  have hD : ∑ s : Fin n, (E_seq (sliceAt S s).card - Claims.PaperLevel.defect (sliceAt S s)) =
      (E_seq (sliceAt S s1).card - Claims.PaperLevel.defect (sliceAt S s1)) +
      (E_seq (sliceAt S s2).card - Claims.PaperLevel.defect (sliceAt S s2)) := by
    apply sum_two_support (f := fun s =>
      E_seq (sliceAt S s).card - Claims.PaperLevel.defect (sliceAt S s)) s1 s2 h12
    intro s h1 h2; simp [hz s h1 h2, defect_empty, E_seq]
  have hMge : 2 ^ e ≤ maxSliceSize S := hh ▸ slice_card_le_max S s1
  have hMle : maxSliceSize S ≤ 2 ^ e := by
    unfold maxSliceSize
    apply foldr_max_le_of_forall
    intro x hx
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx
    by_cases h1 : s = s1
    · rw [h1, hh]
    · by_cases h2 : s = s2
      · rw [h2, hh2]
      · rw [hz s h1 h2]; simp
  have hM : maxSliceSize S = 2 ^ e := le_antisymm hMle hMge
  have hdec := delta_decomp S
  rw [hS, hE, hD, hM, hh, hh2] at hdec
  have hpool := slice_support_eq S s1 s2 hz
  have hpow : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
  have hEN : E_seq (2 ^ (e + 1)) = 2 * E_seq (2 ^ e) + 2 ^ e := E_two_pow_succ e
  have hdQ1 := defect_le_E (sliceAt S s1)
  have hdQ2 := defect_le_E (sliceAt S s2)
  rw [hh] at hdQ1; rw [hh2] at hdQ2
  by_cases hQeq : sliceAt S s1 = sliceAt S s2
  · -- equal slices
    have hP : (projectionPool S).card = 2 ^ e := by
      rw [hpool, ← hQeq, Finset.union_self, hh]
    have hQnb : ¬ Claims.PaperLevel.IsBox e (sliceAt S s1) := by
      intro hb
      apply hnb
      refine isBox_lift_double s1 s2 h12 ?_ hb
      intro v
      rw [mem_iff_slice S v]
      by_cases h1 : lastSym v = s1
      · rw [h1]; simp
      · by_cases h2 : lastSym v = s2
        · rw [h2, ← hQeq]; simp
        · rw [hz _ h1 h2]; simp [h1, h2]
    have hih := IH e _ hh hQnb
    rw [← hQeq] at hdec
    omega
  · -- distinct slices
    have hinter : ((sliceAt S s1) ∩ (sliceAt S s2)).card < 2 ^ e := by
      by_contra hge
      have hle : ((sliceAt S s1) ∩ (sliceAt S s2)).card ≤ (sliceAt S s1).card :=
        Finset.card_le_card Finset.inter_subset_left
      have hsub : sliceAt S s1 ⊆ sliceAt S s2 := by
        have h1 : (sliceAt S s1) ∩ (sliceAt S s2) = sliceAt S s1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        rw [← h1]; exact Finset.inter_subset_right
      exact hQeq (Finset.eq_of_subset_of_card_le hsub (by omega))
    have hP : (projectionPool S).card + ((sliceAt S s1) ∩ (sliceAt S s2)).card = 2 * 2 ^ e := by
      rw [hpool, Finset.card_union_add_card_inter, hh, hh2]; ring
    by_cases hb1 : Claims.PaperLevel.IsBox e (sliceAt S s1)
    · by_cases hb2 : Claims.PaperLevel.IsBox e (sliceAt S s2)
      · have hhalf := box_inter_le_half hb1 hb2 hh hh2 hQeq
        have := half_arith e _ hhalf
        omega
      · have hih := IH e _ hh2 hb2
        have hge : max 1 (e - 1) ≤ max 1 e := by omega
        omega
    · have hih := IH e _ hh hb1
      omega

lemma length_filter_pos_map (f : Fin n → ℕ) (l : List (Fin n)) :
    ((l.map f).filter (fun a => 0 < a)).length =
      (l.map (fun x => if 0 < f x then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : 0 < f a
    · simp [h, ih, add_comm]
    · simp [h, ih]

lemma length_posSliceSizes (S : Finset (ArrVertex n (k + 1))) :
    (posSliceSizes S).length =
      (Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)).card := by
  unfold posSliceSizes
  rw [length_filter_pos_map, Finset.card_filter, Fin.sum_univ_def]

/-- Three or more nonempty slices. -/
theorem case_many (S : Finset (ArrVertex n (k + 1))) {d : ℕ} (hS : S.card = 2 ^ d)
    (h3 : 3 ≤ (Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)).card) :
    Claims.PaperLevel.defect S + max 1 (d - 1) ≤ E_seq (2 ^ d) := by
  have hlen : 3 ≤ (posSliceSizes S).length := by rw [length_posSliceSizes]; exact h3
  have hle := fz_length_le_sum (posSliceSizes S) (posSliceSizes_pos S)
  rw [posSliceSizes_sum, hS] at hle
  have hd2 : 2 ≤ d := by
    by_contra h
    have : d ≤ 1 := by omega
    have : 2 ^ d ≤ 2 := by
      calc 2 ^ d ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) this
        _ = 2 := by norm_num
    omega
  have hne : posSliceSizes S ≠ [2 ^ (d - 1), 2 ^ (d - 1)] := by
    intro h; rw [h] at hlen; simp at hlen
  have := many_slice_deficit d S (by omega) hS (by omega) hne
  omega

/-- **Induction on `k`.** A `2^d`-set that is not a `d`-box has defect at least
`max 1 (d−1)` below `E(2^d)`. -/
theorem nonbox_gap_aux (n : ℕ) : ∀ (k : ℕ), GapIH n k := by
  intro k
  induction k with
  | zero =>
    intro d W hW hnb
    exfalso
    have h1 := card_le_one_arr_zero W
    have hd : d = 0 := by
      by_contra h
      have : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    subst hd
    exact hnb (isBox_zero_of_card_one (by simpa using hW))
  | succ k ih =>
    intro d S hS hnb
    classical
    set SS := Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card) with hSS
    have hmemSS : ∀ s, s ∈ SS ↔ 0 < (sliceAt S s).card := by
      intro s; simp [hSS]
    have hzero : ∀ s, s ∉ SS → sliceAt S s = ∅ := by
      intro s hs
      have : (sliceAt S s).card = 0 := by
        have := (hmemSS s).not.mp hs; omega
      exact Finset.card_eq_zero.mp this
    have hSSpos : 0 < SS.card := by
      by_contra h
      have h0 : SS = ∅ := Finset.card_eq_zero.mp (by omega)
      have : ∀ s, (sliceAt S s).card = 0 := by
        intro s
        have : s ∉ SS := by rw [h0]; simp
        rw [hzero s this]; rfl
      have hsum := sum_card_sliceAt S
      simp [this] at hsum
      have : 0 < 2 ^ d := Nat.two_pow_pos d
      omega
    rcases Nat.lt_or_ge SS.card 3 with h3 | h3
    · have hc : SS.card = 1 ∨ SS.card = 2 := by omega
      rcases hc with hc | hc
      · obtain ⟨s0, hs0⟩ := Finset.card_eq_one.mp hc
        exact case_single ih S hS hnb s0 (fun s hs => hzero s (by rw [hs0]; simpa using hs))
      · obtain ⟨s1, s2, h12, hs12⟩ := Finset.card_eq_two.mp hc
        have hz : ∀ s, s ≠ s1 → s ≠ s2 → sliceAt S s = ∅ := by
          intro s h1 h2
          apply hzero; rw [hs12]; simp [h1, h2]
        have ha : 1 ≤ (sliceAt S s1).card := (hmemSS s1).mp (by rw [hs12]; simp)
        have hb : 1 ≤ (sliceAt S s2).card := (hmemSS s2).mp (by rw [hs12]; simp)
        by_cases hEq : (sliceAt S s1).card = (sliceAt S s2).card
        · exact case_equal_half ih S hS hnb s1 s2 h12 hz ha hEq
        · exact case_two_unequal S hS s1 s2 h12 hz ha hb hEq
    · exact case_many S hS h3

/-- **Power-of-two fracture gap and equality** (paper Thm `fracture`), unconditional. -/
theorem power_of_two_fracture_gap : Claims.PaperLevel.PowerOfTwoFractureGap := by
  intro n k d S hS
  refine ⟨⟨fun heq => ?_, fun hb => box_defect S hS hb⟩, fun hnb => ?_⟩
  · by_contra hnb
    have := nonbox_gap_aux n k d S hS hnb
    omega
  · have := nonbox_gap_aux n k d S hS hnb
    omega

end

end Arrangement
