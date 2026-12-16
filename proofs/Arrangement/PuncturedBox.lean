import Arrangement.PuncturedBoxArith

/-!
# Punctured-box rigidity and collision bound

For `k ≥ 2` and `S ⊆ A(n, k+1)` of size `2^(k+1) - 1` with maximal defect
`E(2^(k+1) - 1)`:

1. the positive last-coordinate slice sizes are exactly `{2^k, 2^k - 1}`;
2. `S` is a `(k+1)`-box with one vertex erased;
3. hence `cross_collisions S ≤ k`.
-/

namespace Arrangement
open Finset

noncomputable section
open Classical

/-- Extract a positive slice symbol from membership in `posSliceSizes`. -/
lemma exists_slice_of_mem_posSliceSizes {n k : ℕ}
    {S : Finset (ArrVertex n (k + 1))} {a : ℕ} (ha : a ∈ posSliceSizes S) :
    ∃ s : Fin n, (sliceAt S s).card = a ∧ 0 < a := by
  unfold posSliceSizes at ha
  rw [List.mem_filter] at ha
  obtain ⟨hmem, hpos⟩ := ha
  rw [List.mem_map] at hmem
  obtain ⟨s, -, hcard⟩ := hmem
  have hpos' : 0 < a := by simpa using hpos
  exact ⟨s, hcard, hpos'⟩

/-- **Step 1 (list form).** At volume `2^(k+1) - 1` (`k ≥ 2`), a zero-deficit
set has positive slice sizes a permutation of `[2^k - 1, 2^k]`. -/
theorem punctured_slice_sizes_perm {n k : ℕ} (hk : 2 ≤ k)
    (S : Finset (ArrVertex n (k + 1)))
    (hS : S.card = 2 ^ (k + 1) - 1)
    (hD : Claims.PaperLevel.defect S = E_seq (2 ^ (k + 1) - 1)) :
    (posSliceSizes S).Perm [2 ^ k - 1, 2 ^ k] := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hzero : E_seq S.card = Claims.PaperLevel.defect S := by rw [hS, hD]
  have hdec := zero_deficit_slice_decomposition S hzero
  have hMle := maxSliceSize_le_pool S
  have hPle := card_pool_le S
  have hpart := hdec.2.1
  have hslicezero := hdec.2.2
  -- upper bound `≤ 3 * 2^(k-1)` for every positive slice size
  have hbound : ∀ a ∈ posSliceSizes S, a ≤ 3 * 2 ^ (k - 1) := by
    intro a ha
    obtain ⟨s, hs, -⟩ := exists_slice_of_mem_posSliceSizes ha
    have hdef_s : a * k - sum_unique_roots (sliceAt S s) = E_seq a := by
      have h := hslicezero s
      unfold Claims.PaperLevel.defect at h
      rw [hs] at h
      exact h.symm
    have hb := defect_eq_E_seq_le_three_two_pow (n := n) (k := k) (R := a)
      hk1 (sliceAt S s) hs hdef_s
    exact hb
  -- equality form needed by `two_slice_forced`
  have hsum : (posSliceSizes S).sum = 2 ^ (k - 1 + 2) - 1 := by
    rw [posSliceSizes_sum S, hS]
    have : k - 1 + 2 = k + 1 := by omega
    rw [this]
  have heq : E_seq (posSliceSizes S).sum +
      (posSliceSizes S).foldr max 0 =
      ((posSliceSizes S).map E_seq).sum + (posSliceSizes S).sum := by
    rw [posSliceSizes_sum S, posSliceSizes_max S, posSliceSizes_E S, hS]
    have hMcard : maxSliceSize S ≤ S.card := by
      have h1 : maxSliceSize S ≤ (projectionPool S).card := hdec.1 ▸ le_rfl
      exact h1.trans hPle
    omega
  have hperm := two_slice_forced (j := k - 1) (by omega) (posSliceSizes_pos S) hbound hsum heq
  have hpowk : 2 ^ (k - 1 + 1) = 2 ^ k := by
    congr 1; omega
  simpa [hpowk] using hperm

/-- **Step 1 (slice form).** A zero-deficit `(2^(k+1)-1)`-set has two
nonempty slices `s₁, s₂` with sizes `2^k` and `2^k - 1`; all other slices are
empty. -/
theorem punctured_two_slices {n k : ℕ} (hk : 2 ≤ k)
    (S : Finset (ArrVertex n (k + 1)))
    (hS : S.card = 2 ^ (k + 1) - 1)
    (hD : Claims.PaperLevel.defect S = E_seq (2 ^ (k + 1) - 1)) :
    ∃ s1 s2 : Fin n, s1 ≠ s2 ∧
      (sliceAt S s1).card = 2 ^ k ∧
      (sliceAt S s2).card = 2 ^ k - 1 ∧
      (∀ s : Fin n, s ≠ s1 → s ≠ s2 → sliceAt S s = ∅) := by
  classical
  have hperm := punctured_slice_sizes_perm hk S hS hD
  have hlen : (posSliceSizes S).length = 2 := by
    rw [hperm.length_eq]; rfl
  have hlenSS : (posSliceSizes S).length =
      (Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)).card :=
    length_posSliceSizes S
  have hcardSS : (Finset.univ.filter
      (fun s : Fin n => 0 < (sliceAt S s).card)).card = 2 := by
    omega
  obtain ⟨s1, s2, h12, hSS⟩ := Finset.card_eq_two.mp hcardSS
  have hposmem : ∀ s : Fin n, s ∈ (Finset.univ.filter
      (fun t : Fin n => 0 < (sliceAt S t).card)) ↔ 0 < (sliceAt S s).card := by
    intro s; simp
  have h1pos : 0 < (sliceAt S s1).card := (hposmem s1).mp (by rw [hSS]; simp)
  have h2pos : 0 < (sliceAt S s2).card := (hposmem s2).mp (by rw [hSS]; simp)
  have hzero_other : ∀ s : Fin n, s ≠ s1 → s ≠ s2 → sliceAt S s = ∅ := by
    intro s hs1 hs2
    have hnot : ¬ 0 < (sliceAt S s).card := by
      intro hpos
      have hmem : s ∈ Finset.univ.filter
          (fun t : Fin n => 0 < (sliceAt S t).card) := (hposmem s).mpr hpos
      rw [hSS] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact hs1 h
      · exact hs2 h
    have h0 : (sliceAt S s).card = 0 := by omega
    exact Finset.card_eq_zero.mp h0
  -- the multiset `{a,b}` equals `{2^k-1, 2^k}`
  have h1mem : (sliceAt S s1).card ∈ posSliceSizes S := by
    unfold posSliceSizes
    rw [List.mem_filter, List.mem_map]
    refine ⟨⟨s1, List.mem_finRange s1, rfl⟩, ?_⟩
    simpa using h1pos
  have h2mem : (sliceAt S s2).card ∈ posSliceSizes S := by
    unfold posSliceSizes
    rw [List.mem_filter, List.mem_map]
    refine ⟨⟨s2, List.mem_finRange s2, rfl⟩, ?_⟩
    simpa using h2pos
  have hvals : (sliceAt S s1).card = 2 ^ k - 1 ∨
      (sliceAt S s1).card = 2 ^ k := by
    have := hperm.subset h1mem
    simpa using this
  have hvals2 : (sliceAt S s2).card = 2 ^ k - 1 ∨
      (sliceAt S s2).card = 2 ^ k := by
    have := hperm.subset h2mem
    simpa using this
  have hneval : (2 ^ k - 1 : ℕ) ≠ 2 ^ k := by
    have hp : 0 < 2 ^ k := pow_pos (by norm_num) k
    omega
  have hsumcards : (sliceAt S s1).card + (sliceAt S s2).card =
      2 ^ (k + 1) - 1 := by
    have hsupp : ∀ s : Fin n, s ≠ s1 → s ≠ s2 → (sliceAt S s).card = 0 := by
      intro s hs1 hs2; rw [hzero_other s hs1 hs2]; rfl
    have hfilter : (∑ s ∈ ({s1, s2} : Finset (Fin n)), (sliceAt S s).card) =
        ∑ s : Fin n, (sliceAt S s).card := by
      refine Finset.sum_subset (fun x _ => Finset.mem_univ x) ?_
      intro x _ hx
      have hx' : x ≠ s1 ∧ x ≠ s2 := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hx
      exact hsupp x hx'.1 hx'.2
    have hpair_sum : (∑ s ∈ ({s1, s2} : Finset (Fin n)), (sliceAt S s).card) =
        (sliceAt S s1).card + (sliceAt S s2).card := by
      rw [Finset.sum_pair h12]
    have hsc := sum_card_sliceAt S
    rw [hS] at hsc
    rw [← hpair_sum, hfilter]
    exact hsc
  have hpows : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
    have hp : 0 < 2 ^ k := pow_pos (by norm_num) k
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    omega
  have hpair : ((sliceAt S s1).card = 2 ^ k ∧ (sliceAt S s2).card = 2 ^ k - 1) ∨
      ((sliceAt S s1).card = 2 ^ k - 1 ∧ (sliceAt S s2).card = 2 ^ k) := by
    rcases hvals with h | h <;> rcases hvals2 with h' | h'
    · omega
    · right; exact ⟨h, h'⟩
    · left; exact ⟨h, h'⟩
    · omega
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨s1, s2, h12, h1, h2, hzero_other⟩
  · exact ⟨s2, s1, h12.symm, h2, h1, fun s hs2 hs1 => hzero_other s hs1 hs2⟩

/-- **Step 3 — punctured-box collision bound.** Erasing one vertex from a
`d`-box in `A(n,K)` leaves at most `K - 1` cross-collisions. -/
theorem cross_collisions_erase_box_le {n K d : ℕ} {B : Finset (ArrVertex n K)}
    (hB : Claims.PaperLevel.IsBox d B) {v0 : ArrVertex n K} (_hv0 : v0 ∈ B) :
    cross_collisions (B.erase v0) ≤ K - 1 := by
  classical
  let C := B.erase v0
  have hX0 : cross_collisions B = 0 := Claims.Conditional.IsBox.cross_collisions_eq_zero hB
  have hsumB : (∑ w : ArrVertex n K, (mult B w - 1)) = 0 := by
    rw [← cross_collisions_eq_sum]; exact hX0
  have hmultB : ∀ w : ArrVertex n K, mult B w - 1 = 0 := by
    intro w
    have hle := Finset.single_le_sum
      (fun x _ => Nat.zero_le (mult B x - 1)) (Finset.mem_univ w)
    omega
  have hsumC : cross_collisions C = ∑ w : ArrVertex n K, (mult C w - 1) :=
    cross_collisions_eq_sum C
  have hterm : ∀ w : ArrVertex n K, w ≠ v0 → mult C w - 1 = 0 := by
    intro w hw
    by_cases hwC : w ∈ C
    · have hzero : mult C w = 0 := mult_eq_zero_of_mem C hwC
      omega
    · have hwB : w ∉ B := by
        intro hwB
        apply hwC
        exact Finset.mem_erase.mpr ⟨hw, hwB⟩
      have hmono : mult C w ≤ mult B w := by
        unfold mult
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hp' : w ∉ C ∧ ∃ v ∈ C, drop_pos w p = drop_pos v p := by
          simpa [coord_boundary] using hp
        obtain ⟨-, v, hvC, hdrop⟩ := hp'
        have hgoal : w ∈ coord_boundary B p := by
          simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hwB, v, (Finset.mem_erase.mp hvC).2, hdrop⟩
        exact hgoal
      have := hmultB w
      omega
  have hcollapse : (∑ w : ArrVertex n K, (mult C w - 1)) = mult C v0 - 1 := by
    rw [Finset.sum_eq_single v0]
    · intro w _ hw
      exact hterm w hw
    · intro hnot
      exact absurd (Finset.mem_univ v0) hnot
  have hXeq : cross_collisions C = mult C v0 - 1 := by
    rw [hsumC, hcollapse]
  rw [hXeq]
  have hle : mult C v0 ≤ K := by
    unfold mult
    calc (Finset.univ.filter (fun p : Fin K => v0 ∈ coord_boundary C p)).card
        ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_filter_le _ _
      _ = K := by simp
  omega

end

/-- **Step 1 (slice form, committed API).** Slice sizes of a maximum-defect
`(2^(j+2)−1)`-set are `2^(j+1)` and `2^(j+1)−1`. -/
lemma punctured_slices {n j : ℕ} (hj : 1 ≤ j)
    (S : Finset (ArrVertex n ((j + 1) + 1))) (hcard : S.card = 2 ^ (j + 2) - 1)
    (hD : Claims.PaperLevel.defect S = E_seq S.card) :
    ∃ s1 s2 : Fin n, s1 ≠ s2 ∧ (sliceAt S s1).card = 2 ^ (j + 1) ∧
      (sliceAt S s2).card = 2 ^ (j + 1) - 1 ∧
      ∀ s, s ≠ s1 → s ≠ s2 → (sliceAt S s).card = 0 := by
  have hD' : Claims.PaperLevel.defect S = E_seq (2 ^ ((j + 1) + 1) - 1) := by
    have hpow : 2 ^ ((j + 1) + 1) = 2 ^ (j + 2) := by congr 1
    rw [hpow]
    simpa [hcard] using hD
  obtain ⟨s1, s2, hne, h1, h2, h0⟩ :=
    punctured_two_slices (k := j + 1) (by omega) S (by simpa using hcard) hD'
  refine ⟨s1, s2, hne, h1, h2, fun s hs1 hs2 => ?_⟩
  rw [h0 s hs1 hs2]; rfl

/-- **Step 2.** A maximum-defect `(2^(j+2)−1)`-set is a `(j+2)`-box minus one vertex. -/
theorem punctured_is_box_erase {n j : ℕ} (hj : 1 ≤ j)
    (S : Finset (ArrVertex n ((j + 1) + 1))) (hcard : S.card = 2 ^ (j + 2) - 1)
    (hD : Claims.PaperLevel.defect S = E_seq S.card) :
    ∃ (B : Finset (ArrVertex n ((j + 1) + 1))) (v0 : ArrVertex n ((j + 1) + 1)),
      Claims.PaperLevel.IsBox (j + 2) B ∧ v0 ∈ B ∧ S = B.erase v0 := by
  obtain ⟨s1, s2, hne, h1, h2, h0⟩ := punctured_slices hj S hcard hD
  obtain ⟨-, -, hslice⟩ := zero_deficit_slice_decomposition S hD.symm
  have hpos : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  set Q1 := sliceAt S s1 with hQ1
  set Q2 := sliceAt S s2 with hQ2
  have hbox1 : Claims.PaperLevel.IsBox (j + 1) Q1 := by
    refine ((power_of_two_fracture_gap n (j + 1) (j + 1) Q1 h1).1).mp ?_
    have := hslice s1
    rw [h1] at this
    exact this.symm
  have hmax : maxSliceSize S = 2 ^ (j + 1) := by
    apply le_antisymm
    · unfold maxSliceSize
      apply foldr_max_le_of_forall
      intro x hx
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx
      by_cases a : s = s1
      · rw [a, h1]
      · by_cases b : s = s2
        · rw [b, h2]; omega
        · rw [h0 s a b]; omega
    · have := slice_card_le_max S s1
      rw [h1] at this
      omega
  have hQ1pool : Q1 = projectionPool S :=
    zero_deficit_largest_slice_eq_pool S hD.symm s1 (by rw [h1, hmax])
  have hsub : Q2 ⊆ Q1 := hQ1pool ▸ sliceAt_subset_pool S s2
  have hdiff : (Q1 \ Q2).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, h1, h2]; omega
  obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hdiff
  have hw0mem : w0 ∈ Q1 ∧ w0 ∉ Q2 := by
    have : w0 ∈ Q1 \ Q2 := by rw [hw0]; simp
    simpa using this
  have hQ2eq : ∀ x, x ∈ Q2 ↔ x ∈ Q1 ∧ x ≠ w0 := by
    intro x
    constructor
    · intro hx
      refine ⟨hsub hx, ?_⟩
      rintro rfl
      exact hw0mem.2 hx
    · rintro ⟨hx1, hx2⟩
      by_contra hx
      have : x ∈ Q1 \ Q2 := by simp [hx1, hx]
      rw [hw0] at this
      simp at this
      exact hx2 this
  obtain ⟨J, P, hJ, hP2, hP1, hmem⟩ := hbox1
  have hJu : J = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hJ]
  have hPq : ∀ p, (P p).card = 2 := fun p => hP2 p (by rw [hJu]; simp)
  have hinj := box_combos_injective hJ hP2 hP1 hmem h1
  have havoid : Avoids s2 w0 := by
    intro p hp
    haveI : Nontrivial (Fin (j + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨q, hq⟩ := exists_ne p
    obtain ⟨y, hy, hyne⟩ := Finset.exists_mem_ne (by rw [hPq q]; norm_num : 1 < (P q).card) (w0.1 q)
    have hw0P := (hmem w0).mp hw0mem.1
    have hf : ∀ r, Function.update w0.1 q y r ∈ P r := by
      intro r
      by_cases hr : r = q
      · subst hr; simpa using hy
      · simpa [Function.update_of_ne hr] using hw0P r
    let w1 : ArrVertex n (j + 1) := ⟨Function.update w0.1 q y, hinj _ hf⟩
    have hw1 : w1 ∈ Q1 := (hmem w1).mpr hf
    have hw1ne : w1 ≠ w0 := by
      intro h
      have := congrArg (fun v : ArrVertex n (j + 1) => v.1 q) h
      simp [w1] at this
      exact hyne this
    have hw1Q2 : w1 ∈ Q2 := (hQ2eq w1).mpr ⟨hw1, hw1ne⟩
    have := sliceAt_avoids S s2 hw1Q2 p
    apply this
    simp [w1, Function.update_of_ne (Ne.symm hq), hp]
  set v0 := appendLast w0 s2 havoid with hv0
  have hv0S : v0 ∉ S := by
    intro hv
    have := (mem_iff_slice S v0).mp hv
    simp [hv0] at this
    exact hw0mem.2 this
  have hBS : ∀ v, v ∈ insert v0 S ↔ (lastSym v = s1 ∨ lastSym v = s2) ∧ projLast v ∈ Q1 := by
    intro v
    rw [Finset.mem_insert]
    constructor
    · rintro (rfl | hv)
      · exact ⟨Or.inr (by simp [hv0]), by simpa [hv0] using hw0mem.1⟩
      · have hm := (mem_iff_slice S v).mp hv
        by_cases a : lastSym v = s1
        · exact ⟨Or.inl a, by rw [a] at hm; exact hm⟩
        · by_cases b : lastSym v = s2
          · exact ⟨Or.inr b, hsub (by rw [b] at hm; exact hm)⟩
          · exfalso
            have := h0 _ a b
            rw [Finset.card_eq_zero] at this
            rw [this] at hm
            simp at hm
    · rintro ⟨hs, hq⟩
      rcases hs with a | b
      · right
        rw [mem_iff_slice, a]; exact hq
      · by_cases hw : projLast v = w0
        · left
          have : v = v0 := eq_of_projLast_eq_of_lastSym_eq (by simp [hv0, hw]) (by simp [hv0, b])
          exact this
        · right
          rw [mem_iff_slice, b]
          exact (hQ2eq _).mpr ⟨hq, hw⟩
  have hbox : Claims.PaperLevel.IsBox ((j + 1) + 1) (insert v0 S) :=
    isBox_lift_double s1 s2 hne hBS ⟨J, P, hJ, hP2, hP1, hmem⟩
  exact ⟨insert v0 S, v0, hbox, Finset.mem_insert_self _ _, (Finset.erase_insert hv0S).symm⟩

/-- **Punctured-box collision bound at volume `2^(j+2)-1`.** Every
maximum-defect `(2^(j+2)-1)`-set in `A(n,j+2)` has at most `j+1`
cross-collisions. -/
theorem punctured_box_cross_collisions_le_succ {n j : ℕ} (hj : 1 ≤ j)
    (S : Finset (ArrVertex n ((j + 1) + 1))) (hcard : S.card = 2 ^ (j + 2) - 1)
    (hD : DefectVal (2 ^ (j + 2) - 1) S = E_seq (2 ^ (j + 2) - 1)) :
    cross_collisions S ≤ j + 1 := by
  have hD' : Claims.PaperLevel.defect S = E_seq S.card := by
    unfold DefectVal at hD
    unfold Claims.PaperLevel.defect
    rw [hcard]
    exact hD
  obtain ⟨B, v0, hbox, hv0, hSeq⟩ := punctured_is_box_erase hj S hcard hD'
  have h := cross_collisions_erase_box_le hbox hv0
  rw [hSeq]
  omega

/-- **Punctured-box collision bound** in the dimension-indexed form used by
`kappa_plateau`: maximum-defect `(2^(k+1)-1)`-sets in `A(n,k+1)` have at most
`k` cross-collisions. -/
theorem punctured_box_cross_collisions_le {n k : ℕ} (hk : 2 ≤ k)
    (S : Finset (ArrVertex n (k + 1))) (hcard : S.card = 2 ^ (k + 1) - 1)
    (hD : DefectVal (2 ^ (k + 1) - 1) S = E_seq (2 ^ (k + 1) - 1)) :
    cross_collisions S ≤ k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have h := punctured_box_cross_collisions_le_succ (n := n) (j := k' + 1)
    (by omega) S hcard hD
  simpa using h

end Arrangement
