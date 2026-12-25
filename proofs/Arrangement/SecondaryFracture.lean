import Arrangement.SecondaryFractureArith
import Arrangement.FractureGap

/-!
# Secondary fracture gap

This file develops the slicing proof of Conjecture `secondary-gap`:
a `(2^d - 1)`-set of defect at least `E(2^d - 2) + 2` is a `d`-box with one
vertex removed.
-/

namespace Arrangement

open Finset

noncomputable section
open Classical

/-- Standard two-slice identity for `E_seq` at `2^d - 1`:
`E(2^d - 1) = (2^(d-1) - 1) + E(2^(d-1)) + E(2^(d-1) - 1)`. -/
lemma E_seq_secondary_standard (d : ℕ) (hd : 3 ≤ d) :
    E_seq (2 ^ d - 1) =
      (2 ^ d - 1 - 2 ^ (d - 1)) + E_seq (2 ^ (d - 1)) + E_seq (2 ^ (d - 1) - 1) := by
  have hp : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_succ]
    ring
  have h1 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
  have harg : 2 ^ d - 1 = 2 * (2 ^ (d - 1) - 1) + 1 := by
    rw [hp]; omega
  have hsub : 2 ^ d - 1 - 2 ^ (d - 1) = 2 ^ (d - 1) - 1 := by
    rw [hp]; omega
  have hm : 2 ^ (d - 1) - 1 + 1 = 2 ^ (d - 1) := by omega
  conv_lhs => rw [harg]
  rw [E_seq_odd, hm, hsub]
  omega

/-- The middle term of the slice decomposition is at least `d - 2` for any
nonstandard partition of `2^d - 1` into at least two positive parts. -/
lemma secondary_mid_term_ge (d : ℕ) (hd : 3 ≤ d) (l : List ℕ)
    (hpos : ∀ a ∈ l, 0 < a) (hlen : 2 ≤ l.length) (hsum : l.sum = 2 ^ d - 1)
    (hne : ¬ l.Perm [2 ^ (d - 1) - 1, 2 ^ (d - 1)]) :
    d - 2 ≤ E_seq (2 ^ d - 1) -
      (l.sum - l.foldr max 0 + (l.map E_seq).sum) := by
  have hgap := secondary_partition_gap d hd l hpos hlen hsum hne
  have hmax := fz_foldr_max_lt_sum l hpos hlen
  omega

/-- `2^d - 1` is larger than the linear budget `2d - 4` for `d ≥ 4`. -/
lemma two_pow_pred_gt_linear (d : ℕ) (hd : 4 ≤ d) :
    2 * d - 4 < 2 ^ (d - 1) := by
  have hle : ∀ t : ℕ, 2 * (t + 4) ≤ 2 ^ (t + 3) := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
        have hp : 2 ^ (t + 1 + 3) = 2 * 2 ^ (t + 3) := by
          rw [show t + 1 + 3 = (t + 3) + 1 by omega, pow_succ]
          ring
        rw [hp]
        have h2 : 2 ≤ 2 ^ (t + 3) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (t + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 4 := ⟨d - 4, by omega⟩
  have h := hle t
  have hpos : 0 < 2 ^ (t + 3) := Nat.two_pow_pos _
  have hexp : t + 4 - 1 = t + 3 := by omega
  rw [hexp]
  omega

/-- If the positive slice sizes of `S` are a permutation of `[2^k - 1, 2^k]`,
then `S` has exactly two nonempty slices with those cardinalities. -/
lemma two_slices_of_perm {n k : ℕ} {S : Finset (ArrVertex n (k + 1))} {h : ℕ}
    (hperm : (posSliceSizes S).Perm [h - 1, h]) :
    ∃ s1 s2 : Fin n, s1 ≠ s2 ∧
      ((sliceAt S s1).card = h ∧ (sliceAt S s2).card = h - 1 ∨
       (sliceAt S s1).card = h - 1 ∧ (sliceAt S s2).card = h) ∧
      (∀ s : Fin n, s ≠ s1 → s ≠ s2 → sliceAt S s = ∅) := by
  classical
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
  have hvals1 : (sliceAt S s1).card = h - 1 ∨ (sliceAt S s1).card = h := by
    have := hperm.subset h1mem
    simpa using this
  have hvals2 : (sliceAt S s2).card = h - 1 ∨ (sliceAt S s2).card = h := by
    have := hperm.subset h2mem
    simpa using this
  have hsumcards : (sliceAt S s1).card + (sliceAt S s2).card = (h - 1) + h := by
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
    rw [← hfilter, hpair_sum] at hsc
    have hsumpos : (posSliceSizes S).sum = S.card := posSliceSizes_sum S
    have hsumperm : (posSliceSizes S).sum = (h - 1) + h := by
      have := hperm.sum_eq
      simpa using this
    omega
  have hpair : ((sliceAt S s1).card = h ∧ (sliceAt S s2).card = h - 1) ∨
      ((sliceAt S s1).card = h - 1 ∧ (sliceAt S s2).card = h) := by
    rcases hvals1 with h1 | h1 <;> rcases hvals2 with h2 | h2
    · omega
    · right; exact ⟨h1, h2⟩
    · left; exact ⟨h1, h2⟩
    · omega
  exact ⟨s1, s2, h12, hpair, hzero_other⟩

/-- If only one slice is nonempty, the projection pool equals that slice. -/
lemma projectionPool_eq_slice_of_single {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1))) (s0 : Fin n)
    (hz : ∀ s, s ≠ s0 → sliceAt S s = ∅) :
    projectionPool S = sliceAt S s0 := by
  apply Finset.Subset.antisymm
  · intro q hq
    obtain ⟨v, hv, rfl⟩ := mem_projectionPool.mp hq
    by_cases h : lastSym v = s0
    · rw [← h]; exact mem_sliceAt.mpr ⟨v, hv, rfl, rfl⟩
    · have hmem : projLast v ∈ sliceAt S (lastSym v) :=
        mem_sliceAt.mpr ⟨v, hv, rfl, rfl⟩
      rw [hz _ h] at hmem
      simp at hmem
  · exact sliceAt_subset_pool S s0

/-- A single-slice decomposition preserves the defect. -/
lemma defect_eq_slice_of_single {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1))) (s0 : Fin n)
    (hz : ∀ s, s ≠ s0 → sliceAt S s = ∅) :
    Claims.PaperLevel.defect (sliceAt S s0) = Claims.PaperLevel.defect S := by
  have hpool := projectionPool_eq_slice_of_single S s0 hz
  have hcardQ : (sliceAt S s0).card = S.card := slice_card_sum_single S s0 hz
  have hrec := defect_slice_recurrence S
  have hsumD : (∑ s : Fin n,
      ((sliceAt S s).card * k - sum_unique_roots (sliceAt S s))) =
      (sliceAt S s0).card * k - sum_unique_roots (sliceAt S s0) := by
    rw [Finset.sum_eq_single s0]
    · intro s _ hs; rw [hz s hs]; simp
    · intro h; exact absurd (Finset.mem_univ s0) h
  rw [hpool, hsumD, hcardQ] at hrec
  rw [Nat.sub_self, zero_add] at hrec
  unfold Claims.PaperLevel.defect
  rw [hcardQ]
  exact hrec.symm

/-- If every vertex in `B.erase v0` avoids a symbol `s`, then `v0` avoids `s`
as well (for a `d`-box `B`, `d ≥ 2`). -/
lemma erase_box_mem_avoids_of_erased_avoids {n k d : ℕ}
    {B : Finset (ArrVertex n k)} {v0 : ArrVertex n k}
    (hB : Claims.PaperLevel.IsBox d B) (hcard : B.card = 2 ^ d) (hv0 : v0 ∈ B)
    (hd : 2 ≤ d) (s : Fin n)
    (hQ : ∀ q ∈ B.erase v0, Avoids s q) :
    Avoids s v0 := by
  classical
  obtain ⟨J, P, hJ, h2, h1, hmem⟩ := hB
  have hinj := box_combos_injective hJ h2 h1 hmem hcard
  have hcardE : (B.erase v0).card = 2 ^ d - 1 := by
    rw [Finset.card_erase_of_mem hv0, hcard]
  have hposE : 0 < (B.erase v0).card := by
    rw [hcardE]
    have hge : 4 ≤ 2 ^ d := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  intro p hp
  -- `p` is a coordinate where `v0` carries `s`, impossible
  by_cases hpJ : p ∈ J
  · obtain ⟨q, hqJ, hqp⟩ := Finset.exists_mem_ne (show 1 < J.card by omega) p
    have hqcard : (P q).card = 2 := h2 q hqJ
    obtain ⟨y, hyP, hyv⟩ := Finset.exists_mem_ne (by omega : 1 < (P q).card) (v0.1 q)
    have hwP : ∀ r, Function.update v0.1 q y r ∈ P r := by
      intro r
      by_cases hrq : r = q
      · subst hrq; simpa using hyP
      · simpa [Function.update_of_ne hrq] using (hmem v0).mp hv0 r
    let w : ArrVertex n k := ⟨Function.update v0.1 q y, hinj _ hwP⟩
    have hwB : w ∈ B := (hmem w).mpr hwP
    have hwne : w ≠ v0 := by
      intro h
      have := congrArg (fun u : ArrVertex n k => u.1 q) h
      simp [w] at this
      exact hyv this
    have hwE : w ∈ B.erase v0 := Finset.mem_erase.mpr ⟨hwne, hwB⟩
    have hwp : w.1 p = v0.1 p := by
      have hpq : p ≠ q := Ne.symm hqp
      simp [w, Function.update_of_ne hpq]
    have := hQ w hwE p
    apply this
    rw [hwp, hp]
  · -- `p` is fixed by the box, so every member (including an erased survivor) carries `s`
    obtain ⟨w, hwE⟩ := Finset.card_pos.mp hposE
    have hwB : w ∈ B := (Finset.mem_erase.mp hwE).2
    have hPp : (P p).card = 1 := h1 p hpJ
    have hwpP : w.1 p ∈ P p := (hmem w).mp hwB p
    have hv0pP : v0.1 p ∈ P p := (hmem v0).mp hv0 p
    have hwveq : w.1 p = v0.1 p := by
      by_contra hne
      have hpair_sub : ({w.1 p, v0.1 p} : Finset (Fin n)) ⊆ P p := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hwpP
        · rw [Finset.mem_singleton.mp hx]
          exact hv0pP
      have hcard_pair : ({w.1 p, v0.1 p} : Finset (Fin n)).card = 2 :=
        Finset.card_pair hne
      have := Finset.card_le_card hpair_sub
      rw [hcard_pair, hPp] at this
      omega
    apply hQ w hwE p
    rw [hwveq, hp]

/-- Lifting a single-slice punctured box: if the only nonempty slice of `S`
projects to `B.erase v0`, then `S` is a `d`-box with one vertex erased. -/
lemma lift_single_slice_erase {n k d : ℕ}
    {S : Finset (ArrVertex n (k + 1))} {s0 : Fin n}
    (hz : ∀ s, s ≠ s0 → sliceAt S s = ∅)
    {B : Finset (ArrVertex n k)} {v0 : ArrVertex n k}
    (hB : Claims.PaperLevel.IsBox d B) (hcardB : B.card = 2 ^ d)
    (hv0 : v0 ∈ B) (hQ : sliceAt S s0 = B.erase v0) (hd : 2 ≤ d) :
    ∃ B' : Finset (ArrVertex n (k + 1)),
      Claims.PaperLevel.IsBox d B' ∧ ∃ v ∈ B', S = B'.erase v := by
  classical
  have hQavoid : ∀ q ∈ B.erase v0, Avoids s0 q := by
    intro q hq
    have hq' : q ∈ sliceAt S s0 := hQ ▸ hq
    exact sliceAt_avoids S s0 hq'
  have hv0avoid : Avoids s0 v0 :=
    erase_box_mem_avoids_of_erased_avoids hB hcardB hv0 hd s0 hQavoid
  let va := appendLast v0 s0 hv0avoid
  have hva_proj : projLast va = v0 := by simp [va]
  have hva_last : lastSym va = s0 := by simp [va]
  have hva_notS : va ∉ S := by
    intro hmem
    have hmemSlice : projLast va ∈ sliceAt S (lastSym va) :=
      mem_sliceAt.mpr ⟨va, hmem, rfl, rfl⟩
    rw [hva_last, hQ, Finset.mem_erase, hva_proj] at hmemSlice
    exact hmemSlice.1 rfl
  refine ⟨insert va S, ?_, va, Finset.mem_insert_self _ _, ?_⟩
  · refine isBox_lift_single s0 ?_ hB
    intro v
    constructor
    · intro hv
      rw [Finset.mem_insert] at hv
      rcases hv with rfl | hvS
      · exact ⟨hva_last, by rw [hva_proj]; exact hv0⟩
      · have hlast : lastSym v = s0 := by
          by_contra hne
          have hmem : projLast v ∈ sliceAt S (lastSym v) :=
            mem_sliceAt.mpr ⟨v, hvS, rfl, rfl⟩
          rw [hz _ hne] at hmem
          simp at hmem
        refine ⟨hlast, ?_⟩
        have hmem : projLast v ∈ sliceAt S s0 := by
          rw [← hlast]
          exact mem_sliceAt.mpr ⟨v, hvS, rfl, rfl⟩
        rw [hQ] at hmem
        exact (Finset.mem_erase.mp hmem).2
    · rintro ⟨hlast, hproj⟩
      by_cases hpeq : projLast v = v0
      · have : v = va := eq_of_projLast_eq_of_lastSym_eq
          (by rw [hpeq, hva_proj]) (by rw [hlast, hva_last])
        rw [this]
        exact Finset.mem_insert_self _ _
      · have hmemQ : projLast v ∈ sliceAt S s0 := by
          rw [hQ]
          exact Finset.mem_erase.mpr ⟨hpeq, hproj⟩
        obtain ⟨u, huS, huLast, huProj⟩ := mem_sliceAt.mp hmemQ
        have : v = u := eq_of_projLast_eq_of_lastSym_eq huProj.symm (by rw [hlast, huLast])
        rw [this]
        exact Finset.mem_insert_of_mem huS
  · exact (Finset.erase_insert hva_notS).symm

/-- Two slices with projection sets `A` and `B = A.erase v0` lift to a
`(q+1)`-box with one vertex erased. -/
lemma box_erase_lift_two_slices {n k q : ℕ}
    {S : Finset (ArrVertex n (k + 1))} {A B : Finset (ArrVertex n k)}
    (s1 s2 : Fin n) (h12 : s1 ≠ s2)
    (hAeq : sliceAt S s1 = A) (hBeq : sliceAt S s2 = B)
    (hz : ∀ s, s ≠ s1 → s ≠ s2 → sliceAt S s = ∅)
    (hA : Claims.PaperLevel.IsBox q A) (hAcard : A.card = 2 ^ q)
    (v0 : ArrVertex n k) (hv0 : v0 ∈ A) (hB : B = A.erase v0)
    (hq : 2 ≤ q) :
    ∃ B', Claims.PaperLevel.IsBox (q + 1) B' ∧ ∃ v ∈ B', S = B'.erase v := by
  classical
  have hBsub : B ⊆ A := by rw [hB]; exact Finset.erase_subset _ _
  have hQavoid : ∀ x ∈ A.erase v0, Avoids s2 x := by
    intro x hx
    have hxB : x ∈ B := by rw [hB]; exact hx
    have hxS : x ∈ sliceAt S s2 := by rw [hBeq]; exact hxB
    exact sliceAt_avoids S s2 hxS
  have hv0avoid : Avoids s2 v0 :=
    erase_box_mem_avoids_of_erased_avoids hA hAcard hv0 hq s2 hQavoid
  let v := appendLast v0 s2 hv0avoid
  have hv_proj : projLast v = v0 := by simp [v]
  have hv_last : lastSym v = s2 := by simp [v]
  have hv_notS : v ∉ S := by
    intro hmem
    have hmemSlice : projLast v ∈ sliceAt S (lastSym v) :=
      mem_sliceAt.mpr ⟨v, hmem, rfl, rfl⟩
    rw [hv_last, hBeq, hB, hv_proj, Finset.mem_erase] at hmemSlice
    exact hmemSlice.1 rfl
  have hBS : ∀ w : ArrVertex n (k + 1),
      w ∈ insert v S ↔ (lastSym w = s1 ∨ lastSym w = s2) ∧ projLast w ∈ A := by
    intro w
    constructor
    · intro hw
      rw [Finset.mem_insert] at hw
      rcases hw with rfl | hwS
      · exact ⟨Or.inr hv_last, by rw [hv_proj]; exact hv0⟩
      · have hslice : projLast w ∈ sliceAt S (lastSym w) :=
          mem_sliceAt.mpr ⟨w, hwS, rfl, rfl⟩
        have hlastOr : lastSym w = s1 ∨ lastSym w = s2 := by
          by_contra hnot
          have hnot1 : lastSym w ≠ s1 := fun h => hnot (Or.inl h)
          have hnot2 : lastSym w ≠ s2 := fun h => hnot (Or.inr h)
          rw [hz _ hnot1 hnot2] at hslice
          simp at hslice
        refine ⟨hlastOr, ?_⟩
        rcases hlastOr with h | h
        · rw [h, hAeq] at hslice; exact hslice
        · rw [h, hBeq] at hslice; exact hBsub hslice
    · rintro ⟨hlastOr, hproj⟩
      rcases hlastOr with hlast | hlast
      · have hmemA : projLast w ∈ sliceAt S s1 := by rw [hAeq]; exact hproj
        obtain ⟨u, huS, huLast, huProj⟩ := mem_sliceAt.mp hmemA
        have : w = u := eq_of_projLast_eq_of_lastSym_eq huProj.symm (by rw [hlast, huLast])
        rw [this]
        exact Finset.mem_insert_of_mem huS
      · by_cases hpeq : projLast w = v0
        · have : w = v := eq_of_projLast_eq_of_lastSym_eq
            (by rw [hpeq, hv_proj]) (by rw [hlast, hv_last])
          rw [this]
          exact Finset.mem_insert_self _ _
        · have hmemB : projLast w ∈ sliceAt S s2 := by
            rw [hBeq, hB]
            exact Finset.mem_erase.mpr ⟨hpeq, hproj⟩
          obtain ⟨u, huS, huLast, huProj⟩ := mem_sliceAt.mp hmemB
          have : w = u := eq_of_projLast_eq_of_lastSym_eq huProj.symm (by rw [hlast, huLast])
          rw [this]
          exact Finset.mem_insert_of_mem huS
  refine ⟨insert v S, isBox_lift_double s1 s2 h12 hBS hA, v,
    Finset.mem_insert_self _ _, ?_⟩
  exact (Finset.erase_insert hv_notS).symm

set_option maxHeartbeats 1000000 in
/-- **Secondary fracture gap, induction form.** A `(2^d - 1)`-set in
`A(n,k)` with defect at least `E(2^d - 2) + 2` is a `d`-box minus one vertex. -/
theorem secondary_fracture_gap_aux (d : ℕ) :
    3 ≤ d → ∀ (n k : ℕ) (S : Finset (ArrVertex n k)),
      S.card = 2 ^ d - 1 →
      E_seq (2 ^ d - 2) + 2 ≤ Claims.PaperLevel.defect S →
      ∃ B : Finset (ArrVertex n k),
        Claims.PaperLevel.IsBox d B ∧ ∃ v ∈ B, S = B.erase v := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd n k
    induction k with
    | zero =>
        intro S hcard hdef
        exfalso
        have hle := card_le_one_arr_zero S
        have hge : 8 ≤ 2 ^ d := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
        omega
    | succ k ik =>
        intro S hcard hdef
        classical
        let l := posSliceSizes S
        have hpos : ∀ a ∈ l, 0 < a := by
          intro a ha
          exact posSliceSizes_pos S a ha
        have hsum : l.sum = 2 ^ d - 1 := by
          dsimp [l]
          rw [posSliceSizes_sum, hcard]
        have hge8 : 8 ≤ 2 ^ d := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
        have hlenpos : 0 < l.length := by
          by_contra h
          have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hl0] at hsum
          simp at hsum
          omega
        by_cases hlen2 : 2 ≤ l.length
        · -- at least two nonempty slices
          have hEgap : E_seq (2 ^ d - 1) - Claims.PaperLevel.defect S ≤ d - 3 := by
            have hEt := E_seq_two_pow_sub_two d (by omega)
            have hDle := defect_le_E S
            rw [hcard] at hDle
            omega
          have hperm : l.Perm [2 ^ (d - 1) - 1, 2 ^ (d - 1)] := by
            by_contra hnePerm
            have hmid := secondary_mid_term_ge d hd l hpos hlen2 hsum hnePerm
            have hmaxl : maxSliceSize S = l.foldr max 0 := by
              dsimp [l]
              rw [posSliceSizes_max]
            have hEl : (∑ s : Fin n, E_seq (sliceAt S s).card) =
                (l.map E_seq).sum := by
              dsimp [l]
              rw [posSliceSizes_E]
            have hSC : S.card = l.sum := by rw [hcard, hsum]
            have hmidEq : E_seq (2 ^ d - 1) -
                  (l.sum - l.foldr max 0 + (l.map E_seq).sum) =
                E_seq S.card - ((S.card - maxSliceSize S) +
                  ∑ s : Fin n, E_seq (sliceAt S s).card) := by
              rw [← hsum, hSC, hmaxl, hEl]
            obtain ⟨-, -, hdelta⟩ := deficit_slice_decomposition S
            have hdeltaS : E_seq S.card - Claims.PaperLevel.defect S =
                ((projectionPool S).card - maxSliceSize S) +
                  (E_seq S.card - ((S.card - maxSliceSize S) +
                    ∑ s : Fin n, E_seq (sliceAt S s).card)) +
                  ∑ s : Fin n, (E_seq (sliceAt S s).card -
                    Claims.PaperLevel.defect (sliceAt S s)) := by
              simpa [Claims.PaperLevel.defect] using hdelta
            rw [hmidEq.symm, hcard] at hdeltaS
            omega
          obtain ⟨s1, s2, h12, hpair, hz⟩ :=
            two_slices_of_perm (S := S) hperm
          obtain ⟨sb, ss, hne, hBigCard, hSmallCard, hz0⟩ :
              ∃ sb ss : Fin n, sb ≠ ss ∧
                (sliceAt S sb).card = 2 ^ (d - 1) ∧
                (sliceAt S ss).card = 2 ^ (d - 1) - 1 ∧
                (∀ s, s ≠ sb → s ≠ ss → sliceAt S s = ∅) := by
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨s1, s2, h12, h1, h2, hz⟩
            · exact ⟨s2, s1, h12.symm, h2, h1,
                fun s hs2 hs1 => hz s hs1 hs2⟩
          let A := sliceAt S sb
          let B := sliceAt S ss
          have hAcard : A.card = 2 ^ (d - 1) := hBigCard
          have hBcard : B.card = 2 ^ (d - 1) - 1 := hSmallCard
          have hM : maxSliceSize S = 2 ^ (d - 1) := by
            rw [← posSliceSizes_max]
            have hfold := hperm.foldr_eq (f := max) (b := 0)
            rw [hfold]
            have hpowpos : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
            simp [List.foldr]
          have hsumE : (∑ s : Fin n, E_seq (sliceAt S s).card) =
              E_seq (2 ^ (d - 1)) + E_seq (2 ^ (d - 1) - 1) := by
            rw [sum_two_support sb ss hne]
            · rw [hBigCard, hSmallCard]
            · intro s hs1 hs2
              rw [hz0 s hs1 hs2]
              rfl
          have hsumδ : (∑ s : Fin n, (E_seq (sliceAt S s).card -
                Claims.PaperLevel.defect (sliceAt S s))) =
              (E_seq (2 ^ (d - 1)) - Claims.PaperLevel.defect A) +
              (E_seq (2 ^ (d - 1) - 1) - Claims.PaperLevel.defect B) := by
            rw [sum_two_support (f := fun s : Fin n =>
              E_seq (sliceAt S s).card - Claims.PaperLevel.defect (sliceAt S s))
              sb ss hne]
            · dsimp [A, B]
              rw [hBigCard, hSmallCard]
            · intro s hs1 hs2
              rw [hz0 s hs1 hs2]
              simp [E_seq, defect_empty]
          have hmid0 : E_seq S.card -
                ((S.card - maxSliceSize S) +
                  ∑ s : Fin n, E_seq (sliceAt S s).card) = 0 := by
            have hpowd : 2 ^ d = 2 * 2 ^ (d - 1) := by
              conv_lhs => rw [show d = (d - 1) + 1 by omega]
              rw [pow_succ]
              ring
            have hsub : S.card - maxSliceSize S = 2 ^ (d - 1) - 1 := by
              rw [hcard, hM]
              omega
            have hsub2 : 2 ^ d - 1 - 2 ^ (d - 1) = 2 ^ (d - 1) - 1 := by
              omega
            rw [hsub, hsumE, hcard, E_seq_secondary_standard d hd, hsub2]
            omega
          have hdeltaStd : E_seq (2 ^ d - 1) - Claims.PaperLevel.defect S =
              ((projectionPool S).card - 2 ^ (d - 1)) +
                ((E_seq (2 ^ (d - 1)) - Claims.PaperLevel.defect A) +
                 (E_seq (2 ^ (d - 1) - 1) - Claims.PaperLevel.defect B)) := by
            obtain ⟨-, -, hdelta⟩ := deficit_slice_decomposition S
            have hd0 : E_seq S.card - Claims.PaperLevel.defect S =
                ((projectionPool S).card - maxSliceSize S) +
                  (E_seq S.card - ((S.card - maxSliceSize S) +
                    ∑ s : Fin n, E_seq (sliceAt S s).card)) +
                  ∑ s : Fin n, (E_seq (sliceAt S s).card -
                    Claims.PaperLevel.defect (sliceAt S s)) := by
              simpa [Claims.PaperLevel.defect] using hdelta
            rw [hmid0, hsumδ, hM, hcard] at hd0
            simpa [Nat.add_assoc] using hd0
          have hbudget : ((projectionPool S).card - 2 ^ (d - 1)) +
                ((E_seq (2 ^ (d - 1)) - Claims.PaperLevel.defect A) +
                 (E_seq (2 ^ (d - 1) - 1) - Claims.PaperLevel.defect B)) ≤
              d - 3 := by
            rw [← hdeltaStd]
            exact hEgap
          have hpg := power_of_two_fracture_gap n k (d - 1) A (by simpa using hBigCard)
          have hδAle : E_seq (2 ^ (d - 1)) - Claims.PaperLevel.defect A ≤ d - 3 := by
            omega
          have hAdef_le : Claims.PaperLevel.defect A ≤ E_seq (2 ^ (d - 1)) := by
            have := defect_le_E A
            rwa [hBigCard] at this
          have hAis : Claims.PaperLevel.IsBox (d - 1) A := by
            by_contra hnb
            have hle := hpg.2 hnb
            omega
          have hAdEq : Claims.PaperLevel.defect A = E_seq (2 ^ (d - 1)) :=
            hpg.1.mpr hAis
          have hδA0 : E_seq (2 ^ (d - 1)) - Claims.PaperLevel.defect A = 0 := by
            rw [hAdEq, Nat.sub_self]
          have hbudget' : ((projectionPool S).card - 2 ^ (d - 1)) +
                (E_seq (2 ^ (d - 1) - 1) - Claims.PaperLevel.defect B) ≤
              d - 3 := by
            have hb := hbudget
            rw [hδA0, Nat.zero_add] at hb
            exact hb
          have hpool : projectionPool S = A ∪ B := by
            dsimp [A, B]
            exact slice_support_eq S sb ss hz0
          have he_eq : (projectionPool S).card - 2 ^ (d - 1) = (B \ A).card := by
            have hunion := Finset.card_union_add_card_inter A B
            rw [Finset.inter_comm A B] at hunion
            have hsd : (B \ A).card = B.card - (B ∩ A).card := by
              rw [Finset.card_sdiff, Finset.inter_comm]
            have hinter_le : (B ∩ A).card ≤ B.card :=
              Finset.card_le_card Finset.inter_subset_left
            rw [← hpool, hAcard, hBcard] at hunion
            omega
          by_cases he0 : (projectionPool S).card - 2 ^ (d - 1) = 0
          · -- no extra projection vertex: the small slice is the big slice minus one
            have hPge : 2 ^ (d - 1) ≤ (projectionPool S).card := by
              have hMP := (deficit_slice_decomposition S).1
              rw [hM] at hMP
              exact hMP
            have hPcard : (projectionPool S).card = 2 ^ (d - 1) := by omega
            have hAeqP : A = projectionPool S := by
              apply Finset.eq_of_subset_of_card_le
              · dsimp [A]
                exact sliceAt_subset_pool S sb
              · rw [hPcard, hAcard]
            have hBsubA : B ⊆ A := by
              rw [hAeqP]
              dsimp [B]
              exact sliceAt_subset_pool S ss
            have hdiffcard : (A \ B).card = 1 := by
              rw [Finset.card_sdiff_of_subset hBsubA, hAcard, hBcard]
              have hpowpos : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
              omega
            obtain ⟨v0, hv0eq⟩ := Finset.card_eq_one.mp hdiffcard
            have hv0mem : v0 ∈ A \ B := by rw [hv0eq]; simp
            have hv0A : v0 ∈ A := (Finset.mem_sdiff.mp hv0mem).1
            have hv0notB : v0 ∉ B := (Finset.mem_sdiff.mp hv0mem).2
            have hBeq : B = A.erase v0 := by
              ext x
              constructor
              · intro hxB
                exact Finset.mem_erase.mpr ⟨fun h => hv0notB (h ▸ hxB), hBsubA hxB⟩
              · intro hx
                have hxA := (Finset.mem_erase.mp hx).2
                have hxne := (Finset.mem_erase.mp hx).1
                by_contra hxnotB
                have hxdiff : x ∈ A \ B := Finset.mem_sdiff.mpr ⟨hxA, hxnotB⟩
                rw [hv0eq] at hxdiff
                simp at hxdiff
                exact hxne hxdiff
            have hres := box_erase_lift_two_slices sb ss hne rfl rfl hz0 hAis hAcard
              v0 hv0A hBeq (by omega)
            have hd1 : d - 1 + 1 = d := by omega
            simpa [hd1] using hres
          · -- extra projection vertex: induction kills the smaller slice
            have hepos : 1 ≤ (projectionPool S).card - 2 ^ (d - 1) := by omega
            have hd4 : 4 ≤ d := by omega
            have hδBle : E_seq (2 ^ (d - 1) - 1) - Claims.PaperLevel.defect B ≤
                d - 4 := by omega
            have hEs := E_seq_two_pow_sub_two (d - 1) (by omega)
            have hBdef_le : Claims.PaperLevel.defect B ≤
                E_seq (2 ^ (d - 1) - 1) := by
              have := defect_le_E B
              rwa [hBcard] at this
            have hBhyp : E_seq (2 ^ (d - 1) - 2) + 2 ≤
                Claims.PaperLevel.defect B := by
              omega
            obtain ⟨C, hCbox, u, huC, hBeq⟩ :=
              ih (d - 1) (by omega) (by omega) n k B hBcard hBhyp
            have hCcard : C.card = 2 ^ (d - 1) := by
              have hce := Finset.card_erase_of_mem huC
              rw [← hBeq, hBcard] at hce
              have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨u, huC⟩
              have hpowpos : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
              omega
            have hACne : A ≠ C := by
              intro hAC
              have hBsubA : B ⊆ A := by
                rw [hBeq, hAC]
                exact Finset.erase_subset _ _
              have hdiff0 : (B \ A).card = 0 := by
                have hempty : B \ A = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hBsubA
                rw [hempty, Finset.card_empty]
              have hzero : (projectionPool S).card - 2 ^ (d - 1) = 0 := by
                rw [he_eq, hdiff0]
              exact he0 hzero
            have hhalf := box_inter_le_half hAis hCbox hAcard hCcard hACne
            have hBsubC : B ⊆ C := by
              rw [hBeq]
              exact Finset.erase_subset _ _
            have hInterSub : A ∩ B ⊆ A ∩ C := by
              intro x hx
              exact Finset.mem_inter.mpr
                ⟨(Finset.mem_inter.mp hx).1, hBsubC (Finset.mem_inter.mp hx).2⟩
            have hABcard : (A ∩ B).card = 2 ^ (d - 1) - 1 -
                ((projectionPool S).card - 2 ^ (d - 1)) := by
              have hsd : (B \ A).card = B.card - (B ∩ A).card := by
                rw [Finset.card_sdiff, Finset.inter_comm]
              have hle : (B ∩ A).card ≤ B.card :=
                Finset.card_le_card Finset.inter_subset_left
              have h1 : (projectionPool S).card - 2 ^ (d - 1) =
                  B.card - (B ∩ A).card := he_eq.trans hsd
              rw [hBcard] at h1 hle
              rw [Finset.inter_comm]
              omega
            have hInterLe := Finset.card_le_card hInterSub
            have heLeB : (projectionPool S).card - 2 ^ (d - 1) ≤
                2 ^ (d - 1) - 1 := by
              rw [he_eq]
              exact (Finset.card_le_card (Finset.sdiff_subset)).trans_eq hBcard
            have heLed : (projectionPool S).card - 2 ^ (d - 1) ≤ d - 3 := by
              omega
            have hlin := two_pow_pred_gt_linear d hd4
            omega
        · -- exactly one nonempty slice
          have hlen1 : l.length = 1 := by omega
          have hfiltercard : (Finset.univ.filter
              (fun s : Fin n => 0 < (sliceAt S s).card)).card = 1 := by
            rw [← length_posSliceSizes S]
            exact hlen1
          obtain ⟨s0, hs0⟩ := Finset.card_eq_one.mp hfiltercard
          have hz : ∀ s, s ≠ s0 → sliceAt S s = ∅ := by
            intro s hs
            have hnot : s ∉ Finset.univ.filter
                (fun t : Fin n => 0 < (sliceAt S t).card) := by
              rw [hs0]
              simp [hs]
            have hnotpos : ¬ 0 < (sliceAt S s).card := by simpa using hnot
            exact Finset.card_eq_zero.mp (by omega)
          set Q := sliceAt S s0
          have hQcard : Q.card = S.card := slice_card_sum_single S s0 hz
          have hQdef : Claims.PaperLevel.defect Q = Claims.PaperLevel.defect S :=
            defect_eq_slice_of_single S s0 hz
          have hcardQ : Q.card = 2 ^ d - 1 := hQcard.trans hcard
          have hdefQ : E_seq (2 ^ d - 2) + 2 ≤ Claims.PaperLevel.defect Q := by
            rw [hQdef]
            exact hdef
          obtain ⟨B, hBbox, v, hvB, hQeq⟩ := ik Q hcardQ hdefQ
          have hBcard : B.card = 2 ^ d := by
            have hce := Finset.card_erase_of_mem hvB
            rw [← hQeq, hcardQ] at hce
            omega
          exact lift_single_slice_erase hz hBbox hBcard hvB hQeq (by omega)

/-- **Secondary fracture gap** (Conjecture `secondary-gap`): a `(2^d - 1)`-set
of defect at least `E(2^d - 2) + 2` is a `d`-box with one vertex removed. -/
theorem secondary_fracture_gap : Claims.PaperLevel.SecondaryFractureGap := by
  intro n k d S hd hcard hdef
  exact secondary_fracture_gap_aux d hd n k S hcard hdef

end

end Arrangement
