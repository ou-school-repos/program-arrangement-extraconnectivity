import Arrangement.CollisionIncrementResearch

/-!
# Formalizing the one-step collision split

This file is deliberately outside the library roots. It develops proofs of
the identities stated in `CollisionIncrementResearch.lean`, leaving the
reduced counting inequality as the substantive open problem.
-/

open Arrangement

lemma same_root_adjacent {n k : ℕ} (u w : ArrVertex n k) (q : Fin k)
    (hroot : drop_pos u q = drop_pos w q) (hne : u ≠ w) : arr_adjacent u w := by
  classical
  have hdiff :
      (Finset.univ.filter (fun p : Fin k => u.val p ≠ w.val p)) = {q} := by
    ext p
    by_cases hp : p = q
    · subst p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro _
        trivial
      · intro _ heq
        apply hne
        exact Subtype.ext (by
          funext r
          by_cases hr : r = q
          · subst r
            exact heq
          · exact congrFun hroot ⟨r, hr⟩)
    · have hval : u.val p = w.val p := by
        have := congrFun hroot ⟨p, hp⟩
        exact this
      simp [hval, hp]
  unfold arr_adjacent
  rw [hdiff]
  simp

lemma adjacent_shares_root {n k : ℕ} (u w : ArrVertex n k)
    (hadj : arr_adjacent u w) :
    ∃ q : Fin k, drop_pos u q = drop_pos w q := by
  classical
  unfold arr_adjacent at hadj
  obtain ⟨q, hfilter⟩ := Finset.card_eq_one.mp hadj
  refine ⟨q, ?_⟩
  funext ⟨r, hr⟩
  have hrnot : r ∉ Finset.univ.filter (fun p : Fin k => u.val p ≠ w.val p) := by
    rw [hfilter]
    simp [hr]
  by_contra hne
  exact hrnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)

noncomputable def newLineUnion {n k : ℕ} (S : Finset (ArrVertex n k))
    (v : ArrVertex n k) : Finset (ArrVertex n k) := by
  classical
  exact (Finset.univ : Finset (Fin k)).biUnion (fun q =>
    if drop_pos v q ∈ S.image (fun w => drop_pos w q) then ∅
    else rootLine v q \ {v})

lemma mem_newLineUnion_iff {n k : ℕ} (S : Finset (ArrVertex n k))
    (v w : ArrVertex n k) :
    w ∈ newLineUnion S v ↔
      ∃ q : Fin k,
        drop_pos v q ∉ S.image (fun x => drop_pos x q) ∧
          w ∈ rootLine v q \ {v} := by
  classical
  unfold newLineUnion
  rw [Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hmem⟩
    by_cases hcovered : ∃ x ∈ S, drop_pos x q = drop_pos v q
    · simp [hcovered] at hmem
    · have hnew : drop_pos v q ∉ S.image (fun x => drop_pos x q) := by
        simpa [Finset.mem_image] using hcovered
      have hline : w ∈ rootLine v q \ {v} := by simpa [hcovered] using hmem
      exact ⟨q, hnew, hline⟩
  · rintro ⟨q, hnew, hline⟩
    refine ⟨q, ?_⟩
    have hnot : ¬ ∃ x ∈ S, drop_pos x q = drop_pos v q := by
      simpa [Finset.mem_image] using hnew
    simpa [hnot] using hline

lemma externalBoundary_insert_eq {n k : ℕ} (S : Finset (ArrVertex n k))
    (v : ArrVertex n k) :
    externalBoundary (insert v S) =
      (externalBoundary S \ {v}) ∪ newLineUnion S v := by
  classical
  ext w
  rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
    mem_newLineUnion_iff]
  simp only [externalBoundary, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨hwnot, u, hu, hadj⟩
    have hwnotS : w ∉ S := fun hwS => hwnot (Or.inr hwS)
    have hwnotv : w ≠ v := fun hwv => hwnot (Or.inl hwv)
    rcases hu with huv | huS
    · subst u
      obtain ⟨q, hroot⟩ := adjacent_shares_root v w hadj
      by_cases hcovered : drop_pos v q ∈ S.image (fun x => drop_pos x q)
      · rcases Finset.mem_image.mp hcovered with ⟨x, hx, hxr⟩
        left
        refine ⟨?_, hwnotv⟩
        refine ⟨hwnotS, x, hx, same_root_adjacent x w q (hxr.trans hroot) ?_⟩
        intro hEq
        exact hwnotS (hEq ▸ hx)
      · right
        have hwLine : w ∈ rootLine v q \ {v} := by
          simp [rootLine, hroot.symm, hwnotv]
        exact ⟨q, hcovered, hwLine⟩
    · left
      refine ⟨?_, hwnotv⟩
      exact ⟨hwnotS, u, huS, hadj⟩
  · rintro (⟨⟨hwnotS, u, huS, hadj⟩, hwnotv⟩ |
      ⟨q, hnew, hwLine⟩)
    · refine ⟨?_, u, Or.inr huS, hadj⟩
      intro hwInsert
      rcases hwInsert with hwv | hwS
      · exact hwnotv hwv
      · exact hwnotS hwS
    · simp only [Finset.mem_sdiff, Finset.mem_singleton] at hwLine
      have hwnotS : w ∉ S := by
        intro hwS
        apply hnew
        have hline : drop_pos w q = drop_pos v q := by
          simpa [rootLine] using hwLine.1
        exact Finset.mem_image.mpr ⟨w, hwS, hline⟩
      have hline : drop_pos w q = drop_pos v q := by
        simpa [rootLine] using hwLine.1
      refine ⟨?_, v, Or.inl rfl, same_root_adjacent v w q hline.symm ?_⟩
      · intro hwInsert
        rcases hwInsert with hwv | hwS
        · exact hwLine.2 hwv
        · exact hwnotS hwS
      · intro hEq
        exact hwLine.2 hEq.symm

lemma rootLine_neighbors_disjoint {n k : ℕ} (v : ArrVertex n k)
    (q r : Fin k) (hqr : q ≠ r) :
    Disjoint (rootLine v q \ {v}) (rootLine v r \ {v}) := by
  classical
  rw [Finset.disjoint_left]
  intro w hwq hwr
  simp only [Finset.mem_sdiff, Finset.mem_singleton] at hwq hwr
  have hrootQ : drop_pos w q = drop_pos v q := by
    simpa [rootLine] using hwq.1
  have hrootR : drop_pos w r = drop_pos v r := by
    simpa [rootLine] using hwr.1
  have heq : w = v := by
    apply Subtype.ext
    funext p
    by_cases hp : p = q
    · subst p
      exact congrFun hrootR ⟨q, hqr⟩
    · exact congrFun hrootQ ⟨p, hp⟩
  exact hwq.2 heq

lemma rootLine_card {n k : ℕ} (v : ArrVertex n k) (q : Fin k) (hkn : k ≤ n) :
    (rootLine v q).card = n - k + 1 := by
  classical
  have hinj : Function.Injective (drop_pos v q) := by
    intro x y hxy
    apply Subtype.ext
    exact v.property hxy
  simpa [rootLine, root_fiber] using
    root_fiber_card_eq q (drop_pos v q) hinj hkn

lemma coord_boundary_insert_covered {n k : ℕ} (S : Finset (ArrVertex n k))
    (v : ArrVertex n k) (q : Fin k)
    (hcovered : ∃ u ∈ S, drop_pos u q = drop_pos v q) :
    coord_boundary (insert v S) q = coord_boundary S q \ {v} := by
  classical
  ext w
  simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro ⟨hwnot, u, hu, hroot⟩
    have hwnotS : w ∉ S := fun hwS => hwnot (Or.inr hwS)
    have hwnotv : w ≠ v := fun hwv => hwnot (Or.inl hwv)
    rcases hu with huv | huS
    · subst u
      rcases hcovered with ⟨u, huS, hrootU⟩
      exact ⟨⟨hwnotS, u, huS, hroot.trans hrootU.symm⟩, hwnotv⟩
    · exact ⟨⟨hwnotS, u, huS, hroot⟩, hwnotv⟩
  · rintro ⟨⟨hwnotS, u, huS, hroot⟩, hwv⟩
    refine ⟨?_, u, Or.inr huS, hroot⟩
    intro hwInsert
    rcases hwInsert with hwv' | hwS
    · exact hwv hwv'
    · exact hwnotS hwS

lemma coord_boundary_insert_new {n k : ℕ} (S : Finset (ArrVertex n k))
    (v : ArrVertex n k) (q : Fin k)
    (hnew : ∀ u ∈ S, drop_pos u q ≠ drop_pos v q) :
    coord_boundary (insert v S) q =
      coord_boundary S q ∪ (rootLine v q \ {v}) := by
  classical
  ext w
  simp only [coord_boundary, rootLine, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
    Finset.mem_insert]
  constructor
  · rintro ⟨hwnot, u, hu, hroot⟩
    have hwnotS : w ∉ S := fun hwS => hwnot (Or.inr hwS)
    have hwnotv : w ≠ v := fun hwv => hwnot (Or.inl hwv)
    rcases hu with huv | huS
    · subst u
      right
      exact ⟨hroot, hwnotv⟩
    · left
      exact ⟨hwnotS, u, huS, hroot⟩
  · rintro (⟨hwnot, u, huS, hroot⟩ | ⟨hroot, hwv⟩)
    · refine ⟨?_, u, Or.inr huS, hroot⟩
      intro hwInsert
      rcases hwInsert with hwv' | hwS
      · subst w
        exact hnew u huS hroot.symm
      · exact hwnot hwS
    · refine ⟨?_, v, Or.inl rfl, hroot⟩
      intro hwInsert
      rcases hwInsert with hwv' | hwS
      · exact hwv hwv'
      · exact hnew w hwS hroot

lemma rootLine_delete_self_card {n k : ℕ} (v : ArrVertex n k) (q : Fin k)
    (hkn : k ≤ n) : (rootLine v q \ {v}).card = n - k := by
  classical
  have hv : v ∈ rootLine v q := by simp [rootLine]
  rw [Finset.card_sdiff]
  simp [rootLine_card v q hkn, hv]

lemma externalBoundary_mem_iff_sharedRoots_pos {n k : ℕ}
    (S : Finset (ArrVertex n k)) (v : ArrVertex n k) (hv : v ∉ S) :
    v ∈ externalBoundary S ↔ 1 ≤ sharedRoots S v := by
  classical
  constructor
  · intro hvExt
    simp only [externalBoundary, Finset.mem_filter, Finset.mem_univ,
      true_and] at hvExt
    obtain ⟨_, u, hu, hadj⟩ := hvExt
    obtain ⟨q, hroot⟩ := adjacent_shares_root u v hadj
    have hmem : drop_pos v q ∈ S.image (fun w => drop_pos w q) :=
      Finset.mem_image.mpr ⟨u, hu, hroot⟩
    have hq : q ∈ (Finset.univ.filter fun q : Fin k =>
        drop_pos v q ∈ S.image (fun w => drop_pos w q)) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hmem⟩
    have hpos := Finset.card_pos.mpr ⟨q, hq⟩
    simpa [sharedRoots] using hpos
  · intro hpos
    have hnonempty :
        ((Finset.univ : Finset (Fin k)).filter fun q =>
          drop_pos v q ∈ S.image (fun w => drop_pos w q)).Nonempty := by
      apply Finset.card_pos.mp
      simpa [sharedRoots] using (show 0 < sharedRoots S v by omega)
    obtain ⟨q, hq⟩ := hnonempty
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨u, hu, hroot⟩ := Finset.mem_image.mp hq
    have hne : u ≠ v := by
      intro heq
      exact hv (heq ▸ hu)
    have hadj := same_root_adjacent u v q hroot hne
    simp only [externalBoundary, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hv, u, hu, hadj⟩

lemma externalBoundary_inter_newLineUnion_card {n k : ℕ}
    (S : Finset (ArrVertex n k)) (v : ArrVertex n k) :
    ((externalBoundary S) ∩ newLineUnion S v).card = newLineHits S v := by
  classical
  have hset :
      externalBoundary S ∩ newLineUnion S v =
        (Finset.univ : Finset (Fin k)).biUnion (fun q =>
          if drop_pos v q ∈ S.image (fun w => drop_pos w q) then ∅
          else externalBoundary S ∩ (rootLine v q \ {v})) := by
    ext w
    constructor
    · intro hw
      rcases Finset.mem_inter.mp hw with ⟨hwExt, hwNew⟩
      obtain ⟨q, hnew, hline⟩ := (mem_newLineUnion_iff S v w).mp hwNew
      apply Finset.mem_biUnion.mpr
      refine ⟨q, Finset.mem_univ q, ?_⟩
      simp only [hnew, if_false]
      exact Finset.mem_inter.mpr ⟨hwExt, hline⟩
    · intro hw
      obtain ⟨q, hq, hmem⟩ := Finset.mem_biUnion.mp hw
      by_cases hcovered : drop_pos v q ∈ S.image (fun x => drop_pos x q)
      · simp [hcovered] at hmem
      · have hparts : w ∈ externalBoundary S ∧ w ∈ rootLine v q \ {v} := by
          simpa [hcovered] using hmem
        refine Finset.mem_inter.mpr ⟨hparts.1, ?_⟩
        exact (mem_newLineUnion_iff S v w).mpr ⟨q, hcovered, hparts.2⟩
  rw [hset, Finset.card_biUnion]
  · unfold newLineHits
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hcovered : drop_pos v q ∈ S.image (fun w => drop_pos w q)
    · have hcov : ∃ u ∈ S, drop_pos u q = drop_pos v q :=
        Finset.mem_image.mp hcovered
      simp [hcovered]
    · have hcov : ¬ ∃ u ∈ S, drop_pos u q = drop_pos v q := by
        simpa [Finset.mem_image] using hcovered
      simp [hcovered]
  · intro q hq r hr hqr
    by_cases hcoveredQ : drop_pos v q ∈ S.image (fun w => drop_pos w q)
    · change Disjoint
        (if drop_pos v q ∈ S.image (fun w => drop_pos w q) then ∅ else
          externalBoundary S ∩ (rootLine v q \ {v}))
        (if drop_pos v r ∈ S.image (fun w => drop_pos w r) then ∅ else
          externalBoundary S ∩ (rootLine v r \ {v}))
      simp [hcoveredQ]
    · by_cases hcoveredR : drop_pos v r ∈ S.image (fun w => drop_pos w r)
      · change Disjoint
          (if drop_pos v q ∈ S.image (fun w => drop_pos w q) then ∅ else
            externalBoundary S ∩ (rootLine v q \ {v}))
          (if drop_pos v r ∈ S.image (fun w => drop_pos w r) then ∅ else
            externalBoundary S ∩ (rootLine v r \ {v}))
        simp [hcoveredR]
      · change Disjoint
          (if drop_pos v q ∈ S.image (fun w => drop_pos w q) then ∅ else
            externalBoundary S ∩ (rootLine v q \ {v}))
          (if drop_pos v r ∈ S.image (fun w => drop_pos w r) then ∅ else
            externalBoundary S ∩ (rootLine v r \ {v}))
        simp only [if_neg hcoveredQ, if_neg hcoveredR]
        apply Finset.disjoint_left.mpr
        intro w hwq hwr
        have hdisj := Finset.disjoint_left.mp
          (rootLine_neighbors_disjoint v q r hqr)
        exact hdisj (Finset.mem_inter.mp hwq).2 (Finset.mem_inter.mp hwr).2

lemma newLineUnion_card {n k : ℕ} (S : Finset (ArrVertex n k))
    (v : ArrVertex n k) (hkn : k ≤ n) :
    (newLineUnion S v).card =
      ∑ q ∈ (Finset.univ : Finset (Fin k)),
        if drop_pos v q ∈ S.image (fun w => drop_pos w q) then 0 else n - k := by
  classical
  unfold newLineUnion
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro q hq
    by_cases hcovered : drop_pos v q ∈ S.image (fun w => drop_pos w q)
    · simp [hcovered]
    · simp [hcovered, rootLine_delete_self_card v q hkn]
  · intro q hq r hr hqr
    by_cases hcoveredQ : drop_pos v q ∈ S.image (fun w => drop_pos w q)
    ·
      change Disjoint
        (if drop_pos v q ∈ S.image (fun w => drop_pos w q) then ∅ else rootLine v q \ {v})
        (if drop_pos v r ∈ S.image (fun w => drop_pos w r) then ∅ else rootLine v r \ {v})
      simp [hcoveredQ]
    · by_cases hcoveredR : drop_pos v r ∈ S.image (fun w => drop_pos w r)
      ·
        change Disjoint
          (if drop_pos v q ∈ S.image (fun w => drop_pos w q) then ∅ else rootLine v q \ {v})
          (if drop_pos v r ∈ S.image (fun w => drop_pos w r) then ∅ else rootLine v r \ {v})
        simp [hcoveredR]
      ·
        change Disjoint
          (if drop_pos v q ∈ S.image (fun w => drop_pos w q) then ∅ else rootLine v q \ {v})
          (if drop_pos v r ∈ S.image (fun w => drop_pos w r) then ∅ else rootLine v r \ {v})
        simp [hcoveredQ, hcoveredR, rootLine_neighbors_disjoint v q r hqr]

lemma coord_boundary_insert_card_change {n k : ℕ}
    (S : Finset (ArrVertex n k)) (v : ArrVertex n k) (q : Fin k)
    (hv : v ∉ S) (hkn : k ≤ n) :
    coordBoundaryChange S v q =
      if drop_pos v q ∈ S.image (fun w => drop_pos w q) then (-1 : ℤ)
      else (n - k : ℤ) := by
  classical
  by_cases hroot : drop_pos v q ∈ S.image (fun w => drop_pos w q)
  · have hcovered : ∃ u ∈ S, drop_pos u q = drop_pos v q := by
      rcases Finset.mem_image.mp hroot with ⟨u, hu, heq⟩
      exact ⟨u, hu, heq⟩
    have hvBoundary : v ∈ coord_boundary S q := by
      rcases hcovered with ⟨u, hu, hrootU⟩
      simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hv, u, hu, hrootU.symm⟩
    unfold coordBoundaryChange
    rw [coord_boundary_insert_covered S v q hcovered]
    have hcard : (coord_boundary S q \ {v}).card + 1 =
        (coord_boundary S q).card := by
      rw [Finset.card_sdiff]
      have hinter : coord_boundary S q ∩ {v} = {v} := by
        ext w
        simp [hvBoundary]
      have hinter' : {v} ∩ coord_boundary S q = {v} := by
        simpa [Finset.inter_comm] using hinter
      rw [hinter']
      simp only [Finset.card_singleton]
      exact Nat.sub_add_cancel (by
        have hpos : 0 < (coord_boundary S q).card :=
          Finset.card_pos.mpr ⟨v, hvBoundary⟩
        omega)
    have hcardZ : ((coord_boundary S q \ {v}).card : ℤ) + 1 =
        ((coord_boundary S q).card : ℤ) := by exact_mod_cast hcard
    have hdelta : ((coord_boundary S q \ {v}).card : ℤ) -
        (coord_boundary S q).card = -1 := by omega
    simpa only [coordBoundaryChange, if_pos hroot] using hdelta


  · have hnew : ∀ u ∈ S, drop_pos u q ≠ drop_pos v q := by
      intro u hu heq
      apply hroot
      exact Finset.mem_image.mpr ⟨u, hu, heq⟩
    unfold coordBoundaryChange
    have hdisj : Disjoint (coord_boundary S q) (rootLine v q \ {v}) := by
      rw [Finset.disjoint_left]
      intro w hwOld hwLine
      simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hwOld
      simp only [Finset.mem_sdiff, Finset.mem_singleton] at hwLine
      rcases hwOld with ⟨_, u, hu, heq⟩
      have hline : drop_pos w q = drop_pos v q := by
        simpa [rootLine] using hwLine.1
      exact hnew u hu (heq.symm.trans hline)
    rw [coord_boundary_insert_new S v q hnew]
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hcard, rootLine_delete_self_card v q hkn]
    have hdelta :
        (((coord_boundary S q).card + (n - k) : ℕ) : ℤ) -
          (coord_boundary S q).card = (n - k : ℤ) := by
      push_cast
      omega
    simpa only [coordBoundaryChange, if_neg hroot] using hdelta

lemma externalBoundaryChange_formula {n k : ℕ}
    (S : Finset (ArrVertex n k)) (v : ArrVertex n k)
    (hv : v ∉ S) :
    externalBoundaryChange S v =
      -(if 1 ≤ sharedRoots S v then (1 : ℤ) else 0) +
        (newLineUnion S v).card - newLineHits S v := by
  classical
  have hcardExt (T : Finset (ArrVertex n k)) :
      (externalBoundary T).card = external_neighbors T := by
    simp [externalBoundary, external_neighbors]
  have hremove :
      ((externalBoundary S \ {v}).card : ℤ) =
        (externalBoundary S).card -
          (if v ∈ externalBoundary S then (1 : ℤ) else 0) := by
    by_cases hmem : v ∈ externalBoundary S
    · have hinter : {v} ∩ externalBoundary S = {v} := by
        ext w
        simp [hmem]
      rw [Finset.card_sdiff, hinter]
      have hpos : 1 ≤ (externalBoundary S).card :=
        Finset.card_pos.mpr ⟨v, hmem⟩
      simp only [Finset.card_singleton, if_pos hmem]
      omega
    · have hdiff : externalBoundary S \ {v} = externalBoundary S := by
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · intro h
          exact h.1
        · intro hw
          refine ⟨hw, ?_⟩
          intro hEq
          subst w
          exact hmem hw
      rw [hdiff]
      simp only [if_neg hmem]
      omega
  have hunion := Finset.card_union_add_card_inter
      (externalBoundary S \ {v}) (newLineUnion S v)
  have hset := externalBoundary_insert_eq S v
  have hcastUnion :
      ((externalBoundary (insert v S)).card : ℤ) +
          (((externalBoundary S \ {v}) ∩ newLineUnion S v).card : ℤ) =
        ((externalBoundary S \ {v}).card : ℤ) +
          ((newLineUnion S v).card : ℤ) := by
    rw [hset]
    exact_mod_cast hunion
  have hintersection := externalBoundary_inter_newLineUnion_card S v
  have hvNL : v ∉ newLineUnion S v := by
    intro hmem
    obtain ⟨q, _, hline⟩ := (mem_newLineUnion_iff S v v).mp hmem
    exact (Finset.mem_sdiff.mp hline).2 (by simp)
  have hinterEq :
      (externalBoundary S \ {v}) ∩ newLineUnion S v =
        externalBoundary S ∩ newLineUnion S v := by
    ext w
    constructor
    · intro hw
      rcases Finset.mem_inter.mp hw with ⟨hleft, hright⟩
      exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hleft).1, hright⟩
    · intro hw
      rcases Finset.mem_inter.mp hw with ⟨hleft, hright⟩
      apply Finset.mem_inter.mpr
      refine ⟨Finset.mem_sdiff.mpr ⟨hleft, ?_⟩, hright⟩
      intro heq
      have hwv : w = v := Finset.mem_singleton.mp heq
      rw [hwv] at hright
      exact hvNL hright
  have hvmem := externalBoundary_mem_iff_sharedRoots_pos S v hv
  have hremove' :
      ((externalBoundary S \ {v}).card : ℤ) =
        (externalBoundary S).card -
          (if 1 ≤ sharedRoots S v then (1 : ℤ) else 0) := by
    by_cases hpos : 1 ≤ sharedRoots S v
    · have hvExt : v ∈ externalBoundary S := hvmem.mpr hpos
      simpa only [if_pos hvExt, if_pos hpos] using hremove
    · have hvExt : v ∉ externalBoundary S := fun h => hpos (hvmem.mp h)
      simpa only [if_neg hvExt, if_neg hpos] using hremove
  rw [hinterEq, hintersection] at hcastUnion
  have hcards :
      ((externalBoundary (insert v S)).card : ℤ) =
        (external_neighbors (insert v S) : ℤ) := by
    exact_mod_cast hcardExt (insert v S)
  have hcardsS :
      ((externalBoundary S).card : ℤ) = (external_neighbors S : ℤ) := by
    exact_mod_cast hcardExt S
  have hboundary :
      (external_neighbors (insert v S) : ℤ) - external_neighbors S =
        -(if 1 ≤ sharedRoots S v then (1 : ℤ) else 0) +
          (newLineUnion S v).card - newLineHits S v := by
    rw [← hcards, ← hcardsS]
    omega
  exact hboundary

theorem collisionSplitIdentity : CollisionSplitIdentity := by
  classical
  change ∀ (n k : ℕ) (S : Finset (ArrVertex n k)) (v : ArrVertex n k),
    v ∉ S →
      (cross_collisions (insert v S) : ℤ) - (cross_collisions S : ℤ) =
        (if 1 ≤ sharedRoots S v then (1 : ℤ) else 0) -
          (sharedRoots S v : ℤ) + (newLineHits S v : ℤ)
  intro n k S v hv
  have hkn : k ≤ n := by
    simpa using Fintype.card_le_of_injective v.val v.property
  let covered : Fin k → Prop := fun q =>
    drop_pos v q ∈ S.image (fun w => drop_pos w q)
  have hsharedNat : sharedRoots S v =
      ∑ q ∈ (Finset.univ : Finset (Fin k)), if covered q then 1 else 0 := by
    unfold sharedRoots
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_filter _ _
  have hshared : (sharedRoots S v : ℤ) =
      ∑ q ∈ (Finset.univ : Finset (Fin k)), if covered q then (1 : ℤ) else 0 := by
    exact_mod_cast hsharedNat
  have hlineNat := newLineUnion_card S v hkn
  have hline : ((newLineUnion S v).card : ℤ) =
      ∑ q ∈ (Finset.univ : Finset (Fin k)),
        if covered q then (0 : ℤ) else (n - k : ℤ) := by
    exact_mod_cast hlineNat
  have hcoord : (∑ q : Fin k, coordBoundaryChange S v q) =
      ∑ q ∈ (Finset.univ : Finset (Fin k)),
        if covered q then (-1 : ℤ) else (n - k : ℤ) := by
    apply Finset.sum_congr rfl
    intro q hq
    simpa only [covered] using coord_boundary_insert_card_change S v q hv hkn
  have hcoordAlg :
      (∑ q : Fin k, if covered q then (-1 : ℤ) else (n - k : ℤ)) =
      (∑ q : Fin k, if covered q then (0 : ℤ) else (n - k : ℤ)) -
      ∑ q : Fin k, if covered q then (1 : ℤ) else 0 := by
    calc
      (∑ q : Fin k, if covered q then (-1 : ℤ) else (n - k : ℤ)) =
          ∑ q : Fin k,
            ((if covered q then (0 : ℤ) else (n - k : ℤ)) -
              (if covered q then (1 : ℤ) else 0)) := by
        apply Finset.sum_congr rfl
        intro q hq
        by_cases hc : covered q <;> simp [hc]
      _ = (∑ q : Fin k, if covered q then (0 : ℤ) else (n - k : ℤ)) -
          ∑ q : Fin k, if covered q then (1 : ℤ) else 0 := by
        rw [Finset.sum_sub_distrib]
  have hcoordSum :
      (∑ q : Fin k, coordBoundaryChange S v q) =
        (newLineUnion S v).card - sharedRoots S v := by
    rw [hcoord, hcoordAlg, ← hline, ← hshared]
  have hcross := cross_collision_step_boundary_identity S v
  rw [hcoordSum, externalBoundaryChange_formula S v hv] at hcross
  omega
