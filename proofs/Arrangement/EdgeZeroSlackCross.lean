import Arrangement.EdgeZeroSlackBasic

/-!
# Zero-slack edge connectivity: cross edges between coordinate slices
-/

set_option autoImplicit false

namespace Arrangement.EdgeConnectivity

open Finset Function

section CrossEdges

/-- Distinguished-slice cross bound:
`m * |Q_{s₀}| ≤ |crossSliceBdry S| + ∑_{s ≠ s₀} |Q_s|`. -/
lemma distinguished_slice_cross {n' k' : ℕ} (hkn : k' ≤ n')
    (S : Finset (ArrVertex (n' + 1) (k' + 1))) (s₀ : Fin (n' + 1)) :
    (n' - k') * (sliceAt0 S s₀).card ≤
      (crossSliceBdry S).card +
      ∑ s ∈ Finset.univ.erase s₀, (sliceAt0 S s).card := by
  classical
  rw [card_edgeBdry_cross]
  set m := n' - k'
  let P₀ : Finset (ArrVertex (n' + 1) k') := (sliceAt0 S s₀).image fun u => tailWord (liftSlice s₀ u)
  have hP0_card : P₀.card = (sliceAt0 S s₀).card := by
    refine Finset.card_image_of_injective _ fun u v h => ?_
    apply liftSlice_inj s₀
    apply Subtype.ext
    funext r
    refine Fin.cases rfl (fun r' => congrArg (fun x => x.val r') h) r
  have hc_pos : ∀ p ∈ P₀, 1 ≤ (tailFiber S p).card := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.card_pos.mpr ⟨liftSlice s₀ u, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hu).2, rfl⟩⟩
  have hc_le : ∀ p : ArrVertex (n' + 1) k', (tailFiber S p).card ≤ m + 1 := by
    intro p
    have hsub : tailFiber S p ⊆ tailFiber Finset.univ p :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hcard := (Finset.card_le_card hsub).trans_eq (card_tailFiber_univ p)
    omega
  have hid : ∀ p ∈ P₀,
      m ≤ (tailFiber S p).card * (m + 1 - (tailFiber S p).card) + ((tailFiber S p).card - 1) := by
    intro p hp
    have h1 := hc_pos p hp
    have h2 := hc_le p
    zify [h1, h2]
    nlinarith
  have hsumP0 : m * P₀.card ≤
      (∑ p ∈ P₀, (tailFiber S p).card * (m + 1 - (tailFiber S p).card)) +
      (∑ p ∈ P₀, ((tailFiber S p).card - 1)) := by
    rw [← Finset.sum_add_distrib]
    calc m * P₀.card = ∑ _p ∈ P₀, m := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hid
  have hcross_ge :
      ∑ p ∈ P₀, (tailFiber S p).card * (m + 1 - (tailFiber S p).card) ≤
      ∑ p : ArrVertex (n' + 1) k',
        (tailFiber S p).card * (n' + 1 - k' - (tailFiber S p).card) := by
    have hm1 : m + 1 = n' + 1 - k' := by omega
    rw [hm1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  have hrest_ge :
      (∑ p ∈ P₀, ((tailFiber S p).card - 1)) ≤
      ∑ s ∈ Finset.univ.erase s₀, (sliceAt0 S s).card := by
    have hcard_other :
        (∑ p ∈ P₀, ((tailFiber S p).card - 1)) =
        (S.filter fun w => tailWord w ∈ P₀ ∧ w.val 0 ≠ s₀).card := by
      have heq : ∀ p ∈ P₀, (tailFiber S p).card - 1 =
          ((tailFiber S p).filter fun w => w.val 0 ≠ s₀).card := by
        intro p hp
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
        have hmem : liftSlice s₀ u ∈ tailFiber S (tailWord (liftSlice s₀ u)) :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩
        have hfil : (tailFiber S (tailWord (liftSlice s₀ u))).filter (fun w => w.val 0 ≠ s₀) =
            (tailFiber S (tailWord (liftSlice s₀ u))).erase (liftSlice s₀ u) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_erase, tailFiber]
          constructor
          · rintro ⟨⟨hwS, hwt⟩, h0⟩
            refine ⟨fun heq => h0 (by rw [heq]; rfl), hwS, hwt⟩
          · rintro ⟨hne, hwS, hwt⟩
            refine ⟨⟨hwS, hwt⟩, fun h0 => hne ?_⟩
            apply Subtype.ext; funext r
            refine Fin.cases h0 (fun r' => congrArg (fun x => x.val r') hwt) r
        rw [hfil, Finset.card_erase_of_mem hmem]
      rw [Finset.sum_congr rfl heq, ← Finset.card_biUnion]
      · congr 1
        ext w
        simp [tailFiber, and_assoc, and_comm]
      · intro p₁ _ p₂ _ hne
        refine Finset.disjoint_left.mpr ?_
        intro w hw₁ hw₂
        exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).2)
    rw [hcard_other]
    have hsum_all := card_sliceAt0_sum S
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)] at hsum_all
    have hsub : (S.filter fun w => tailWord w ∈ P₀ ∧ w.val 0 ≠ s₀) ⊆
        S.filter fun w => w.val 0 ≠ s₀ :=
      Finset.monotone_filter_right _ (fun _ _ h => h.2)
    have hnot0 : (S.filter fun w => w.val 0 ≠ s₀).card =
        ∑ s ∈ Finset.univ.erase s₀, (sliceAt0 S s).card := by
      have h0 : (S.filter fun w => w.val 0 = s₀).card = (sliceAt0 S s₀).card := by
        refine (Finset.card_bij (fun u _ => liftSlice s₀ u) ?_ ?_ ?_).symm
        · intro u hu; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩
        · intro a _ b _ h; exact liftSlice_inj s₀ h
        · intro w hw
          let p := sliceEquiv n' k' w
          have hpw := (sliceEquiv n' k').symm_apply_apply w
          have hp1 : p.1 = s₀ := (congrArg (fun z => z.val 0) hpw).trans (Finset.mem_filter.mp hw).2
          have hL : liftSlice p.1 p.2 = w := hpw
          rw [hp1] at hL
          exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [hL]; exact (Finset.mem_filter.mp hw).1⟩, hL⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun w => w.val 0 = s₀)
      simp only [ne_eq] at hsum_all hsplit ⊢
      omega
    exact (Finset.card_le_card hsub).trans_eq hnot0
  rw [hP0_card] at hsumP0
  omega

/-- Cross-edges from slice `s₀` to slice `s₁` (`s₀ ≠ s₁`). -/
noncomputable def crossPair {n' k' : ℕ} (S : Finset (ArrVertex (n' + 1) (k' + 1)))
    (s₀ s₁ : Fin (n' + 1)) : Finset (ArrVertex (n' + 1) (k' + 1) × ArrVertex (n' + 1) (k' + 1)) := by
  classical
  exact (edgeBdry S).filter fun uv => uv.1.val 0 = s₀ ∧ uv.2.val 0 = s₁

/-- Matching lower bound between a heavy slice `s₀` and a light slice `s₁`:
`(n' - 1)_{k'} ≤ |crossPair S s₀ s₁| + (|V'| - |Q_{s₀}|) + |Q_{s₁}|`. -/
lemma crossPair_matching_ge {n' k' : ℕ} (hn' : 1 ≤ n')
    (S : Finset (ArrVertex (n' + 1) (k' + 1))) {s₀ s₁ : Fin (n' + 1)} (hs : s₀ ≠ s₁) :
    (n' - 1).descFactorial k' ≤
      (crossPair S s₀ s₁).card +
      (Fintype.card (ArrVertex n' k') - (sliceAt0 S s₀).card) +
      (sliceAt0 S s₁).card := by
  classical
  let Avoid := (Finset.univ : Finset (ArrVertex (n' + 1) k')).filter fun p =>
    (∀ r, p.val r ≠ s₀) ∧ (∀ r, p.val r ≠ s₁)
  have hAvoid_card : Avoid.card = (n' - 1).descFactorial k' := by
    rw [← card_arrVertex (n' - 1) k']
    obtain ⟨n'', rfl⟩ : ∃ n'', n' = n'' + 1 := ⟨n' - 1, by omega⟩
    let s₁' : Fin (n'' + 1) := Classical.choose (Fin.exists_succAbove_eq hs.symm)
    have hs₁' : s₀.succAbove s₁' = s₁ := Classical.choose_spec (Fin.exists_succAbove_eq hs.symm)
    let emb : Fin n'' ↪ Fin (n'' + 2) :=
      ⟨fun x => s₀.succAbove (s₁'.succAbove x),
        fun a b h => Fin.succAbove_right_injective (Fin.succAbove_right_injective h)⟩
    refine (Finset.card_bij (fun (q : ArrVertex n'' k') _ =>
      (⟨fun r => emb (q.val r), fun a b h => q.property (emb.injective h)⟩ :
        ArrVertex (n'' + 2) k')) ?_ ?_ ?_).symm
    · intro q _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => Fin.succAbove_ne s₀ _,
        fun r h => Fin.succAbove_ne s₁' (q.val r)
          (Fin.succAbove_right_injective (h.trans hs₁'.symm))⟩
    · intro a _ b _ h
      apply Subtype.ext; funext r
      exact emb.injective (congrArg (fun z => z.val r) h)
    · intro p hp
      obtain ⟨hp0, hp1⟩ := (Finset.mem_filter.mp hp).2
      have hmid : ∀ r, ∃ y : Fin (n'' + 1), s₀.succAbove y = p.val r ∧ y ≠ s₁' := fun r => by
        obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq (hp0 r)
        exact ⟨y, hy, fun heq => hp1 r (by rw [← hy, heq, hs₁'])⟩
      let qf : Fin k' → Fin n'' := fun r =>
        Classical.choose (Fin.exists_succAbove_eq (Classical.choose_spec (hmid r)).2)
      have hqf : ∀ r, emb (qf r) = p.val r := fun r => by
        show s₀.succAbove (s₁'.succAbove (qf r)) = p.val r
        rw [Classical.choose_spec (Fin.exists_succAbove_eq (Classical.choose_spec (hmid r)).2)]
        exact (Classical.choose_spec (hmid r)).1
      refine ⟨⟨qf, fun a b h => p.property (by rw [← hqf a, ← hqf b, h])⟩, Finset.mem_univ _, ?_⟩
      apply Subtype.ext; funext r; exact hqf r
  let mk0 : (p : ArrVertex (n' + 1) k') → (∀ r, p.val r ≠ s₀) → ArrVertex (n' + 1) (k' + 1) :=
    fun p hp => ⟨Fin.cons s₀ p.val,
      Fin.cons_injective_iff.mpr ⟨fun ⟨r, h⟩ => hp r h, p.property⟩⟩
  let mk1 : (p : ArrVertex (n' + 1) k') → (∀ r, p.val r ≠ s₁) → ArrVertex (n' + 1) (k' + 1) :=
    fun p hp => ⟨Fin.cons s₁ p.val,
      Fin.cons_injective_iff.mpr ⟨fun ⟨r, h⟩ => hp r h, p.property⟩⟩
  let A_hit := Avoid.filter fun p => ∃ h0 : ∀ r, p.val r ≠ s₀, ∃ h1 : ∀ r, p.val r ≠ s₁,
    mk0 p h0 ∈ S ∧ mk1 p h1 ∉ S
  let A_miss0 := Avoid.filter fun p => ∃ h0 : ∀ r, p.val r ≠ s₀, mk0 p h0 ∉ S
  let A_in1 := Avoid.filter fun p => ∃ h1 : ∀ r, p.val r ≠ s₁, mk1 p h1 ∈ S
  have hcov : Avoid ⊆ A_hit ∪ A_miss0 ∪ A_in1 := by
    intro p hp
    obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hp).2
    by_cases hm0 : mk0 p h0 ∈ S
    · by_cases hm1 : mk1 p h1 ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1, hm1⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h0, h1, hm0, hm1⟩))
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h0, hm0⟩))
  have h1 : A_hit.card ≤ (crossPair S s₀ s₁).card := by
    rw [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn
      (fun x : {p // p ∈ A_hit} =>
        let h := (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2
        (mk0 x.1 h.1, mk1 x.1 h.2)) ?_ ?_
    · rintro ⟨p, hp⟩ _
      obtain ⟨hpA, h0, h1, hm0, hm1⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨?_, rfl, rfl⟩
      simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      refine ⟨⟨hm0, hm1⟩, adj_of_single_diff 0 hs fun r hr => ?_⟩
      obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hr; rfl
    · rintro ⟨p, hp⟩ _ ⟨q, hq⟩ _ heq
      apply Subtype.ext; apply Subtype.ext; funext r
      exact congrArg (fun w : ArrVertex (n' + 1) (k' + 1) => w.val r.succ) (Prod.mk.inj heq).1
  have h2 : A_miss0.card ≤ Fintype.card (ArrVertex n' k') - (sliceAt0 S s₀).card := by
    rw [← Finset.card_attach, ← Finset.card_univ,
      ← Finset.card_sdiff_of_subset (Finset.subset_univ (sliceAt0 S s₀))]
    refine Finset.card_le_card_of_injOn
      (fun x : {p // p ∈ A_miss0} =>
        let h0 := (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2.1
        (sliceEquiv n' k' (mk0 x.1 h0)).2) ?_ ?_
    · rintro ⟨p, hp⟩ _
      obtain ⟨hpA, h0, hm0⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => hm0 ?_⟩
      have hpw := (sliceEquiv n' k').symm_apply_apply (mk0 p h0)
      have hp1 : (sliceEquiv n' k' (mk0 p h0)).1 = s₀ := congrArg (fun z => z.val 0) hpw
      have hL : liftSlice (sliceEquiv n' k' (mk0 p h0)).1
          (sliceEquiv n' k' (mk0 p h0)).2 = mk0 p h0 := hpw
      rw [hp1] at hL
      have hm := (Finset.mem_filter.mp hmem).2
      rwa [hL] at hm
    · rintro ⟨p, hp⟩ _ ⟨q, hq⟩ _ heq
      have h0p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
      have h0q := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
      have hp1 : (sliceEquiv n' k' (mk0 p h0p)).1 = s₀ :=
        congrArg (fun z => z.val 0) ((sliceEquiv n' k').symm_apply_apply (mk0 p h0p))
      have hq1 : (sliceEquiv n' k' (mk0 q h0q)).1 = s₀ :=
        congrArg (fun z => z.val 0) ((sliceEquiv n' k').symm_apply_apply (mk0 q h0q))
      have hmk := (sliceEquiv n' k').injective (Prod.ext (hp1.trans hq1.symm) heq)
      apply Subtype.ext; apply Subtype.ext; funext r
      exact congrArg (fun w : ArrVertex (n' + 1) (k' + 1) => w.val r.succ) hmk
  have h3 : A_in1.card ≤ (sliceAt0 S s₁).card := by
    rw [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn
      (fun x : {p // p ∈ A_in1} =>
        let h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2.2
        (sliceEquiv n' k' (mk1 x.1 h1)).2) ?_ ?_
    · rintro ⟨p, hp⟩ _
      obtain ⟨hpA, h1, hm1⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hpw := (sliceEquiv n' k').symm_apply_apply (mk1 p h1)
      have hp1 : (sliceEquiv n' k' (mk1 p h1)).1 = s₁ := congrArg (fun z => z.val 0) hpw
      have hL : liftSlice (sliceEquiv n' k' (mk1 p h1)).1
          (sliceEquiv n' k' (mk1 p h1)).2 = mk1 p h1 := hpw
      rw [hp1] at hL
      rw [hL]
      exact hm1
    · rintro ⟨p, hp⟩ _ ⟨q, hq⟩ _ heq
      have h1p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
      have h1q := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2
      have hp1 : (sliceEquiv n' k' (mk1 p h1p)).1 = s₁ :=
        congrArg (fun z => z.val 0) ((sliceEquiv n' k').symm_apply_apply (mk1 p h1p))
      have hq1 : (sliceEquiv n' k' (mk1 q h1q)).1 = s₁ :=
        congrArg (fun z => z.val 0) ((sliceEquiv n' k').symm_apply_apply (mk1 q h1q))
      have hmk := (sliceEquiv n' k').injective (Prod.ext (hp1.trans hq1.symm) heq)
      apply Subtype.ext; apply Subtype.ext; funext r
      exact congrArg (fun w : ArrVertex (n' + 1) (k' + 1) => w.val r.succ) hmk
  have htot := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [hAvoid_card] at htot
  omega

end CrossEdges

end Arrangement.EdgeConnectivity
