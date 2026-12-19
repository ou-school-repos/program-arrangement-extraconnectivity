import Arrangement.EdgeZeroSlackBase

/-!
# Zero-slack edge connectivity: induction on `k` and the edge-profile bound
-/

set_option autoImplicit false

namespace Arrangement.EdgeConnectivity

open Finset Function

section InductiveStep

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

set_option maxHeartbeats 2000000 in
-- One induction step with six cases; the context is large.
/-- Main inductive lower bound for `m + 1 ≤ |S| ≤ |V| / 2`, `k ≥ 2`, `m ≥ 1`. -/
theorem edgeBdry_ge_half (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (S : Finset (ArrVertex (k + m) k))
    (hlo : m + 1 ≤ S.card) (hhalf : 2 * S.card ≤ Fintype.card (ArrVertex (k + m) k)) :
    (m + 1) * ((k - 1) * m) ≤ (edgeBdry S).card := by
  classical
  induction k with
  | zero => omega
  | succ k' ih =>
    by_cases hk2 : k' = 1
    · subst hk2
      simpa using edgeBdry_two_ge m hm S hlo hhalf
    · have hk' : 2 ≤ k' := by omega
      have hk3 : 3 ≤ k' + 1 := by omega
      set n' := k' + m
      have hne_eq : k' + 1 + m = n' + 1 := by omega
      let eV : ArrVertex (k' + 1 + m) (k' + 1) ≃ ArrVertex (n' + 1) (k' + 1) :=
        { toFun := fun u => ⟨fun r => Fin.cast hne_eq (u.val r),
            fun a b h => u.property (Fin.cast_injective hne_eq h)⟩
          invFun := fun u => ⟨fun r => Fin.cast hne_eq.symm (u.val r),
            fun a b h => u.property (Fin.cast_injective hne_eq.symm h)⟩
          left_inv := fun u => Subtype.ext (funext fun r => by simp)
          right_inv := fun u => Subtype.ext (funext fun r => by simp) }
      let T : Finset (ArrVertex (n' + 1) (k' + 1)) := S.map eV.toEmbedding
      have hTcard : T.card = S.card := Finset.card_map _
      have hTbdry : (edgeBdry T).card = (edgeBdry S).card := by
        refine (Finset.card_bij (fun uv _ => (eV uv.1, eV uv.2)) ?_ ?_ ?_).symm
        · intro uv huv
          simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_univ, true_and] at huv ⊢
          refine ⟨⟨Finset.mem_map_of_mem _ huv.1.1, fun h => huv.1.2 (by
            obtain ⟨x, hx, he⟩ := Finset.mem_map.mp h; exact eV.injective he ▸ hx)⟩, ?_⟩
          exact (congrArg Finset.card (Finset.filter_congr fun _ _ =>
            (Fin.cast_injective hne_eq).ne_iff)).trans huv.2
        · intro a _ b _ h
          exact Prod.ext (eV.injective (Prod.mk.inj h).1) (eV.injective (Prod.mk.inj h).2)
        · rintro ⟨u, v⟩ huv
          simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_univ, true_and] at huv
          refine ⟨(eV.symm u, eV.symm v), ?_,
            Prod.ext (eV.apply_symm_apply u) (eV.apply_symm_apply v)⟩
          simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_univ, true_and]
          refine ⟨⟨by obtain ⟨x, hx, he⟩ := Finset.mem_map.mp huv.1.1; simpa [← he] using hx,
            fun h => huv.1.2 (Finset.mem_map.mpr ⟨eV.symm v, h, eV.apply_symm_apply v⟩)⟩, ?_⟩
          exact (congrArg Finset.card (Finset.filter_congr fun _ _ =>
            (Fin.cast_injective hne_eq.symm).ne_iff)).trans huv.2
      rw [← hTbdry, show k' + 1 - 1 = k' by omega]
      -- Shortcut 1: if `|T| ≤ k' * m`, the simple-graph bound finishes immediately.
      by_cases hmid : T.card ≤ k' * m
      · have := edgeBdry_ge_mid_simple (n := n' + 1) (k := k' + 1) (by omega) T
          (by rw [show n' + 1 - (k' + 1) = m by omega]; omega)
          (by rw [show n' + 1 - (k' + 1) = m by omega]; simpa using hmid)
        simpa [show n' + 1 - (k' + 1) = m by omega] using this
      have hT_gt_2m : 2 * m < T.card := by nlinarith
      let N' := Fintype.card (ArrVertex n' k')
      have hN' : N' = n'.descFactorial k' := card_arrVertex n' k'
      have hN'_ge_pair : n' * (n' - 1) ≤ N' := by
        rw [hN']; exact descFactorial_ge_top_two n' k' hk' (by omega)
      have hN'_ge_m : (m + k') * (m + 1) ≤ N' := by
        rw [hN', show n' = m + k' by omega]; exact descFactorial_ge_pair m k' hk'
      let q : Fin (n' + 1) → ℕ := fun s => (sliceAt0 T s).card
      have hq : ∀ s, (sliceAt0 T s).card = q s := fun _ => rfl
      let H := (Finset.univ : Finset (Fin (n' + 1))).filter fun s => N' ≤ q s + m
      let L := (Finset.univ : Finset (Fin (n' + 1))).filter fun s => q s ≤ m
      let M := (Finset.univ : Finset (Fin (n' + 1))).filter fun s => m + 1 ≤ q s ∧ q s + m < N'
      have hHLM_disj1 : Disjoint H M := by
        rw [Finset.disjoint_left]; intro s h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.2; omega
      have hHLM_disj2 : Disjoint H L := by
        rw [Finset.disjoint_left]; intro s h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
        have : 2 * m < N' := by nlinarith
        omega
      have hHLM_disj3 : Disjoint M L := by
        rw [Finset.disjoint_left]; intro s h1 h2
        have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
      have hHLM_sum : H.card + M.card + L.card = n' + 1 := by
        have hunion : H ∪ M ∪ L = Finset.univ := by
          ext s
          simp only [Finset.mem_union, H, M, L, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          omega
        rw [← Finset.card_union_of_disjoint hHLM_disj1,
          ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hHLM_disj2, hHLM_disj3⟩),
          hunion, Finset.card_univ, Fintype.card_fin]
      -- Per-slice lower bounds from IH and `edgeBdry_ge_simple`.
      have hslice_mid : ∀ s ∈ M, (m + 1) * ((k' - 1) * m) ≤ (edgeBdry (sliceAt0 T s)).card := by
        intro s hs
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
        by_cases hle : 2 * q s ≤ N'
        · exact ih hk' (sliceAt0 T s) h1 hle
        · rw [← card_edgeBdry_compl]
          have hcc : (Finset.univ \ sliceAt0 T s).card = N' - q s := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          exact ih hk' (Finset.univ \ sliceAt0 T s) (by rw [hcc]; omega)
            (by rw [hcc]; change _ ≤ N'; omega)
      have hslice_light : ∀ s ∈ L, q s * ((k' - 1) * m + 1) ≤ (edgeBdry (sliceAt0 T s)).card := by
        intro s hs
        have hqs : q s ≤ m := (Finset.mem_filter.mp hs).2
        have hsimp := edgeBdry_ge_simple (sliceAt0 T s)
        rw [show n' - k' = m by omega] at hsimp
        have : q s * ((k' - 1) * m + 1) + q s * (q s - 1) ≤ q s * (k' * m) := by
          by_cases h0 : q s = 0
          · simp [h0]
          · have h1 : (k' - 1) * m + 1 + (q s - 1) ≤ k' * m := by
              have : (k' - 1) * m + m = k' * m := by
                rw [← Nat.succ_mul]; congr 1; omega
              omega
            rw [← Nat.mul_add]
            exact Nat.mul_le_mul_left _ h1
        have hq : (sliceAt0 T s).card = q s := rfl
        rw [hq] at hsimp
        omega
      have hslice_heavy : ∀ s ∈ H, (N' - q s) ≤ (edgeBdry (sliceAt0 T s)).card := by
        intro s hs
        have hqs : N' ≤ q s + m := (Finset.mem_filter.mp hs).2
        rw [← card_edgeBdry_compl]
        have hcc : (Finset.univ \ sliceAt0 T s).card = N' - q s := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        have hsimp := edgeBdry_ge_simple (Finset.univ \ sliceAt0 T s)
        rw [hcc, show n' - k' = m by omega] at hsimp
        have hle : N' - q s ≤ m := by omega
        have hxm : N' - q s ≤ k' * m := hle.trans (Nat.le_mul_of_pos_left _ (by omega))
        generalize N' - q s = x at hsimp hxm ⊢
        by_cases h0 : x = 0
        · simp [h0]
        · have h1 : x * (x - 1) + x ≤ x * (k' * m) := by
            calc x * (x - 1) + x = x * x := by
                  rw [← Nat.mul_succ]; congr 1; omega
              _ ≤ x * (k' * m) := Nat.mul_le_mul_left _ hxm
          omega
      -- Shortcut 2: `H.card ≤ n' - 1` (kills all `a ≥ n - 1` branches).
      have hH_le : H.card ≤ n' - 1 := by
        by_contra hbig
        have ha : n' ≤ H.card := by omega
        have hT_lb : H.card * (N' - m) ≤ T.card := by
          rw [← card_sliceAt0_sum T]
          calc H.card * (N' - m) = ∑ _s ∈ H, (N' - m) := by simp
            _ ≤ ∑ s ∈ H, q s := Finset.sum_le_sum fun s hs => by
                have := (Finset.mem_filter.mp hs).2; omega
            _ ≤ ∑ s : Fin (n' + 1), q s :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
        have hT_ub : 2 * T.card ≤ (n' + 1) * N' := by
          rw [hTcard]
          have hcardV : Fintype.card (ArrVertex (k' + 1 + m) (k' + 1)) = (n' + 1) * N' := by
            rw [card_arrVertex, hne_eq, ← succ_mul_descFactorial, hN']
          omega
        have hsq : 2 * m < (n' - 1) * (n' - 1) := by
          have : m + 1 ≤ n' - 1 := by omega
          nlinarith
        have hN_ineq : 2 * n' * m < (n' - 1) * N' := by
          calc 2 * n' * m = n' * (2 * m) := by ring
            _ < n' * ((n' - 1) * (n' - 1)) := Nat.mul_lt_mul_of_pos_left hsq (by omega)
            _ = (n' - 1) * (n' * (n' - 1)) := by ring
            _ ≤ (n' - 1) * N' := Nat.mul_le_mul_left _ hN'_ge_pair
        have hmN : m ≤ N' := le_trans (le_trans (Nat.le_succ m)
          (Nat.le_mul_of_pos_left _ (by omega : 0 < m + k'))) hN'_ge_m
        zify [hmN, (by omega : 1 ≤ n')] at hT_lb hT_ub hN_ineq ha
        nlinarith
      have hsplit := card_edgeBdry_eq_in_add_cross T
      have hIn := card_edgeBdry_in T
      -- Case split on `(M.card, H.card)`.
      by_cases hM2 : 2 ≤ M.card
      · -- Branch 1: `b ≥ 2`.
        have h1 : 2 * ((m + 1) * ((k' - 1) * m)) ≤ (inSliceBdry T).card := by
          rw [hIn]
          calc 2 * ((m + 1) * ((k' - 1) * m))
              ≤ M.card * ((m + 1) * ((k' - 1) * m)) := Nat.mul_le_mul_right _ hM2
            _ = ∑ _s ∈ M, (m + 1) * ((k' - 1) * m) := by simp
            _ ≤ ∑ s ∈ M, (edgeBdry (sliceAt0 T s)).card := Finset.sum_le_sum hslice_mid
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ => Nat.zero_le _
        have : (m + 1) * (k' * m) ≤ 2 * ((m + 1) * ((k' - 1) * m)) := by
          calc (m + 1) * (k' * m) ≤ (m + 1) * ((2 * (k' - 1)) * m) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
            _ = 2 * ((m + 1) * ((k' - 1) * m)) := by ring
        omega
      · by_cases hM1 : M.card = 1
        · obtain ⟨sₘ, hsₘ_eq⟩ := Finset.card_eq_one.mp hM1
          have hsₘ : sₘ ∈ M := by rw [hsₘ_eq]; simp
          by_cases hH0 : H.card = 0
          · -- Branch 2: `b = 1, a = 0`.
            have hL_all : ∀ s ∈ Finset.univ.erase sₘ, s ∈ L := by
              intro s hs
              have hne : s ≠ sₘ := (Finset.mem_erase.mp hs).1
              have hnotH : s ∉ H := by rw [Finset.card_eq_zero.mp hH0]; simp
              have hnotM : s ∉ M := by rw [hsₘ_eq]; simp [hne]
              simp only [H, M, L, Finset.mem_filter, Finset.mem_univ, true_and] at hnotH hnotM ⊢
              omega
            have hcross := distinguished_slice_cross (by omega : k' ≤ n') T sₘ
            rw [show n' - k' = m by omega] at hcross
            have hlight_sum :
                (∑ s ∈ Finset.univ.erase sₘ, q s) ≤
                ∑ s ∈ Finset.univ.erase sₘ, (edgeBdry (sliceAt0 T s)).card :=
              Finset.sum_le_sum fun s hs =>
                (Nat.le_mul_of_pos_right _ (by omega : 0 < (k' - 1) * m + 1)).trans
                  (hslice_light s (hL_all s hs))
            have hsplit_s := Finset.add_sum_erase Finset.univ
              (fun s => (edgeBdry (sliceAt0 T s)).card) (Finset.mem_univ sₘ)
            have hqm : m + 1 ≤ q sₘ := (Finset.mem_filter.mp hsₘ).2.1
            have hmid_bd := hslice_mid sₘ hsₘ
            have hmq : (m + 1) * m ≤ m * q sₘ := by nlinarith
            have hgoal : (m + 1) * (k' * m) = (m + 1) * ((k' - 1) * m) + (m + 1) * m := by
              zify [(by omega : 1 ≤ k')]; ring
            simp only [hq] at *
            omega
          · -- Branch 3: `b = 1, a ≥ 1, d ≥ 1`.
            obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hH0)
            have hLpos : 0 < L.card := by omega
            obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp hLpos
            have hs01 : s₀ ≠ s₁ := fun h => Finset.disjoint_left.mp hHLM_disj2 hs₀ (h ▸ hs₁)
            have hsm0 : sₘ ≠ s₀ := fun h => Finset.disjoint_left.mp hHLM_disj1 (h ▸ hs₀) hsₘ
            have hsm1 : sₘ ≠ s₁ := fun h => Finset.disjoint_left.mp hHLM_disj3 hsₘ (h ▸ hs₁)
            have hmatch := crossPair_matching_ge (by omega) T hs01
            have hcr_le : (crossPair T s₀ s₁).card ≤ (crossSliceBdry T).card := by
              refine Finset.card_le_card fun uv huv => ?_
              obtain ⟨he, h1, h2⟩ := Finset.mem_filter.mp huv
              exact Finset.mem_filter.mpr ⟨he, by rw [h1, h2]; exact hs01⟩
            have h3sum : (edgeBdry (sliceAt0 T sₘ)).card + (edgeBdry (sliceAt0 T s₀)).card +
                (edgeBdry (sliceAt0 T s₁)).card ≤ (inSliceBdry T).card := by
              rw [hIn]
              have h := Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ ({sₘ, s₀, s₁} : Finset (Fin (n' + 1))))
                (f := fun s => (edgeBdry (sliceAt0 T s)).card) fun _ _ _ => Nat.zero_le _
              rw [Finset.sum_insert (by simp [hsm0, hsm1]), Finset.sum_insert (by simp [hs01]),
                Finset.sum_singleton] at h
              omega
            have hmid_bd := hslice_mid sₘ hsₘ
            have hh_bd := hslice_heavy s₀ hs₀
            have hl_bd : q s₁ ≤ (edgeBdry (sliceAt0 T s₁)).card :=
              (Nat.le_mul_of_pos_right _ (by omega : 0 < (k' - 1) * m + 1)).trans
                (hslice_light s₁ hs₁)
            have hdm := descFactorial_match_ge m (k' + 1) hk3 hm
            rw [show m + (k' + 1) - 2 = n' - 1 by omega, show k' + 1 - 1 = k' by omega] at hdm
            have hgoal : (m + 1) * (k' * m) = (m + 1) * ((k' - 1) * m) + (m + 1) * m := by
              zify [(by omega : 1 ≤ k')]; ring
            simp only [hq] at *
            omega
        · -- `b = 0`.
          have hM0 : M.card = 0 := by omega
          by_cases hH0 : H.card = 0
          · -- Branch 6: `b = 0, a = 0`, and `2 * m < T.card`.
            have hL_all : ∀ s : Fin (n' + 1), s ∈ L := fun s => by
              have hnotH : s ∉ H := by rw [Finset.card_eq_zero.mp hH0]; simp
              have hnotM : s ∉ M := by rw [Finset.card_eq_zero.mp hM0]; simp
              simp only [H, M, L, Finset.mem_filter, Finset.mem_univ, true_and] at hnotH hnotM ⊢
              omega
            have hsum : T.card * ((k' - 1) * m + 1) ≤ (inSliceBdry T).card := by
              rw [hIn, ← card_sliceAt0_sum T, Finset.sum_mul]
              exact Finset.sum_le_sum fun s _ => hslice_light s (hL_all s)
            have hgoal : (m + 1) * (k' * m) ≤ T.card * ((k' - 1) * m + 1) := by
              obtain ⟨j, rfl⟩ : ∃ j, k' = j + 2 := ⟨k' - 2, by omega⟩
              refine le_trans ?_ (Nat.mul_le_mul_right _ (show 2 * m + 1 ≤ T.card by omega))
              rw [show j + 2 - 1 = j + 1 by omega]
              refine le_trans (Nat.le_add_right _ (j * (m * m) + m + 1)) (le_of_eq ?_)
              ring
            omega
          · by_cases hH1 : H.card = 1
            · -- Branch 4: `b = 0, a = 1`.
              obtain ⟨s₀, hs₀_eq⟩ := Finset.card_eq_one.mp hH1
              have hs₀ : s₀ ∈ H := by rw [hs₀_eq]; simp
              have hL_all : ∀ s ∈ Finset.univ.erase s₀, s ∈ L := fun s hs => by
                have hne : s ≠ s₀ := (Finset.mem_erase.mp hs).1
                have hnotH : s ∉ H := by rw [hs₀_eq]; simp [hne]
                have hnotM : s ∉ M := by rw [Finset.card_eq_zero.mp hM0]; simp
                simp only [H, M, L, Finset.mem_filter, Finset.mem_univ, true_and] at hnotH hnotM ⊢
                omega
              have hcross := distinguished_slice_cross (by omega : k' ≤ n') T s₀
              rw [show n' - k' = m by omega] at hcross
              have hlight_sum :
                  (∑ s ∈ Finset.univ.erase s₀, q s) ≤ (inSliceBdry T).card := by
                rw [hIn]
                calc (∑ s ∈ Finset.univ.erase s₀, q s)
                    ≤ ∑ s ∈ Finset.univ.erase s₀, (edgeBdry (sliceAt0 T s)).card :=
                      Finset.sum_le_sum fun s hs =>
                        (Nat.le_mul_of_pos_right _ (by omega : 0 < (k' - 1) * m + 1)).trans
                          (hslice_light s (hL_all s hs))
                  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      fun _ _ _ => Nat.zero_le _
              have hqs₀ : (m + 1) * k' ≤ q s₀ := by
                have h1 : N' ≤ q s₀ + m := (Finset.mem_filter.mp hs₀).2
                nlinarith
              have hmq : (m + 1) * (k' * m) ≤ m * q s₀ := by nlinarith
              simp only [hq] at *
              omega
            · -- Branch 5: `b = 0, a ≥ 2, d ≥ 2`.
              have hH2 : 1 < H.card := by omega
              have hL2 : 1 < L.card := by omega
              obtain ⟨s₀, hs₀, s₀', hs₀', h00⟩ := Finset.one_lt_card.mp hH2
              obtain ⟨s₁, hs₁, s₁', hs₁', h11⟩ := Finset.one_lt_card.mp hL2
              have h01 : s₀ ≠ s₁ := fun h => Finset.disjoint_left.mp hHLM_disj2 hs₀ (h ▸ hs₁)
              have h01' : s₀ ≠ s₁' := fun h => Finset.disjoint_left.mp hHLM_disj2 hs₀ (h ▸ hs₁')
              have h0'1 : s₀' ≠ s₁ := fun h => Finset.disjoint_left.mp hHLM_disj2 hs₀' (h ▸ hs₁)
              have h0'1' : s₀' ≠ s₁' := fun h => Finset.disjoint_left.mp hHLM_disj2 hs₀' (h ▸ hs₁')
              have hm1 := crossPair_matching_ge (by omega) T h01
              have hm2 := crossPair_matching_ge (by omega) T h0'1'
              have hdisj_cr : Disjoint (crossPair T s₀ s₁) (crossPair T s₀' s₁') := by
                rw [Finset.disjoint_left]; intro uv h1 h2
                exact h00 ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
              have h4sum : (edgeBdry (sliceAt0 T s₀)).card + (edgeBdry (sliceAt0 T s₀')).card +
                  (edgeBdry (sliceAt0 T s₁)).card + (edgeBdry (sliceAt0 T s₁')).card ≤
                  (inSliceBdry T).card := by
                rw [hIn]
                have h := Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.subset_univ ({s₀, s₀', s₁, s₁'} : Finset (Fin (n' + 1))))
                  (f := fun s => (edgeBdry (sliceAt0 T s)).card) fun _ _ _ => Nat.zero_le _
                rw [Finset.sum_insert (by simp [h00, h01, h01']),
                  Finset.sum_insert (by simp [h0'1, h0'1']),
                  Finset.sum_insert (by simp [h11]), Finset.sum_singleton] at h
                omega
              have hcr_sum : (crossPair T s₀ s₁).card + (crossPair T s₀' s₁').card ≤
                  (crossSliceBdry T).card := by
                rw [← Finset.card_union_of_disjoint hdisj_cr]
                refine Finset.card_le_card fun uv huv => ?_
                rcases Finset.mem_union.mp huv with h | h
                · obtain ⟨he, e1, e2⟩ := Finset.mem_filter.mp h
                  exact Finset.mem_filter.mpr ⟨he, by rw [e1, e2]; exact h01⟩
                · obtain ⟨he, e1, e2⟩ := Finset.mem_filter.mp h
                  exact Finset.mem_filter.mpr ⟨he, by rw [e1, e2]; exact h0'1'⟩
              have hh1 := hslice_heavy s₀ hs₀
              have hh2 := hslice_heavy s₀' hs₀'
              have hl1 : q s₁ ≤ (edgeBdry (sliceAt0 T s₁)).card :=
                (Nat.le_mul_of_pos_right _ (by omega : 0 < (k' - 1) * m + 1)).trans
                  (hslice_light s₁ hs₁)
              have hl2 : q s₁' ≤ (edgeBdry (sliceAt0 T s₁')).card :=
                (Nat.le_mul_of_pos_right _ (by omega : 0 < (k' - 1) * m + 1)).trans
                  (hslice_light s₁' hs₁')
              have hdm := two_mul_descFactorial_match_ge m (k' + 1) hk3 hm
              rw [show m + (k' + 1) - 2 = n' - 1 by omega, show k' + 1 - 1 = k' by omega] at hdm
              simp only [hq] at *
              omega

/-- **Main edge-profile lower bound** for `k ≥ 2`, `m = n - k ≥ 1`, `0 ≤ h ≤ m`. -/
theorem edge_profile_lower_bound {n k h : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ n - k) (hh : h ≤ n - k)
    (S : Finset (ArrVertex n k)) (hlo : h + 1 ≤ S.card)
    (hhalf : 2 * S.card ≤ Fintype.card (ArrVertex n k)) :
    (h + 1) * (k * (n - k) - h) ≤ (edgeBdry S).card := by
  by_cases hsm : S.card ≤ n - k + 1
  · exact edgeBdry_ge_small hk hh S hlo hsm
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    have hsub : k + m - k = m := by omega
    rw [hsub] at hm hh hsm ⊢
    have hge := edgeBdry_ge_half k m hk hm S (by omega) hhalf
    have hmono : (h + 1) * (k * m - h) ≤ (m + 1) * ((k - 1) * m) := by
      rcases Nat.eq_or_lt_of_le hh with rfl | hlt
      · have : k * h - h = (k - 1) * h := by rw [Nat.sub_mul, Nat.one_mul]
        rw [this]
      · have h2m : 2 * m ≤ k * m := Nat.mul_le_mul_right _ hk
        have hhkm : h ≤ k * m := by omega
        have hk1 : 1 ≤ k := by omega
        have hprod : (0 : ℤ) ≤ ((m : ℤ) - h) * ((k : ℤ) * m - m - h - 1) := by
          apply mul_nonneg
          · omega
          · have : ((m + h + 1 : ℕ) : ℤ) ≤ ((k * m : ℕ) : ℤ) := by
              exact_mod_cast (show m + h + 1 ≤ k * m by omega)
            push_cast at this
            linarith
        zify [hk1, hhkm]
        nlinarith [hprod]
    exact hmono.trans hge

end InductiveStep

end Arrangement.EdgeConnectivity
