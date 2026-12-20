import Arrangement.EdgeNextWindow

/-!
# The next window: small slices, the base `A(4,3)`, and the assembled bound
-/

set_option autoImplicit false

namespace Arrangement.EdgeConnectivity

open Finset

/-! ## Base case `A(4,3)`: four hexagons -/

/-- Two words of `A(3,2)` avoiding the letter `u` are not adjacent. -/
private lemma not_adj_avoid (u : Fin 3) (x y : ArrVertex 3 2)
    (hx : ∀ r, x.val r ≠ u) (hy : ∀ r, y.val r ≠ u) : ¬ arr_adjacent x y := by
  intro h
  obtain ⟨p, hp⟩ := card_eq_one.mp h
  have hmem : p ∈ univ.filter fun r => x.val r ≠ y.val r := by rw [hp]; exact mem_singleton_self _
  have hne : x.val p ≠ y.val p := (mem_filter.mp hmem).2
  have key : ∀ a b c d : Fin 3, ∀ u : Fin 3, a ≠ u → b ≠ u → c ≠ u → d ≠ u →
      a ≠ b → c ≠ d → a ≠ c → b = d → False := by decide
  have hxi : x.val 0 ≠ x.val 1 := fun e => absurd (x.property e) (by decide)
  have hyi : y.val 0 ≠ y.val 1 := fun e => absurd (y.property e) (by decide)
  have hrest := agree_of_adj_of_ne h hne
  have hp2 : p = 0 ∨ p = 1 := (by decide : ∀ p : Fin 2, p = 0 ∨ p = 1) p
  rcases hp2 with rfl | rfl
  · exact key _ _ _ _ u (hx 0) (hx 1) (hy 0) (hy 1) hxi hyi hne (hrest 1 (by decide))
  · exact key _ _ _ _ u (hx 1) (hx 0) (hy 1) (hy 0) hxi.symm hyi.symm hne (hrest 0 (by decide))

lemma next_window_four_three (S : Finset (ArrVertex 4 3)) (hlo : 3 ≤ S.card)
    (hhalf : S.card ≤ 12) : 5 ≤ (edgeBdry S).card := by
  classical
  have hV : Fintype.card (ArrVertex 3 2) = 6 := by rw [card_arrVertex]; rfl
  set q : Fin 4 → ℕ := fun s => (sliceAt0 (n' := 3) (k' := 2) S s).card with hq
  have hsum : q 0 + q 1 + q 2 + q 3 = S.card := by
    rw [← card_sliceAt0_sum (n' := 3) (k' := 2) S, Fin.sum_univ_four]
  have hq6 : ∀ s, q s ≤ 6 := fun s => hV ▸ card_le_univ _
  have hin : (inSliceBdry (n' := 3) (k' := 2) S).card =
      ∑ s : Fin 4, (edgeBdry (sliceAt0 (n' := 3) (k' := 2) S s)).card := card_edgeBdry_in _
  have hsplit := card_edgeBdry_eq_in_add_cross (n' := 3) (k' := 2) S
  -- A proper nonempty slice has at least two boundary edges.
  have part : ∀ s, 0 < q s → q s < 6 →
      2 ≤ (edgeBdry (sliceAt0 (n' := 3) (k' := 2) S s)).card := by
    intro s h0 h6
    set T := sliceAt0 (n' := 3) (k' := 2) S s with hT
    have hqT : q s = T.card := rfl
    have one : ∀ U : Finset (ArrVertex 3 2), U.card = 1 → 2 ≤ (edgeBdry U).card := by
      intro U hU
      have h := edgeBdry_ge_simple U
      rw [hU] at h
      omega
    have mid : ∀ U : Finset (ArrVertex 3 2), 2 ≤ U.card → U.card ≤ 3 →
        2 ≤ (edgeBdry U).card := by
      intro U h2 h3
      exact edgeBdry_two_ge 1 le_rfl U h2 (by change 2 * U.card ≤ Fintype.card (ArrVertex 3 2); omega)
    have hc : (univ \ T).card = 6 - T.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hV]
    rcases (show T.card = 1 ∨ (2 ≤ T.card ∧ T.card ≤ 3) ∨ (2 ≤ 6 - T.card ∧ 6 - T.card ≤ 3) ∨
        6 - T.card = 1 by omega) with h | ⟨h, h'⟩ | ⟨h, h'⟩ | h
    · exact one T h
    · exact mid T h h'
    · rw [← card_edgeBdry_compl]; exact mid _ (by omega) (by omega)
    · rw [← card_edgeBdry_compl]; exact one _ (by omega)
  have hsumin : ∑ s : Fin 4, (if 0 < q s ∧ q s < 6 then 2 else 0) ≤
      (inSliceBdry (n' := 3) (k' := 2) S).card := by
    rw [hin]
    refine sum_le_sum (fun s _ => ?_)
    split
    · rename_i h; exact part s h.1 h.2
    · exact Nat.zero_le _
  rw [Fin.sum_univ_four] at hsumin
  -- Matching between a full or partial slice and another slice.
  -- Cross edges forced by full slices facing empty ones.
  have full : ∀ s t : Fin 4, s ≠ t → q s = 6 → q t = 0 →
      2 ≤ (crossPair (n' := 3) (k' := 2) S s t).card := by
    intro s t hst hs ht
    have h := crossPair_matching_ge (n' := 3) (k' := 2) (by omega) S hst
    have e : (3 - 1).descFactorial 2 = 2 := rfl
    rw [e, hV] at h
    change 2 ≤ _ + (6 - q s) + q t at h
    omega
  have cross : ∀ P : Finset (Fin 4 × Fin 4), (∀ x ∈ P, x.1 ≠ x.2) →
      ∑ x ∈ P, (crossPair (n' := 3) (k' := 2) S x.1 x.2).card ≤
        (crossSliceBdry (n' := 3) (k' := 2) S).card := by
    intro P hP
    rw [← card_biUnion]
    · refine card_le_card (fun uv huv => ?_)
      obtain ⟨x, hx, h⟩ := mem_biUnion.mp huv
      obtain ⟨he, h1, h2⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨he, by rw [h1, h2]; exact hP x hx⟩
    · intro x _ y _ hxy
      refine disjoint_left.mpr (fun uv hx hy => hxy ?_)
      obtain ⟨_, x1, x2⟩ := mem_filter.mp hx
      obtain ⟨_, y1, y2⟩ := mem_filter.mp hy
      exact Prod.ext (x1.symm.trans y1) (x2.symm.trans y2)
  have dist : ∀ s : Fin 4, q s ≤ (crossSliceBdry (n' := 3) (k' := 2) S).card +
      ∑ t ∈ univ.erase s, q t := by
    intro s
    have h := distinguished_slice_cross (n' := 3) (k' := 2) (by omega) S s
    simpa [hq] using h
  have dist' : ∀ s : Fin 4, 2 * q s ≤ (crossSliceBdry (n' := 3) (k' := 2) S).card + S.card := by
    intro s
    have h1 := dist s
    have h2 := add_sum_erase univ q (mem_univ s)
    have h3 : ∑ t, q t = S.card := card_sliceAt0_sum S
    omega
  -- The hard case: two partial slices, two empty ones, total at least three.
  have two : ∀ s t : Fin 4, s ≠ t → q s + q t = S.card → 0 < q s → q s < 6 → 0 < q t →
      q t < 6 → (crossSliceBdry (n' := 3) (k' := 2) S).card = 0 → 5 ≤ (edgeBdry S).card := by
    intro s t hst hR hs0 hs6 ht0 ht6 hc0
    have d1 := dist' s
    have d2 := dist' t
    have heq : q s = q t := by omega
    have hsm : ∀ a b : Fin 4, a ≠ b → q a + q b = S.card →
        ∃ u : Fin 3, ∀ x ∈ sliceAt0 (n' := 3) (k' := 2) S a, ∀ r, x.val r ≠ u := by
      intro a b hab hR'
      obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hab.symm
      refine ⟨u, fun x hx r hr => ?_⟩
      -- A word using `b` in slice `a` has its cross neighbor in a third, empty slice.
      set w := liftSlice a x with hw
      have hwS : w ∈ S := (mem_filter.mp hx).2
      have hwb : w.val r.succ = b := by
        show a.succAbove (x.val r) = b
        rw [hr, hu]
      obtain ⟨c, hc⟩ : ∃ c : Fin 4, ∀ i, w.val i ≠ c := by
        by_contra h
        push Not at h
        exact absurd (Fintype.card_le_of_surjective w.val h) (by simp)
      let z : ArrVertex 4 3 := ⟨Fin.cons c (fun i => w.val i.succ),
        Fin.cons_injective_iff.mpr ⟨fun ⟨i, h⟩ => hc i.succ h,
          w.property.comp (Fin.succ_injective _)⟩⟩
      have hw0 : w.val 0 = a := rfl
      have hca : c ≠ a := fun h => hc 0 (hw0.trans h.symm)
      have hcb : c ≠ b := fun h => hc r.succ (hwb.trans h.symm)
      have hadj : arr_adjacent w z := by
        refine adj_of_single_diff 0 (by rw [hw0]; exact hca.symm) (fun i hi => ?_)
        obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
        rfl
      have hzS : z ∈ S := by
        by_contra hz
        have : (w, z) ∈ crossSliceBdry (n' := 3) (k' := 2) S := by
          refine mem_filter.mpr ⟨?_, by rw [hw0]; exact hca.symm⟩
          simp only [edgeBdry, mem_filter, mem_product, mem_sdiff, mem_univ, true_and]
          exact ⟨⟨hwS, hz⟩, hadj⟩
        rw [card_eq_zero.mp hc0] at this
        exact notMem_empty _ this
      have hcpos : 0 < q c := by
        have : z ∈ S.filter fun y => y.val 0 = c := mem_filter.mpr ⟨hzS, rfl⟩
        have h := card_pos.mpr ⟨_, this⟩
        rwa [card_filter_zero] at h
      have h3 : q a + q b + q c ≤ ∑ t, q t := by
        have h := sum_le_sum_of_subset (f := q) (subset_univ ({a, b, c} : Finset (Fin 4)))
        rw [sum_insert (by simp [hab, hca.symm]), sum_insert (by simp [hcb.symm]),
          sum_singleton] at h
        omega
      have h4 : ∑ t, q t = S.card := card_sliceAt0_sum S
      omega
    have indep : ∀ a b : Fin 4, a ≠ b → q a + q b = S.card →
        q a * 2 ≤ (edgeBdry (sliceAt0 (n' := 3) (k' := 2) S a)).card := by
      intro a b hab hR'
      obtain ⟨u, hu⟩ := hsm a b hab hR'
      set T := sliceAt0 (n' := 3) (k' := 2) S a with hT
      have hsub : T.biUnion (fun x => (nbrs x).image (Prod.mk x)) ⊆ edgeBdry T := by
        intro uv huv
        obtain ⟨x, hx, h⟩ := mem_biUnion.mp huv
        obtain ⟨y, hy, rfl⟩ := mem_image.mp h
        have ha : arr_adjacent x y := (mem_filter.mp hy).2
        simp only [edgeBdry, mem_filter, mem_product, mem_sdiff, mem_univ, true_and]
        exact ⟨⟨hx, fun hyT => not_adj_avoid u x y (hu x hx) (hu y hyT) ha⟩, ha⟩
      refine le_trans (le_of_eq ?_) (card_le_card hsub)
      rw [card_biUnion]
      · rw [sum_congr rfl (g := fun _ => 2), sum_const, smul_eq_mul]
        intro x _
        rw [card_image_of_injective _ (Prod.mk_right_injective x), card_nbrs]
      · intro x _ y _ hxy
        refine disjoint_left.mpr (fun z hx hy => hxy ?_)
        obtain ⟨_, _, rfl⟩ := mem_image.mp hx
        obtain ⟨_, _, h⟩ := mem_image.mp hy
        exact (Prod.mk.inj h).1.symm
    have i1 := indep s t hst hR
    have i2 := indep t s hst.symm (by omega)
    have h := sum_le_sum_of_subset (f := fun s => (edgeBdry (sliceAt0 (n' := 3) (k' := 2) S s)).card)
      (subset_univ ({s, t} : Finset (Fin 4)))
    rw [sum_pair hst, ← hin] at h
    have e := card_edgeBdry_eq_in_add_cross (n' := 3) (k' := 2) S
    omega
  set F := univ.filter fun s => q s = 6 with hF
  set E := univ.filter fun s => q s = 0 with hE
  set P := univ.filter fun s => 0 < q s ∧ q s < 6 with hP
  have memF : ∀ s, s ∈ F ↔ q s = 6 := fun s => by simp [hF]
  have memE : ∀ s, s ∈ E ↔ q s = 0 := fun s => by simp [hE]
  have memP : ∀ s, s ∈ P ↔ 0 < q s ∧ q s < 6 := fun s => by simp [hP]
  have dFP : Disjoint F P := disjoint_left.mpr fun s h1 h2 => by
    rw [memF] at h1; rw [memP] at h2; omega
  have dFE : Disjoint F E := disjoint_left.mpr fun s h1 h2 => by
    rw [memF] at h1; rw [memE] at h2; omega
  have dPE : Disjoint P E := disjoint_left.mpr fun s h1 h2 => by
    rw [memP] at h1; rw [memE] at h2; omega
  have hcount : F.card + P.card + E.card = 4 := by
    have hu : F ∪ P ∪ E = univ := by
      ext s
      have := hq6 s
      simp only [mem_union, memF, memP, memE, mem_univ, iff_true]
      omega
    rw [← card_union_of_disjoint dFP,
      ← card_union_of_disjoint (disjoint_union_left.mpr ⟨dFE, dPE⟩), hu, card_univ,
      Fintype.card_fin]
  have hRtot : ∑ s ∈ F, q s + ∑ s ∈ P, q s = S.card := by
    have h3 : ∑ t, q t = S.card := card_sliceAt0_sum S
    rw [← h3, ← sum_union dFP]
    exact sum_subset (subset_univ _) (fun s _ hs => by
      have := hq6 s
      rw [mem_union, memF, memP] at hs; omega)
  have hFsum : ∑ s ∈ F, q s = 6 * F.card := by
    rw [sum_congr rfl (g := fun _ => 6) (fun s hs => (memF s).mp hs), sum_const, smul_eq_mul,
      Nat.mul_comm]
  have hPsum : P.card ≤ ∑ s ∈ P, q s := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun s hs => ((memP s).mp hs).1
  have hinP : 2 * P.card ≤ (inSliceBdry (n' := 3) (k' := 2) S).card := by
    rw [hin, Nat.mul_comm, ← smul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum fun s hs => ?_) (sum_le_sum_of_subset (subset_univ P))
    exact part s ((memP s).mp hs).1 ((memP s).mp hs).2
  have hcrFE : 2 * (F.card * E.card) ≤ (crossSliceBdry (n' := 3) (k' := 2) S).card := by
    have hne : ∀ x ∈ F ×ˢ E, x.1 ≠ x.2 := fun x hx h =>
      disjoint_left.mp dFE (mem_product.mp hx).1 (h ▸ (mem_product.mp hx).2)
    refine le_trans ?_ (cross (F ×ˢ E) hne)
    rw [← card_product, Nat.mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    exact full _ _ (hne x hx) ((memF _).mp (mem_product.mp hx).1)
      ((memE _).mp (mem_product.mp hx).2)
  have hF1 : F.card ≤ 2 := by omega
  rcases (show 3 ≤ P.card ∨ P.card = 0 ∨ P.card = 1 ∨ P.card = 2 by omega) with h | h | h | h
  · omega
  · have : F.card = 1 ∨ F.card = 2 := by
      rw [card_eq_zero.mp h, sum_empty, hFsum] at hRtot
      omega
    rcases this with hf | hf
    · have he : E.card = 3 := by omega
      rw [hf, he] at hcrFE; omega
    · have he : E.card = 2 := by omega
      rw [hf, he] at hcrFE; omega
  · have : F.card = 0 ∨ F.card = 1 := by
      have : F.card ≠ 2 := fun hf => by omega
      omega
    rcases this with hf | hf
    · obtain ⟨s, hs⟩ := card_eq_one.mp h
      have hqs : q s = S.card := by
        rw [card_eq_zero.mp hf, hs, sum_empty, sum_singleton, zero_add] at hRtot
        exact hRtot
      have := dist' s
      omega
    · have he : E.card = 2 := by omega
      rw [hf, he] at hcrFE; omega
  · have : F.card = 0 ∨ F.card = 1 := by
      have : F.card ≠ 2 := fun hf => by omega
      omega
    rcases this with hf | hf
    · obtain ⟨s, t, hst, hs⟩ := card_eq_two.mp h
      have hsP := (memP s).mp (hs ▸ mem_insert_self _ _)
      have htP := (memP t).mp (hs ▸ mem_insert_of_mem (mem_singleton_self _))
      have hR : q s + q t = S.card := by
        rw [card_eq_zero.mp hf, hs, sum_empty, sum_pair hst, zero_add] at hRtot
        exact hRtot
      rcases Nat.eq_zero_or_pos (crossSliceBdry (n' := 3) (k' := 2) S).card with h0 | h0
      · exact two s t hst hR hsP.1 hsP.2 htP.1 htP.2 h0
      · omega
    · have he : E.card = 1 := by omega
      rw [hf, he] at hcrFE; omega

end Arrangement.EdgeConnectivity
