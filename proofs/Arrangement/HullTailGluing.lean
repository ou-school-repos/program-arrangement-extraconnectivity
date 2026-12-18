import Arrangement.HullSymbolDisjoint

/-!
# `(k−2)`-tail gluing strict collision gain (`k ≥ 3`)

Two components whose used alphabets intersect in at most `k-2` symbols have
disjoint `(k-1)`-roots, so their defects add.  If in addition they have two
vertices agreeing off a pair of coordinates and use exactly the shared
symbols there, their union has two new common coordinate-boundary vertices,
giving a strict `+2` collision gain over the sum of the component collision
counts.
-/

namespace Arrangement

open Finset

variable {n k : ℕ}

private lemma drop_eq_shared_symbols_card (_hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    {v1 v2 : ArrVertex n k} (hv1 : v1 ∈ V1) (hv2 : v2 ∈ V2)
    {p : Fin k} (hdrop : drop_pos v1 p = drop_pos v2 p) :
    k - 1 ≤ (usedSymbols V1 ∩ usedSymbols V2).card := by
  classical
  let g : {r : Fin k // r ≠ p} → Fin n := fun r => v1.1 r.1
  have hg : Function.Injective g := by
    intro a b hab
    exact Subtype.ext (v1.2 hab)
  have hsub : (Finset.univ.image g) ⊆ usedSymbols V1 ∩ usedSymbols V2 := by
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨r, -, rfl⟩ := ha
    apply Finset.mem_inter.mpr
    constructor
    · rw [mem_usedSymbols]
      exact ⟨v1, hv1, r.1, rfl⟩
    · have heq : v2.1 r.1 = v1.1 r.1 := by
        have := congrFun hdrop r
        simpa [drop_pos] using this.symm
      dsimp [g]
      rw [← heq, mem_usedSymbols]
      exact ⟨v2, hv2, r.1, rfl⟩
  calc
    k - 1 = (Finset.univ : Finset {r : Fin k // r ≠ p}).card := by
      rw [Finset.card_univ]
      have hc := Fintype.card_subtype_compl (fun r : Fin k => r = p)
      rw [hc, Fintype.card_fin]
      have h1 : Fintype.card {r : Fin k // r = p} = 1 := by
        rw [Fintype.card_subtype_eq]
      rw [h1]
    _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg).symm
    _ ≤ (usedSymbols V1 ∩ usedSymbols V2).card := Finset.card_le_card hsub

private lemma root_images_disjoint_of_inter_le (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hinter : (usedSymbols V1 ∩ usedSymbols V2).card ≤ k - 2) (p : Fin k) :
    Disjoint (V1.image (fun v => drop_pos v p))
      (V2.image (fun v => drop_pos v p)) := by
  classical
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp hr1
  obtain ⟨v2, hv2, h2⟩ := Finset.mem_image.mp hr2
  have hdrop : drop_pos v1 p = drop_pos v2 p := h2.symm
  have hge := drop_eq_shared_symbols_card hk hv1 hv2 hdrop
  have hge' : k - 1 ≤ (usedSymbols V2 ∩ usedSymbols V1).card := by
    simpa [Finset.inter_comm] using hge
  omega

private lemma sum_unique_roots_union_eq_of_inter_le (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hinter : (usedSymbols V1 ∩ usedSymbols V2).card ≤ k - 2) :
    sum_unique_roots (V1 ∪ V2) =
      sum_unique_roots V1 + sum_unique_roots V2 := by
  classical
  have hsum : ∀ V : Finset (ArrVertex n k),
      sum_unique_roots V = ∑ p : Fin k, unique_roots p V := by
    intro V
    simp [sum_unique_roots, Finset.sum]
  rw [hsum, hsum, hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold unique_roots
  rw [Finset.image_union, Finset.card_union_of_disjoint]
  exact root_images_disjoint_of_inter_le hk hinter p

private lemma coord_boundary_union_eq_of_inter_le (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hinter : (usedSymbols V1 ∩ usedSymbols V2).card ≤ k - 2) (p : Fin k) :
    coord_boundary (V1 ∪ V2) p =
      coord_boundary V1 p ∪ coord_boundary V2 p := by
  classical
  ext w
  simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨hwU, v, hvU, hdrop⟩
    have hw1 : w ∉ V1 := fun h => hwU (Or.inl h)
    have hw2 : w ∉ V2 := fun h => hwU (Or.inr h)
    rcases hvU with hv1 | hv2
    · exact Or.inl ⟨hw1, v, hv1, hdrop⟩
    · exact Or.inr ⟨hw2, v, hv2, hdrop⟩
  · rintro (⟨hw1, v1, hv1, hdrop1⟩ | ⟨hw2, v2, hv2, hdrop2⟩)
    · have hw2 : w ∉ V2 := by
        intro hwv2
        have hge := drop_eq_shared_symbols_card hk hv1 hwv2 hdrop1.symm
        have hge' : k - 1 ≤ (usedSymbols V1 ∩ usedSymbols V2).card := by
          simpa [Finset.inter_comm] using hge
        omega
      refine ⟨?_, v1, Or.inl hv1, hdrop1⟩
      intro h
      rcases h with h1 | h2
      · exact hw1 h1
      · exact hw2 h2
    · have hw1 : w ∉ V1 := by
        intro hwv1
        have hge := drop_eq_shared_symbols_card hk hv2 hwv1 hdrop2.symm
        have hge' : k - 1 ≤ (usedSymbols V1 ∩ usedSymbols V2).card := by
          simpa [Finset.inter_comm] using hge
        omega
      refine ⟨?_, v2, Or.inr hv2, hdrop2⟩
      intro h
      rcases h with h1 | h2
      · exact hw1 h1
      · exact hw2 h2

private lemma same_coord_boundary_disjoint_of_inter_le (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hinter : (usedSymbols V1 ∩ usedSymbols V2).card ≤ k - 2) (p : Fin k) :
    Disjoint (coord_boundary V1 p) (coord_boundary V2 p) := by
  classical
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
  obtain ⟨-, v1, hv1, h1⟩ := hw1
  obtain ⟨-, v2, hv2, h2⟩ := hw2
  have hdrop : drop_pos v1 p = drop_pos v2 p := h1.symm.trans h2
  have hge := drop_eq_shared_symbols_card hk hv1 hv2 hdrop
  have hge' : k - 1 ≤ (usedSymbols V2 ∩ usedSymbols V1).card := by
    simpa [Finset.inter_comm] using hge
  omega

private lemma total_coord_edges_union_eq_of_inter_le (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hinter : (usedSymbols V1 ∩ usedSymbols V2).card ≤ k - 2) :
    total_coord_edges (V1 ∪ V2) =
      total_coord_edges V1 + total_coord_edges V2 := by
  classical
  unfold total_coord_edges
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [coord_boundary_union_eq_of_inter_le hk hinter p,
    Finset.card_union_of_disjoint (same_coord_boundary_disjoint_of_inter_le hk hinter p)]

private lemma mult_union_eq_of_inter_le (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hinter : (usedSymbols V1 ∩ usedSymbols V2).card ≤ k - 2) (w : ArrVertex n k) :
    mult (V1 ∪ V2) w = mult V1 w + mult V2 w := by
  classical
  unfold mult
  have hset : (Finset.univ.filter
      (fun p => w ∈ coord_boundary (V1 ∪ V2) p)) =
      (Finset.univ.filter (fun p => w ∈ coord_boundary V1 p)) ∪
        (Finset.univ.filter (fun p => w ∈ coord_boundary V2 p)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      coord_boundary_union_eq_of_inter_le hk hinter p]
  rw [hset, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
  exact (Finset.disjoint_left.mp
    (same_coord_boundary_disjoint_of_inter_le hk hinter p)) hp1 hp2

end Arrangement

namespace TailGlueAux

open Finset Arrangement

variable {n k : ℕ}

/-- The union of all coordinate boundaries of `V`. -/
def boundarySet (V : Finset (ArrVertex n k)) : Finset (ArrVertex n k) :=
  (Finset.univ : Finset (Fin k)).biUnion (fun p => coord_boundary V p)

private lemma boundarySet_union_eq (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hinter : (usedSymbols V1 ∩ usedSymbols V2).card ≤ k - 2) :
    boundarySet (V1 ∪ V2) = boundarySet V1 ∪ boundarySet V2 := by
  classical
  ext w
  simp only [boundarySet, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union, coord_boundary_union_eq_of_inter_le hk hinter]
  constructor
  · rintro ⟨p, hp⟩
    rcases hp with h | h
    · exact Or.inl ⟨p, h⟩
    · exact Or.inr ⟨p, h⟩
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
    · exact ⟨p, Or.inl hp⟩
    · exact ⟨p, Or.inr hp⟩

private lemma cross_collisions_union_eq_of_inter_le (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hinter : (usedSymbols V1 ∩ usedSymbols V2).card ≤ k - 2) :
    cross_collisions (V1 ∪ V2) =
      cross_collisions V1 + cross_collisions V2 +
        (boundarySet V1 ∩ boundarySet V2).card := by
  classical
  have hext1 : external_neighbors V1 = (boundarySet V1).card :=
    external_neighbors_eq_coord_union V1
  have hext2 : external_neighbors V2 = (boundarySet V2).card :=
    external_neighbors_eq_coord_union V2
  have hextU : external_neighbors (V1 ∪ V2) =
      (boundarySet (V1 ∪ V2)).card := external_neighbors_eq_coord_union (V1 ∪ V2)
  have hB := boundarySet_union_eq hk hinter
  have hcard := Finset.card_union_add_card_inter (boundarySet V1) (boundarySet V2)
  have htot := total_coord_edges_union_eq_of_inter_le hk hinter
  have hle1 := external_neighbors_le_total_coord V1
  have hle2 := external_neighbors_le_total_coord V2
  have hleU := external_neighbors_le_total_coord (V1 ∪ V2)
  have hx1 : external_neighbors V1 + cross_collisions V1 = total_coord_edges V1 := by
    unfold cross_collisions
    omega
  have hx2 : external_neighbors V2 + cross_collisions V2 = total_coord_edges V2 := by
    unfold cross_collisions
    omega
  have hxU : external_neighbors (V1 ∪ V2) + cross_collisions (V1 ∪ V2) =
      total_coord_edges (V1 ∪ V2) := by
    unfold cross_collisions
    omega
  rw [hext1] at hx1
  rw [hext2] at hx2
  rw [hextU, hB] at hxU
  rw [htot] at hxU
  omega

/-- Two distinct common boundary vertices add at least `2` to cross-collisions. -/
theorem cross_collisions_union_ge_add_two (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hinter : (usedSymbols V1 ∩ usedSymbols V2).card ≤ k - 2)
    {w1 w2 : ArrVertex n k} (hw1 : w1 ∈ boundarySet V1 ∩ boundarySet V2)
    (hw2 : w2 ∈ boundarySet V1 ∩ boundarySet V2) (hne : w1 ≠ w2) :
    cross_collisions V1 + cross_collisions V2 + 2 ≤
      cross_collisions (V1 ∪ V2) := by
  have hform := cross_collisions_union_eq_of_inter_le hk hinter
  have hcard : 2 ≤ (boundarySet V1 ∩ boundarySet V2).card := by
    have hsub : ({w1, w2} : Finset (ArrVertex n k)) ⊆
        boundarySet V1 ∩ boundarySet V2 := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hw1
      · exact hw2
    have h2 : ({w1, w2} : Finset (ArrVertex n k)).card = 2 :=
      Finset.card_pair hne
    have hc := Finset.card_le_card hsub
    omega
  omega

end TailGlueAux

namespace ArrangementTailGlue

open Finset Arrangement

variable {k : ℕ}

private lemma shared_card (_hk : 3 ≤ k) (p0 p1 : Fin k) (hp01 : p0 ≠ p1) :
    ((Finset.univ : Finset (Fin k)) \ ({p0, p1} : Finset (Fin k))).card = k - 2 := by
  classical
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hp01]

end ArrangementTailGlue

namespace ArrangementTailGlue

open Finset Arrangement

variable {k : ℕ}

/-- Key construction: given `W₁ ⊆ A(k r₁, k)` and `W₂ ⊆ A(k r₂, k)`, relabel
`W₂` into a larger alphabet so that a chosen vertex of `W₂` agrees with a
chosen vertex of `W₁` in `k-2` coordinates and all other symbols are fresh. -/
theorem tail_gluing_sets (hk : 3 ≤ k) {r1 r2 : ℕ} (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2)
    (W1 : Finset (ArrVertex (k * r1) k)) (hW1c : W1.card = r1)
    (W2 : Finset (ArrVertex (k * r2) k)) (hW2c : W2.card = r2) :
    ∃ (V1 V2 : Finset (ArrVertex (k * (r1 + r2)) k))
      (w1 w2 : ArrVertex (k * (r1 + r2)) k),
      V1.card = r1 ∧ V2.card = r2 ∧
      sum_unique_roots V1 = sum_unique_roots W1 ∧
      sum_unique_roots V2 = sum_unique_roots W2 ∧
      cross_collisions V1 = cross_collisions W1 ∧
      cross_collisions V2 = cross_collisions W2 ∧
      (usedSymbols V1 ∩ usedSymbols V2).card ≤ k - 2 ∧
      w1 ∈ TailGlueAux.boundarySet V1 ∩ TailGlueAux.boundarySet V2 ∧
      w2 ∈ TailGlueAux.boundarySet V1 ∩ TailGlueAux.boundarySet V2 ∧
      w1 ≠ w2 := by
  classical
  let N := k * (r1 + r2)
  have hsumr : 0 < r1 + r2 := by omega
  have hkN : k ≤ N := by
    dsimp [N]
    exact Nat.le_mul_of_pos_right k hsumr
  have hle1 : k * r1 ≤ N := by
    dsimp [N]
    exact Nat.mul_le_mul_left k (by omega)
  have hle2 : k * r2 ≤ N := by
    dsimp [N]
    exact Nat.mul_le_mul_left k (by omega)
  have hW1ne : W1.Nonempty := Finset.card_pos.mp (by omega)
  have hW2ne : W2.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v1, hv1⟩ := hW1ne
  obtain ⟨v2, hv2⟩ := hW2ne
  let p0 : Fin k := ⟨0, by omega⟩
  let p1 : Fin k := ⟨1, by omega⟩
  have hp01 : p0 ≠ p1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [p0, p1] at hv
  let shared : Finset (Fin k) := (Finset.univ : Finset (Fin k)) \ {p0, p1}
  have hshared_card : shared.card = k - 2 :=
    shared_card hk p0 p1 hp01
  let V1 : Finset (ArrVertex N k) :=
    W1.image (embedVertex (k := k) hle1)
  let v1' : ArrVertex N k := embedVertex (k := k) hle1 v1
  have hv1' : v1' ∈ V1 := by
    dsimp only [V1]
    exact Finset.mem_image.mpr ⟨v1, hv1, rfl⟩
  have hV1card : V1.card = r1 := by
    dsimp only [V1]
    rw [Finset.card_image_of_injective _ (embedVertex_injective (k := k) hle1), hW1c]
  have hV1roots : sum_unique_roots V1 = sum_unique_roots W1 := by
    dsimp only [V1]
    exact sum_unique_roots_embed hle1 W1
  have hV1X : cross_collisions V1 = cross_collisions W1 := by
    dsimp only [V1]
    exact cross_collisions_embed hle1 W1
  let U1 : Finset (Fin N) := usedSymbols V1
  let U2 : Finset (Fin (k * r2)) := usedSymbols W2
  have hU1card : U1.card ≤ k * r1 := by
    have h := usedSymbols_card_le V1
    rw [hV1card] at h
    simpa [Nat.mul_comm] using h
  have hU2card : U2.card ≤ k * r2 := by
    have h := usedSymbols_card_le W2
    rw [hW2c] at h
    simpa [Nat.mul_comm] using h
  let SharedSym2 : Fin (k * r2) → Prop := fun a => ∃ r ∈ shared, v2.1 r = a
  let src : Finset (Fin (k * r2)) := U2.filter (fun a => ¬ SharedSym2 a)
  have hsrccard : src.card ≤ k * r2 := by
    calc
      src.card ≤ U2.card := Finset.card_filter_le _ _
      _ ≤ k * r2 := hU2card
  let fresh : Finset (Fin N) := (Finset.univ : Finset (Fin N)) \ U1
  have hNsplit : N = k * r1 + k * r2 := by
    dsimp [N]
    rw [Nat.mul_add]
  have hfreshcard : k * r2 ≤ fresh.card := by
    dsimp only [fresh]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin]
    omega
  have hsrcfresh : src.card ≤ fresh.card := hsrccard.trans hfreshcard
  let eSrc : src ≃ Fin src.card := Finset.equivFinOfCardEq rfl
  let eFresh : fresh ≃ Fin fresh.card := Finset.equivFinOfCardEq rfl
  let fSrcVal : src → Fin N := fun a =>
    (eFresh.symm (Fin.castLE hsrcfresh (eSrc a))).1
  have hfSrcVal_inj : Function.Injective fSrcVal := by
    intro a b hab
    have hsub : eFresh.symm (Fin.castLE hsrcfresh (eSrc a)) =
        eFresh.symm (Fin.castLE hsrcfresh (eSrc b)) := by
      apply Subtype.ext
      exact hab
    have hfin := eFresh.symm.injective hsub
    have hfin2 := Fin.castLE_injective hsrcfresh hfin
    exact eSrc.injective hfin2
  have hfSrc_mem : ∀ a : src, fSrcVal a ∈ fresh := by
    intro a
    exact (eFresh.symm (Fin.castLE hsrcfresh (eSrc a))).2
  let zN : Fin N := ⟨0, by omega⟩
  let f : Fin (k * r2) → Fin N := fun a =>
    if h : SharedSym2 a then
      Fin.castLE hle1 (v1.1 (Classical.choose h))
    else if hU : a ∈ U2 then
      fSrcVal ⟨a, Finset.mem_filter.mpr ⟨hU, h⟩⟩
    else zN
  have hf_shared : ∀ r ∈ shared,
      f (v2.1 r) = Fin.castLE hle1 (v1.1 r) := by
    intro r hr
    have hs : SharedSym2 (v2.1 r) := ⟨r, hr, rfl⟩
    have hfa : f (v2.1 r) = Fin.castLE hle1 (v1.1 (Classical.choose hs)) := by
      simp only [f, dite_eq_left hs]
    rw [hfa]
    have hcho : Classical.choose hs = r := by
      have hc := (Classical.choose_spec hs).2
      exact v2.2 hc
    rw [hcho]
  have hf_nonshared : ∀ a ∈ U2, ¬ SharedSym2 a → f a ∈ fresh := by
    intro a haU hns
    have hfa : f a = fSrcVal ⟨a, Finset.mem_filter.mpr ⟨haU, hns⟩⟩ := by
      simp only [f, dite_eq_right hns, dite_eq_left haU]
    rw [hfa]
    exact hfSrc_mem _
  have hfU2 : Set.InjOn f (U2 : Set (Fin (k * r2))) := by
    intro a ha b hb hab
    have haU : a ∈ U2 := by simpa using ha
    have hbU : b ∈ U2 := by simpa using hb
    by_cases hsa : SharedSym2 a
    · by_cases hsb : SharedSym2 b
      · have hfa : f a = Fin.castLE hle1 (v1.1 (Classical.choose hsa)) := by
          simp only [f, dite_eq_left hsa]
        have hfb : f b = Fin.castLE hle1 (v1.1 (Classical.choose hsb)) := by
          simp only [f, dite_eq_left hsb]
        rw [hfa, hfb] at hab
        have hv := Fin.castLE_injective hle1 hab
        have hr := v1.2 hv
        have hva := (Classical.choose_spec hsa).2
        have hvb := (Classical.choose_spec hsb).2
        calc
          a = v2.1 (Classical.choose hsa) := hva.symm
          _ = v2.1 (Classical.choose hsb) := by rw [hr]
          _ = b := hvb
      · have hfa_mem : f a ∈ U1 := by
          have hfa : f a = Fin.castLE hle1 (v1.1 (Classical.choose hsa)) := by
            simp only [f, dite_eq_left hsa]
          rw [hfa, mem_usedSymbols]
          refine ⟨v1', hv1', Classical.choose hsa, ?_⟩
          rfl
        have hfb_fresh := hf_nonshared b hbU hsb
        have hfb_not : f b ∉ U1 := by
          have h' : f b ∈ (Finset.univ : Finset (Fin N)) \ U1 := by
            simpa only [fresh] using hfb_fresh
          exact (Finset.mem_sdiff.mp h').2
        rw [hab] at hfa_mem
        exact absurd hfa_mem hfb_not
    · by_cases hsb : SharedSym2 b
      · have hfb_mem : f b ∈ U1 := by
          have hfb : f b = Fin.castLE hle1 (v1.1 (Classical.choose hsb)) := by
            simp only [f, dite_eq_left hsb]
          rw [hfb, mem_usedSymbols]
          refine ⟨v1', hv1', Classical.choose hsb, ?_⟩
          rfl
        have hfa_fresh := hf_nonshared a haU hsa
        have hfa_not : f a ∉ U1 := by
          have h' : f a ∈ (Finset.univ : Finset (Fin N)) \ U1 := by
            simpa only [fresh] using hfa_fresh
          exact (Finset.mem_sdiff.mp h').2
        rw [hab] at hfa_not
        exact absurd hfb_mem hfa_not
      · have hfa : f a = fSrcVal ⟨a, Finset.mem_filter.mpr ⟨haU, hsa⟩⟩ := by
          simp only [f, dite_eq_right hsa, dite_eq_left haU]
        have hfb : f b = fSrcVal ⟨b, Finset.mem_filter.mpr ⟨hbU, hsb⟩⟩ := by
          simp only [f, dite_eq_right hsb, dite_eq_left hbU]
        rw [hfa, hfb] at hab
        have hsub := hfSrcVal_inj hab
        exact congrArg Subtype.val hsub
  let V2 : Finset (ArrVertex N k) :=
    W2.image (mapVertex (k := k) f hfU2 hkN)
  have hV2card : V2.card = r2 := by
    dsimp only [V2]
    rw [Finset.card_image_of_injOn]
    · exact hW2c
    · intro a ha b hb hab
      exact mapVertex_injOn hfU2 hkN
        (symbolsIn_usedSymbols W2 a ha) (symbolsIn_usedSymbols W2 b hb) hab
  have hV2roots : sum_unique_roots V2 = sum_unique_roots W2 := by
    dsimp only [V2]
    exact sum_unique_roots_mapVertex hfU2 hkN W2
      (fun v hv => symbolsIn_usedSymbols W2 v hv)
  have hV2X : cross_collisions V2 = cross_collisions W2 := by
    dsimp only [V2]
    exact cross_collisions_mapVertex hfU2 hkN W2
      (fun v hv => symbolsIn_usedSymbols W2 v hv)
  let v2' : ArrVertex N k := mapVertex (k := k) f hfU2 hkN v2
  have hv2' : v2' ∈ V2 := by
    dsimp only [V2, v2']
    exact Finset.mem_image.mpr ⟨v2, hv2, rfl⟩
  have hv1'_coord : ∀ r : Fin k, v1'.1 r = Fin.castLE hle1 (v1.1 r) := by
    intro r
    rfl
  have hv2'_coord : ∀ r : Fin k, v2'.1 r = f (v2.1 r) := by
    intro r
    have h := congrFun (mapVertex_apply (k := k) hfU2 hkN v2
      (symbolsIn_usedSymbols W2 v2 hv2)) r
    simpa [v2'] using h
  have hshared_eq : ∀ r ∈ shared, v1'.1 r = v2'.1 r := by
    intro r hr
    rw [hv1'_coord r, hv2'_coord r, hf_shared r hr]
  let sharedTarget : Finset (Fin N) :=
    shared.image (fun r => Fin.castLE hle1 (v1.1 r))
  have hsharedTarget_card : sharedTarget.card = k - 2 := by
    dsimp only [sharedTarget]
    rw [Finset.card_image_of_injective]
    · exact hshared_card
    · intro r q h
      exact v1.2 (Fin.castLE_injective hle1 h)
  have husedV2 : ∀ a : Fin N, a ∈ usedSymbols V2 ↔
      ∃ b ∈ U2, f b = a := by
    intro a
    rw [mem_usedSymbols]
    constructor
    · rintro ⟨v', hv', r, hr⟩
      dsimp only [V2] at hv'
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv'
      have hwU := symbolsIn_usedSymbols W2 w hw
      have hcoord := congrFun (mapVertex_apply (k := k) hfU2 hkN w hwU) r
      refine ⟨w.1 r, ?_, ?_⟩
      · rw [mem_usedSymbols]
        exact ⟨w, hw, r, rfl⟩
      · rw [← hcoord]
        exact hr
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨w, hw, r, hwb⟩ := mem_usedSymbols.mp hb
      refine ⟨mapVertex (k := k) f hfU2 hkN w, ?_, r, ?_⟩
      · dsimp only [V2]
        exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
      · have hwU := symbolsIn_usedSymbols W2 w hw
        have hcoord := congrFun (mapVertex_apply (k := k) hfU2 hkN w hwU) r
        rw [hcoord]
        rw [show w.1 r = b from hwb]
  have hsharedTarget_sub_U1 : sharedTarget ⊆ U1 := by
    intro a ha
    dsimp only [sharedTarget] at ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    change Fin.castLE hle1 (v1.1 r) ∈ usedSymbols V1
    rw [mem_usedSymbols]
    refine ⟨v1', hv1', r, ?_⟩
    rw [hv1'_coord r]
  have hsharedTarget_sub_V2 : sharedTarget ⊆ usedSymbols V2 := by
    intro a ha
    dsimp only [sharedTarget] at ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    rw [husedV2]
    refine ⟨v2.1 r, ?_, ?_⟩
    · change v2.1 r ∈ usedSymbols W2
      rw [mem_usedSymbols]
      exact ⟨v2, hv2, r, rfl⟩
    · rw [hf_shared r hr]
  have hInter_sub_sharedTarget : usedSymbols V1 ∩ usedSymbols V2 ⊆ sharedTarget := by
    intro a ha
    rw [Finset.mem_inter] at ha
    obtain ⟨ha1, ha2⟩ := ha
    have ha1U : a ∈ U1 := ha1
    rw [husedV2] at ha2
    obtain ⟨b, hbU, hba⟩ := ha2
    by_cases hsb : SharedSym2 b
    · obtain ⟨r, hr, rfl⟩ := hsb
      dsimp only [sharedTarget]
      refine Finset.mem_image.mpr ⟨r, hr, ?_⟩
      rw [← hba, hf_shared r hr]
    · have hfresh_b := hf_nonshared b hbU hsb
      have hnot : f b ∉ U1 := by
        have h' : f b ∈ (Finset.univ : Finset (Fin N)) \ U1 := by
          simpa only [fresh] using hfresh_b
        exact (Finset.mem_sdiff.mp h').2
      rw [hba] at hnot
      exact absurd ha1U hnot
  have hInter_eq : usedSymbols V1 ∩ usedSymbols V2 = sharedTarget := by
    apply Finset.Subset.antisymm hInter_sub_sharedTarget
    intro a ha
    exact Finset.mem_inter.mpr ⟨hsharedTarget_sub_U1 ha, hsharedTarget_sub_V2 ha⟩
  have hInter_card : (usedSymbols V1 ∩ usedSymbols V2).card ≤ k - 2 := by
    rw [hInter_eq, hsharedTarget_card]
  have hv1memU1 : ∀ r : Fin k, v1'.1 r ∈ U1 := by
    intro r
    change v1'.1 r ∈ usedSymbols V1
    rw [mem_usedSymbols]
    exact ⟨v1', hv1', r, rfl⟩
  have hv1p0_U1 : v1'.1 p0 ∈ U1 := hv1memU1 p0
  have hv1p1_U1 : v1'.1 p1 ∈ U1 := hv1memU1 p1
  have hnotShared_p0 : p0 ∉ shared := by simp [shared, p0]
  have hnotShared_p1 : p1 ∉ shared := by simp [shared, p1]
  have hv1p0_not_sharedTarget : v1'.1 p0 ∉ sharedTarget := by
    intro h
    dsimp only [sharedTarget] at h
    obtain ⟨r, hr, hcast⟩ := Finset.mem_image.mp h
    rw [hv1'_coord p0] at hcast
    have hrval : r = p0 := v1.2 (Fin.castLE_injective hle1 hcast)
    exact hnotShared_p0 (hrval ▸ hr)
  have hv1p1_not_sharedTarget : v1'.1 p1 ∉ sharedTarget := by
    intro h
    dsimp only [sharedTarget] at h
    obtain ⟨r, hr, hcast⟩ := Finset.mem_image.mp h
    rw [hv1'_coord p1] at hcast
    have hrval : r = p1 := v1.2 (Fin.castLE_injective hle1 hcast)
    exact hnotShared_p1 (hrval ▸ hr)
  have hv1p0_not_V2 : v1'.1 p0 ∉ usedSymbols V2 := by
    intro h
    have hmem : v1'.1 p0 ∈ usedSymbols V1 ∩ usedSymbols V2 :=
      Finset.mem_inter.mpr ⟨hv1p0_U1, h⟩
    exact hv1p0_not_sharedTarget (by rwa [hInter_eq] at hmem)
  have hv1p1_not_V2 : v1'.1 p1 ∉ usedSymbols V2 := by
    intro h
    have hmem : v1'.1 p1 ∈ usedSymbols V1 ∩ usedSymbols V2 :=
      Finset.mem_inter.mpr ⟨hv1p1_U1, h⟩
    exact hv1p1_not_sharedTarget (by rwa [hInter_eq] at hmem)
  have hv2p0_fresh : v2'.1 p0 ∈ fresh := by
    rw [hv2'_coord p0]
    apply hf_nonshared (v2.1 p0)
    · change v2.1 p0 ∈ usedSymbols W2
      rw [mem_usedSymbols]
      exact ⟨v2, hv2, p0, rfl⟩
    · intro h
      obtain ⟨r, hr, hvr⟩ := h
      have hrp : r = p0 := v2.2 hvr
      exact hnotShared_p0 (hrp ▸ hr)
  have hv2p1_fresh : v2'.1 p1 ∈ fresh := by
    rw [hv2'_coord p1]
    apply hf_nonshared (v2.1 p1)
    · change v2.1 p1 ∈ usedSymbols W2
      rw [mem_usedSymbols]
      exact ⟨v2, hv2, p1, rfl⟩
    · intro h
      obtain ⟨r, hr, hvr⟩ := h
      have hrp : r = p1 := v2.2 hvr
      exact hnotShared_p1 (hrp ▸ hr)
  have hv2p0_not_U1 : v2'.1 p0 ∉ U1 := by
    have h' : v2'.1 p0 ∈ (Finset.univ : Finset (Fin N)) \ U1 := by
      simpa only [fresh] using hv2p0_fresh
    exact (Finset.mem_sdiff.mp h').2
  have hv2p1_not_U1 : v2'.1 p1 ∉ U1 := by
    have h' : v2'.1 p1 ∈ (Finset.univ : Finset (Fin N)) \ U1 := by
      simpa only [fresh] using hv2p1_fresh
    exact (Finset.mem_sdiff.mp h').2
  have hp10 : p1 ≠ p0 := hp01.symm
  have hw1fun_inj : Function.Injective
      (fun r : Fin k => if r = p1 then v2'.1 p1 else v1'.1 r) := by
    intro r q hrq
    by_cases hr : r = p1 <;> by_cases hq : q = p1
    · rw [hr, hq]
    · have hv : v2'.1 p1 = v1'.1 q := by simpa [hr, hq] using hrq
      exfalso
      exact hv2p1_not_U1 (by rw [hv]; exact hv1memU1 q)
    · have hv : v1'.1 r = v2'.1 p1 := by simpa [hr, hq] using hrq
      exfalso
      exact hv2p1_not_U1 (by rw [← hv]; exact hv1memU1 r)
    · have hv : v1'.1 r = v1'.1 q := by simpa [hr, hq] using hrq
      exact v1'.2 hv
  let w1 : ArrVertex N k :=
    ⟨fun r => if r = p1 then v2'.1 p1 else v1'.1 r, hw1fun_inj⟩
  have hw1fun_inj' : Function.Injective
      (fun r : Fin k => if r = p0 then v2'.1 p0 else v1'.1 r) := by
    intro r q hrq
    by_cases hr : r = p0 <;> by_cases hq : q = p0
    · rw [hr, hq]
    · have hv : v2'.1 p0 = v1'.1 q := by simpa [hr, hq] using hrq
      exfalso
      exact hv2p0_not_U1 (by rw [hv]; exact hv1memU1 q)
    · have hv : v1'.1 r = v2'.1 p0 := by simpa [hr, hq] using hrq
      exfalso
      exact hv2p0_not_U1 (by rw [← hv]; exact hv1memU1 r)
    · have hv : v1'.1 r = v1'.1 q := by simpa [hr, hq] using hrq
      exact v1'.2 hv
  let w2 : ArrVertex N k :=
    ⟨fun r => if r = p0 then v2'.1 p0 else v1'.1 r, hw1fun_inj'⟩
  have hw1_p1 : w1.1 p1 = v2'.1 p1 := by simp [w1]
  have hw2_p0 : w2.1 p0 = v2'.1 p0 := by simp [w2]
  have hw1_not_V1 : w1 ∉ V1 := by
    intro hw
    have hmem : w1.1 p1 ∈ U1 := by
      change w1.1 p1 ∈ usedSymbols V1
      rw [mem_usedSymbols]
      exact ⟨w1, hw, p1, rfl⟩
    rw [hw1_p1] at hmem
    exact hv2p1_not_U1 hmem
  have hw1_not_V2 : w1 ∉ V2 := by
    intro hw
    have hmem : w1.1 p0 ∈ usedSymbols V2 := by
      rw [mem_usedSymbols]
      exact ⟨w1, hw, p0, rfl⟩
    have hcoord : w1.1 p0 = v1'.1 p0 := by simp [w1, hp01]
    rw [hcoord] at hmem
    exact hv1p0_not_V2 hmem
  have hw2_not_V1 : w2 ∉ V1 := by
    intro hw
    have hmem : w2.1 p0 ∈ U1 := by
      change w2.1 p0 ∈ usedSymbols V1
      rw [mem_usedSymbols]
      exact ⟨w2, hw, p0, rfl⟩
    rw [hw2_p0] at hmem
    exact hv2p0_not_U1 hmem
  have hw2_not_V2 : w2 ∉ V2 := by
    intro hw
    have hmem : w2.1 p1 ∈ usedSymbols V2 := by
      rw [mem_usedSymbols]
      exact ⟨w2, hw, p1, rfl⟩
    have hcoord : w2.1 p1 = v1'.1 p1 := by simp [w2, hp10]
    rw [hcoord] at hmem
    exact hv1p1_not_V2 hmem
  have mem_coord_bdry : ∀ {V : Finset (ArrVertex N k)}
      {w v : ArrVertex N k} (p : Fin k),
      w ∉ V → v ∈ V → drop_pos w p = drop_pos v p →
        w ∈ coord_boundary V p := by
    intro V w v p hwn hv hd
    unfold coord_boundary
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hwn, v, hv, hd⟩
  have hw1_drop1 : drop_pos w1 p1 = drop_pos v1' p1 := by
    funext q
    change w1.1 q.1 = v1'.1 q.1
    have hq : q.1 ≠ p1 := q.2
    simp [w1, hq]
  have hw1_drop0 : drop_pos w1 p0 = drop_pos v2' p0 := by
    funext q
    change w1.1 q.1 = v2'.1 q.1
    have hq0 : q.1 ≠ p0 := q.2
    by_cases hq1 : q.1 = p1
    · rw [hq1]
      simp [w1]
    · have hqsh : q.1 ∈ shared := by
        dsimp only [shared]
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ _, by simp [hq0, hq1]⟩
      have hw : w1.1 q.1 = v1'.1 q.1 := by simp [w1, hq1]
      rw [hw, hshared_eq q.1 hqsh]
  have hw2_drop0 : drop_pos w2 p0 = drop_pos v1' p0 := by
    funext q
    change w2.1 q.1 = v1'.1 q.1
    have hq : q.1 ≠ p0 := q.2
    simp [w2, hq]
  have hw2_drop1 : drop_pos w2 p1 = drop_pos v2' p1 := by
    funext q
    change w2.1 q.1 = v2'.1 q.1
    have hq1 : q.1 ≠ p1 := q.2
    by_cases hq0 : q.1 = p0
    · rw [hq0]
      simp [w2]
    · have hqsh : q.1 ∈ shared := by
        dsimp only [shared]
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ _, by simp [hq0, hq1]⟩
      have hw : w2.1 q.1 = v1'.1 q.1 := by simp [w2, hq0]
      rw [hw, hshared_eq q.1 hqsh]
  have hw1_bdryV1 : w1 ∈ TailGlueAux.boundarySet V1 := by
    rw [TailGlueAux.boundarySet]
    exact Finset.mem_biUnion.mpr ⟨p1, Finset.mem_univ _,
      mem_coord_bdry p1 hw1_not_V1 hv1' hw1_drop1⟩
  have hw1_bdryV2 : w1 ∈ TailGlueAux.boundarySet V2 := by
    rw [TailGlueAux.boundarySet]
    exact Finset.mem_biUnion.mpr ⟨p0, Finset.mem_univ _,
      mem_coord_bdry p0 hw1_not_V2 hv2' hw1_drop0⟩
  have hw2_bdryV1 : w2 ∈ TailGlueAux.boundarySet V1 := by
    rw [TailGlueAux.boundarySet]
    exact Finset.mem_biUnion.mpr ⟨p0, Finset.mem_univ _,
      mem_coord_bdry p0 hw2_not_V1 hv1' hw2_drop0⟩
  have hw2_bdryV2 : w2 ∈ TailGlueAux.boundarySet V2 := by
    rw [TailGlueAux.boundarySet]
    exact Finset.mem_biUnion.mpr ⟨p1, Finset.mem_univ _,
      mem_coord_bdry p1 hw2_not_V2 hv2' hw2_drop1⟩
  have hw1_ne_w2 : w1 ≠ w2 := by
    intro h
    have h0 := congrArg (fun v : ArrVertex N k => v.1 p0) h
    have hw1p0 : w1.1 p0 = v1'.1 p0 := by simp [w1, hp01]
    rw [hw1p0, hw2_p0] at h0
    exact hv2p0_not_U1 (by rw [← h0]; exact hv1p0_U1)
  exact ⟨V1, V2, w1, w2, hV1card, hV2card, hV1roots, hV2roots,
    hV1X, hV2X, hInter_card,
    Finset.mem_inter.mpr ⟨hw1_bdryV1, hw1_bdryV2⟩,
    Finset.mem_inter.mpr ⟨hw2_bdryV1, hw2_bdryV2⟩, hw1_ne_w2⟩

end ArrangementTailGlue

namespace Arrangement

open Finset

variable {k : ℕ}

/-- **Strict `+2` tail-gluing gain for finite hull collision maxima (`k ≥ 3`).**
For feasible defects `d₁,d₂` at volumes `r₁,r₂ ≥ 1`, gluing the two
`(k−2)`-tails realizes defect `d₁+d₂` and adds two cross-collisions, so
`C(k,r₁+r₂,d₁+d₂) ≥ C(k,r₁,d₁) + C(k,r₂,d₂) + 2`. -/
theorem tail_gluing_collisionMax (hk : 3 ≤ k) {r1 r2 d1 d2 : ℕ}
    (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2)
    (h1 : FeasibleDefect k r1 d1) (h2 : FeasibleDefect k r2 d2) :
    collisionMax k r1 d1 + collisionMax k r2 d2 + 2 ≤
      collisionMax k (r1 + r2) (d1 + d2) := by
  classical
  obtain ⟨W1, hW1card, hW1def, hW1coll⟩ :=
    feasibleDefect_of_mem_collisionMax h1
  obtain ⟨W2, hW2card, hW2def, hW2coll⟩ :=
    feasibleDefect_of_mem_collisionMax h2
  obtain ⟨V1, V2, w1, w2, hV1card, hV2card, hV1roots, hV2roots,
    hV1X, hV2X, hInter_card, hw1, hw2, hne⟩ :=
    ArrangementTailGlue.tail_gluing_sets hk hr1 hr2 W1 hW1card W2 hW2card
  have hdisjV : Disjoint V1 V2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    let syms : Finset (Fin (k * (r1 + r2))) :=
      Finset.univ.image (fun r : Fin k => v.1 r)
    have hsym_card : syms.card = k := by
      dsimp only [syms]
      rw [Finset.card_image_of_injective _ v.2]
      simp
    have hsym_sub : syms ⊆ usedSymbols V1 ∩ usedSymbols V2 := by
      intro a ha
      dsimp only [syms] at ha
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp ha
      apply Finset.mem_inter.mpr
      constructor
      · rw [mem_usedSymbols]
        exact ⟨v, hv1, r, rfl⟩
      · rw [mem_usedSymbols]
        exact ⟨v, hv2, r, rfl⟩
    have hle := Finset.card_le_card hsym_sub
    omega
  have hcardU : (V1 ∪ V2).card = r1 + r2 := by
    rw [Finset.card_union_of_disjoint hdisjV, hV1card, hV2card]
  have hrootsU : sum_unique_roots (V1 ∪ V2) =
      sum_unique_roots V1 + sum_unique_roots V2 :=
    sum_unique_roots_union_eq_of_inter_le hk hInter_card
  have hUle1 : sum_unique_roots W1 ≤ r1 * k :=
    sum_unique_roots_le_rk r1 W1 hW1card
  have hUle2 : sum_unique_roots W2 ≤ r2 * k :=
    sum_unique_roots_le_rk r2 W2 hW2card
  have hdefU : DefectVal (r1 + r2) (V1 ∪ V2) = d1 + d2 := by
    unfold DefectVal at hW1def hW2def ⊢
    rw [hrootsU, hV1roots, hV2roots]
    rw [Nat.add_mul]
    omega
  have hfeasU : FeasibleDefect k (r1 + r2) (d1 + d2) :=
    ⟨V1 ∪ V2, hcardU, hdefU⟩
  have hle_cmax : cross_collisions (V1 ∪ V2) ≤
      collisionMax k (r1 + r2) (d1 + d2) := by
    unfold collisionMax
    apply Finset.le_sup (f := cross_collisions)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hcardU, hdefU⟩
  have hgain := TailGlueAux.cross_collisions_union_ge_add_two
    hk hInter_card hw1 hw2 hne
  rw [hV1X, hV2X, hW1coll, hW2coll] at hgain
  omega

end Arrangement

namespace Arrangement

open Finset

/-- A vertex set is symbol-connected if it cannot be partitioned into two
nonempty pieces whose used alphabets are disjoint. -/
def SymbolConnected {n k : ℕ} (V : Finset (ArrVertex n k)) : Prop :=
  ∀ V1 V2 : Finset (ArrVertex n k),
    V1.Nonempty → V2.Nonempty → V = V1 ∪ V2 →
      ¬ Disjoint (usedSymbols V1) (usedSymbols V2)

/-- **Symbol-connected collision maximizer at any feasible defect.** For
`k ≥ 3` and `R ≥ 2`, any `R`-set realizing defect `d` and maximizing
cross-collisions among all `R`-sets of defect `d` is symbol-connected. A
symbol-disjoint split would give a same-defect competitor with at least two
additional collisions by tail gluing. -/
theorem collisionMax_symbolConnected {k R d : ℕ} (hk : 3 ≤ k)
    {H : Finset (ArrVertex (k * R) k)} (hHcard : H.card = R)
    (hHdef : DefectVal R H = d)
    (hHcoll : cross_collisions H = collisionMax k R d) :
    SymbolConnected H := by
  classical
  intro H1 H2 h1ne h2ne hHunion hdisj
  have hkpos : 0 < k := by omega
  have hVdisj : Disjoint H1 H2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    let r : Fin k := ⟨0, by omega⟩
    have h1 : v.1 r ∈ usedSymbols H1 := by
      rw [mem_usedSymbols]
      exact ⟨v, hv1, r, rfl⟩
    have h2 : v.1 r ∈ usedSymbols H2 := by
      rw [mem_usedSymbols]
      exact ⟨v, hv2, r, rfl⟩
    exact (Finset.disjoint_left.mp hdisj) h1 h2
  have hr1pos : 1 ≤ H1.card := Finset.card_pos.mpr h1ne
  have hr2pos : 1 ≤ H2.card := Finset.card_pos.mpr h2ne
  have hsym := symbol_disjoint_additive hk hdisj
  obtain ⟨-, hXadd, hcard_add, hDadd⟩ := hsym
  have hRsum : H1.card + H2.card = R := by
    rw [← hcard_add, ← hHunion, hHcard]
  obtain ⟨W1, hW1card, hW1roots, hW1X⟩ :=
    exists_relabel_to_kR (n := k * R) (k := k) (R := H1.card) hkpos H1 rfl
  obtain ⟨W2, hW2card, hW2roots, hW2X⟩ :=
    exists_relabel_to_kR (n := k * R) (k := k) (R := H2.card) hkpos H2 rfl
  let d1 := DefectVal H1.card W1
  let d2 := DefectVal H2.card W2
  have hD1eq : d1 = DefectVal H1.card H1 := by
    dsimp only [d1, DefectVal]
    rw [hW1roots]
  have hD2eq : d2 = DefectVal H2.card H2 := by
    dsimp only [d2, DefectVal]
    rw [hW2roots]
  have hD12 : d1 + d2 = d := by
    calc
      d1 + d2 = DefectVal H1.card H1 + DefectVal H2.card H2 := by
        rw [hD1eq, hD2eq]
      _ = DefectVal (H1.card + H2.card) (H1 ∪ H2) := hDadd.symm
      _ = DefectVal R H := by rw [hRsum, hHunion]
      _ = d := hHdef
  have hfeas1 : FeasibleDefect k H1.card d1 := ⟨W1, hW1card, rfl⟩
  have hfeas2 : FeasibleDefect k H2.card d2 := ⟨W2, hW2card, rfl⟩
  have hglue := tail_gluing_collisionMax hk hr1pos hr2pos hfeas1 hfeas2
  rw [hRsum, hD12] at hglue
  have hW1le : cross_collisions W1 ≤ collisionMax k H1.card d1 := by
    unfold collisionMax
    apply Finset.le_sup (f := cross_collisions)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hW1card, rfl⟩
  have hW2le : cross_collisions W2 ≤ collisionMax k H2.card d2 := by
    unfold collisionMax
    apply Finset.le_sup (f := cross_collisions)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hW2card, rfl⟩
  have hHXeq : cross_collisions H = cross_collisions W1 + cross_collisions W2 := by
    rw [hHunion, hXadd, hW1X, hW2X]
  have hCmax_eq : collisionMax k R d =
      cross_collisions W1 + cross_collisions W2 := by
    rw [← hHcoll, hHXeq]
  rw [hCmax_eq] at hglue
  omega

/-- **Connected-hull corollary.** For `k ≥ 3`, any `R`-set in the frozen hull
that maximizes defect and, among those sets, cross-collisions is
symbol-connected. -/
theorem maxDefect_collisionMax_symbolConnected {k R : ℕ} (hk : 3 ≤ k)
    (_hR : 2 ≤ R)
    (_hex : ∃ V : Finset (ArrVertex (k * R) k), V.card = R)
    {H : Finset (ArrVertex (k * R) k)} (hHcard : H.card = R)
    (hHdef : DefectVal R H = maxRealizedDefect k R)
    (hHcoll : cross_collisions H =
      collisionMax k R (maxRealizedDefect k R)) :
    SymbolConnected H :=
  collisionMax_symbolConnected hk hHcard hHdef hHcoll

end Arrangement
