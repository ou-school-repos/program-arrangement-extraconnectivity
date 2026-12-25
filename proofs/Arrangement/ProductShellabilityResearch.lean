import Arrangement.ArrangementExtraconnectivity

/-!
# Product-space shellability research

The slice argument uses only coordinate projections, not injectivity of the
words. This file starts a reusable formulation on finite products. The first
result is the exact projection-defect decomposition underlying Lemma D.
-/

open Finset

universe uι uα uβ

/-- Defect of a finite word set, as the sum of the duplicate count in each
    coordinate-deletion projection. -/
def productDefect {ι : Type uι} [Fintype ι] [DecidableEq ι]
    {α : Type uα} [DecidableEq α] {β : Type uβ} [DecidableEq β]
    (π : ι → α → β) (S : Finset α) : ℕ :=
  ∑ q : ι, (S.card - (S.image (π q)).card)

/-- For one projection, split `C = S \ B` according to whether its image is
    already represented in `B`. The defect increase is exactly the image size
    of the covered part. -/
theorem projection_loss_split
    {α : Type uα} [DecidableEq α] {β : Type uβ} [DecidableEq β]
    (π : α → β) (S B : Finset α) (hBS : B ⊆ S) :
    let C := S \ B
    let I := C.filter (fun x => π x ∈ B.image π)
    S.card - (S.image π).card =
      (B.card - (B.image π).card) +
        (C.card - (C.image π).card) + (I.image π).card := by
  classical
  dsimp only
  let C := S \ B
  let I := C.filter (fun x => π x ∈ B.image π)
  let O := C \ I
  have hSC : S = B ∪ C := by
    ext x
    simp only [Finset.mem_union]
    constructor
    · intro hx
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      · right
        change x ∈ S \ B
        exact Finset.mem_sdiff.mpr ⟨hx, hxB⟩
    · rintro (hxB | hxC)
      · exact hBS hxB
      · change x ∈ S \ B at hxC
        exact (Finset.mem_sdiff.mp hxC).1
  have hCIO : C = I ∪ O := by
    ext x
    simp only [Finset.mem_union]
    have hIC : I ⊆ C := filter_subset _ _
    have hOC : O ⊆ C := sdiff_subset
    constructor
    · intro hxC
      by_cases hxI : x ∈ I
      · exact Or.inl hxI
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hxC, hxI⟩)
    · rintro (hxI | hxO)
      · exact hIC hxI
      · exact hOC hxO
  have hIB : I.image π ⊆ B.image π := by
    intro y hy
    rcases mem_image.mp hy with ⟨x, hxI, rfl⟩
    exact (mem_filter.mp hxI).2
  have hBO : Disjoint (B.image π) (O.image π) := by
    rw [disjoint_left]
    intro y hyB hyO
    rcases mem_image.mp hyB with ⟨b, hbB, rfl⟩
    rcases mem_image.mp hyO with ⟨x, hxO, hπ⟩
    have hxnot : x ∉ I := (mem_sdiff.mp hxO).2
    have hxC : x ∈ C := (mem_sdiff.mp hxO).1
    have hxI : x ∈ I := mem_filter.mpr ⟨hxC, by
      exact mem_image.mpr ⟨b, hbB, hπ.symm⟩⟩
    exact hxnot hxI
  have hIO : Disjoint (I.image π) (O.image π) := by
    refine disjoint_of_subset_left hIB ?_
    exact hBO
  have hImageS : S.image π = B.image π ∪ O.image π := by
    rw [hSC, image_union, hCIO, image_union]
    calc
      B.image π ∪ (I.image π ∪ O.image π) =
          (B.image π ∪ I.image π) ∪ O.image π := by rw [union_assoc]
      _ = B.image π ∪ O.image π := by rw [union_eq_left.mpr hIB]
  have hImageC : C.image π = I.image π ∪ O.image π := by
    rw [hCIO, image_union]
  have hcardS : (S.image π).card = (B.image π).card + (O.image π).card := by
    rw [hImageS, card_union_of_disjoint hBO]
  have hcardC : (C.image π).card = (I.image π).card + (O.image π).card := by
    rw [hImageC, card_union_of_disjoint hIO]
  have hcardSC : S.card = B.card + C.card := by
    have hdis : Disjoint B C := by
      rw [disjoint_left]
      intro x hxB hxC
      exact (mem_sdiff.mp hxC).2 hxB
    rw [hSC, card_union_of_disjoint hdis]
  have hImgIle : (I.image π).card ≤ I.card := card_image_le
  have hImgOLe : (O.image π).card ≤ O.card := card_image_le
  have hImgBLe : (B.image π).card ≤ B.card := card_image_le
  have hImgCLe : (C.image π).card ≤ C.card := card_image_le
  have hImgSLe : (S.image π).card ≤ S.card := card_image_le
  rw [hcardC] at hImgCLe
  rw [hcardSC, hcardS] at hImgSLe
  have hBsub : B.card - (B.image π).card + (B.image π).card = B.card :=
    Nat.sub_add_cancel hImgBLe
  have hCsub := Nat.sub_add_cancel hImgCLe
  have hSsub := Nat.sub_add_cancel hImgSLe
  rw [hcardSC, hcardS, hcardC]
  dsimp [C, I] at *
  omega

/-- The exact multi-coordinate version of the projection split. -/
theorem productDefect_split
    {ι : Type uι} [Fintype ι] [DecidableEq ι]
    {α : Type uα} [DecidableEq α] {β : Type uβ} [DecidableEq β]
    (π : ι → α → β) (S B : Finset α) (hBS : B ⊆ S) :
    let C := S \ B
    productDefect π S = productDefect π B + productDefect π C +
      ∑ q : ι,
        ((C.filter (fun x => π q x ∈ B.image (π q))).image (π q)).card := by
  classical
  dsimp [productDefect]
  let C := S \ B
  have hcoord (q : ι) := projection_loss_split (π q) S B hBS
  simp_rw [hcoord]
  simp only [Finset.sum_add_distrib]
