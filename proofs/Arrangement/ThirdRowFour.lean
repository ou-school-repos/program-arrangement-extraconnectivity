import Arrangement.ThirdRowEq

/-!
# The `m = 4`, `|S| = 13` spread bound

For an incidence set `M` of `13` cells whose rows and columns have at most `4` cells,
`∑_{x ∈ M} (row count + column count) ≤ 93`.  There are at least `4` rows and `4` columns, so the
product of occupied rows and columns has at least `16` cells, at least `3` of them missing from `M`;
each missing cell adds at least `1` to the slack of `slice_line_square_bound`, which is only `1`
when the sum is `94`.
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowFour

open Finset Arrangement.ThirdRowSpread Arrangement.ThirdRowEq

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

theorem four_bound (M : Finset (ι × κ)) (hcard : M.card = 13)
    (hr : ∀ s, rowCount M s ≤ 4) (hc : ∀ y, colCount M y ≤ 4) :
    ∑ x ∈ M, (rowCount M x.1 + colCount M x.2) ≤ 93 := by
  by_contra hlt
  push Not at hlt
  have hid := slack_identity M 4 hr hc
  rw [hcard] at hid
  set P : Finset (ι × κ) := M.image Prod.fst ×ˢ M.image Prod.snd with hP
  have hsub : M ⊆ P := fun p hp =>
    mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  have hfull : ∑ p ∈ P, rowCount M p.1 * colCount M p.2 = 13 * 13 := by
    calc _ = (∑ s ∈ M.image Prod.fst, rowCount M s) * ∑ y ∈ M.image Prod.snd, colCount M y := by
          rw [hP, sum_product, sum_mul_sum]
      _ = _ := by rw [sum_rowCount, sum_colCount, hcard]
  have hrows : 4 ≤ (M.image Prod.fst).card := by
    have h1 := sum_le_card_nsmul (M.image Prod.fst) (rowCount M) 4 (fun s _ => hr s)
    rw [sum_rowCount, hcard] at h1
    simp at h1
    omega
  have hcols : 4 ≤ (M.image Prod.snd).card := by
    have h1 := sum_le_card_nsmul (M.image Prod.snd) (colCount M) 4 (fun s _ => hc s)
    rw [sum_colCount, hcard] at h1
    simp at h1
    omega
  have hPcard : 16 ≤ P.card := by
    rw [hP, card_product]
    nlinarith
  have hdiff : 3 ≤ (P \ M).card := by
    rw [card_sdiff_of_subset hsub, hcard]
    omega
  have hpos : ∀ p ∈ P \ M, 1 ≤ rowCount M p.1 * colCount M p.2 := by
    intro p hp
    have hp' := (mem_sdiff.mp hp).1
    obtain ⟨h1, h2⟩ := mem_product.mp hp'
    exact Nat.mul_pos (rowCount_pos h1) (colCount_pos h2)
  have hdsum : 3 ≤ ∑ p ∈ P \ M, rowCount M p.1 * colCount M p.2 := by
    calc 3 ≤ (P \ M).card := hdiff
      _ = ∑ p ∈ P \ M, 1 := by simp
      _ ≤ _ := sum_le_sum hpos
  have hsd := sum_sdiff (f := fun p : ι × κ => rowCount M p.1 * colCount M p.2) hsub
  rw [hfull] at hsd
  omega

end Arrangement.ThirdRowFour
