import Arrangement.A2EdgeProfile
import Arrangement.EdgeSmallProfile

/-!
# Grid embedding for the `a = m + 1` case of the third-row profile lemma

If every word of `B` is fixed outside two coordinates `c ≠ j` and takes values in a set `F` of
`m + 1` symbols there, then `B` embeds in the off-diagonal `(m+1) × (m+1)` grid `A(m+1, 2)` and
`2e(B) + 2|B| ≤ profile (m+1) |B|` by the machine-checked `A2Profile.weight_le_profile`.
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowGrid

open Finset Arrangement Arrangement.EdgeSmall Arrangement.EdgeConnectivity Arrangement.A2Profile
open scoped Classical

section Counting

variable {α : Type*} {N : ℕ}

/-- Row-mates of `b` (including `b`). -/
noncomputable def rowMates (B : Finset α) (ψ : α → Fin N × Fin N) (b : α) : ℕ :=
  (B.filter fun b' => (ψ b').1 = (ψ b).1).card

/-- Column-mates of `b` (including `b`). -/
noncomputable def colMates (B : Finset α) (ψ : α → Fin N × Fin N) (b : α) : ℕ :=
  (B.filter fun b' => (ψ b').2 = (ψ b).2).card

lemma rowSet_card_eq (B : Finset α) (ψ : α → Fin N × Fin N) (hψ : Set.InjOn ψ B) (i : Fin N) :
    (rowSet (B.image ψ) i).card = (B.filter fun b => (ψ b).1 = i).card := by
  symm
  refine Finset.card_bij (fun b _ => (ψ b).2) ?_ ?_ ?_
  · intro b hb
    obtain ⟨hbB, h1⟩ := Finset.mem_filter.mp hb
    simp only [rowSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.mem_image.mpr ⟨b, hbB, Prod.ext h1 rfl⟩
  · intro b hb b' hb' h
    obtain ⟨hbB, h1⟩ := Finset.mem_filter.mp hb
    obtain ⟨hb'B, h1'⟩ := Finset.mem_filter.mp hb'
    exact hψ hbB hb'B (Prod.ext (h1.trans h1'.symm) h)
  · intro j hj
    simp only [rowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨b, hbB, hb⟩ := Finset.mem_image.mp hj
    exact ⟨b, Finset.mem_filter.mpr ⟨hbB, by rw [hb]⟩, by rw [hb]⟩

lemma colSet_card_eq (B : Finset α) (ψ : α → Fin N × Fin N) (hψ : Set.InjOn ψ B) (j : Fin N) :
    (colSet (B.image ψ) j).card = (B.filter fun b => (ψ b).2 = j).card := by
  symm
  refine Finset.card_bij (fun b _ => (ψ b).1) ?_ ?_ ?_
  · intro b hb
    obtain ⟨hbB, h1⟩ := Finset.mem_filter.mp hb
    simp only [colSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.mem_image.mpr ⟨b, hbB, Prod.ext rfl h1⟩
  · intro b hb b' hb' h
    obtain ⟨hbB, h1⟩ := Finset.mem_filter.mp hb
    obtain ⟨hb'B, h1'⟩ := Finset.mem_filter.mp hb'
    exact hψ hbB hb'B (Prod.ext h (h1.trans h1'.symm))
  · intro i hi
    simp only [colSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨b, hbB, hb⟩ := Finset.mem_image.mp hi
    exact ⟨b, Finset.mem_filter.mpr ⟨hbB, by rw [hb]⟩, by rw [hb]⟩

/-- The weight of the image is the sum over words of (row-mates + column-mates). -/
lemma weight_image (B : Finset α) (ψ : α → Fin N × Fin N) (hψ : Set.InjOn ψ B) :
    weight (B.image ψ) = ∑ b ∈ B, ((rowMates B ψ b : ℤ) + (colMates B ψ b : ℤ)) := by
  unfold weight
  rw [Finset.sum_add_distrib]
  congr 1
  · have h1 : ∑ b ∈ B, (rowMates B ψ b : ℤ) =
        ∑ i ∈ B.image (fun b => (ψ b).1), ((B.filter fun b => (ψ b).1 = i).card : ℤ) ^ 2 := by
      have := Finset.sum_comp (s := B) (g := fun b => (ψ b).1)
        (f := fun i => ((B.filter fun b => (ψ b).1 = i).card : ℤ))
      simp only [rowMates, nsmul_eq_mul] at this ⊢
      rw [this]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    calc ∑ i : Fin N, ((rowSet (B.image ψ) i).card : ℤ) ^ 2
        = ∑ i : Fin N, ((B.filter fun b => (ψ b).1 = i).card : ℤ) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [rowSet_card_eq B ψ hψ]
      _ = _ := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) ?_
          intro i _ hi
          have : B.filter (fun b => (ψ b).1 = i) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun b hb h => hi (Finset.mem_image.mpr ⟨b, hb, h⟩)
          simp [this]
  · have h1 : ∑ b ∈ B, (colMates B ψ b : ℤ) =
        ∑ i ∈ B.image (fun b => (ψ b).2), ((B.filter fun b => (ψ b).2 = i).card : ℤ) ^ 2 := by
      have := Finset.sum_comp (s := B) (g := fun b => (ψ b).2)
        (f := fun i => ((B.filter fun b => (ψ b).2 = i).card : ℤ))
      simp only [colMates, nsmul_eq_mul] at this ⊢
      rw [this]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    calc ∑ i : Fin N, ((colSet (B.image ψ) i).card : ℤ) ^ 2
        = ∑ i : Fin N, ((B.filter fun b => (ψ b).2 = i).card : ℤ) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [colSet_card_eq B ψ hψ]
      _ = _ := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) ?_
          intro i _ hi
          have : B.filter (fun b => (ψ b).2 = i) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun b hb h => hi (Finset.mem_image.mpr ⟨b, hb, h⟩)
          simp [this]

end Counting

section Embedding

variable {n k : ℕ}

/-- Two adjacent words agree at coordinate `c` or at coordinate `j` (`c ≠ j`). -/
lemma adj_agree_c_or_j {v w : ArrVertex n (k + 2)} (h : arr_adjacent v w) {c j : Fin (k + 2)}
    (hcj : c ≠ j) : v.val c = w.val c ∨ v.val j = w.val j := by
  by_contra hcon
  push Not at hcon
  have h1 : (Finset.univ.filter (fun p : Fin (k + 2) => v.val p ≠ w.val p)).card = 1 := h
  have hsub : ({c, j} : Finset (Fin (k + 2))) ⊆
      Finset.univ.filter (fun p : Fin (k + 2) => v.val p ≠ w.val p) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simpa using hcon.1
    · rw [Finset.mem_singleton.mp hx]; simpa using hcon.2
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hcj] at this
  omega

/-- **Grid embedding.**  If every word of `B` is fixed (to `u`) outside coordinates `c ≠ j` and
takes both of those symbols in a set `F` of `m + 1` symbols, then
`2e(B) + 2|B| ≤ A2Profile.profile (m+1) |B|` (the exact profile of `A(m+1, 2)`). -/
theorem inner2_add_le_grid_profile (m : ℕ) (hm : 4 ≤ m) (B : Finset (ArrVertex n (k + 2)))
    (c j : Fin (k + 2)) (hcj : c ≠ j) (u : Fin (k + 2) → Fin n) (F : Finset (Fin n))
    (hF : F.card = m + 1)
    (hB : ∀ b ∈ B, (∀ q, q ≠ c → q ≠ j → b.val q = u q) ∧ b.val c ∈ F ∧ b.val j ∈ F)
    (hcard : B.card < (m + 1) * m) :
    (inner2 B : ℤ) + 2 * B.card ≤ A2Profile.profile (m + 1) B.card := by
  let e : F ≃ Fin (m + 1) := F.equivFinOfCardEq hF
  let g : Fin n → Fin (m + 1) := fun x => if h : x ∈ F then e ⟨x, h⟩ else ⟨0, by omega⟩
  have hg : ∀ x ∈ F, ∀ y ∈ F, g x = g y → x = y := by
    intro x hx y hy h
    simp only [g, hx, hy, dite_true] at h
    exact congrArg Subtype.val (e.injective h)
  let ψ : ArrVertex n (k + 2) → Fin (m + 1) × Fin (m + 1) := fun b => (g (b.val c), g (b.val j))
  have hψ : Set.InjOn ψ B := by
    intro b hb b' hb' h
    obtain ⟨hb1, hb2, hb3⟩ := hB b hb
    obtain ⟨hb1', hb2', hb3'⟩ := hB b' hb'
    have e1 := hg _ hb2 _ hb2' (congrArg Prod.fst h)
    have e2 := hg _ hb3 _ hb3' (congrArg Prod.snd h)
    apply Subtype.ext
    funext q
    by_cases hqc : q = c
    · rw [hqc]; exact e1
    · by_cases hqj : q = j
      · rw [hqj]; exact e2
      · rw [hb1 q hqc hqj, hb1' q hqc hqj]
  set T := B.image ψ with hT
  have hTcard : T.card = B.card := Finset.card_image_of_injOn hψ
  have hoff : OffDiag T := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, hb2, hb3⟩ := hB b hb
    intro hxx
    have := hg _ hb2 _ hb3 hxx
    exact hcj (b.property this)
  have hw := weight_le_profile (m + 1) (by omega) T hoff (by rw [hTcard]; simpa using hcard)
  rw [hTcard] at hw
  rw [hT, weight_image B ψ hψ] at hw
  have hin : (inner2 B : ℤ) + 2 * B.card ≤
      ∑ b ∈ B, ((rowMates B ψ b : ℤ) + (colMates B ψ b : ℤ)) := by
    have key : ∀ b ∈ B, (nbrs b ∩ B).card + 2 ≤ rowMates B ψ b + colMates B ψ b := by
      intro b hb
      have hsub : nbrs b ∩ B ⊆ ((B.filter fun b' => (ψ b').1 = (ψ b).1).erase b) ∪
          ((B.filter fun b' => (ψ b').2 = (ψ b).2).erase b) := by
        intro w hw
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hw
        have hadj := mem_nbrs.mp h1
        have hne : w ≠ b := fun h => arr_adjacent_irrefl b (h ▸ hadj)
        rcases adj_agree_c_or_j hadj hcj with h | h
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr
            ⟨h2, by simp only [ψ]; rw [h]⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr
            ⟨h2, by simp only [ψ]; rw [h]⟩⟩)
      have hv1 : b ∈ B.filter fun b' => (ψ b').1 = (ψ b).1 := Finset.mem_filter.mpr ⟨hb, rfl⟩
      have hv2 : b ∈ B.filter fun b' => (ψ b').2 = (ψ b).2 := Finset.mem_filter.mpr ⟨hb, rfl⟩
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem hv2] at this
      have p1 := Finset.card_pos.mpr ⟨b, hv1⟩
      have p2 := Finset.card_pos.mpr ⟨b, hv2⟩
      unfold rowMates colMates
      omega
    have hsum : ∑ b ∈ B, (((nbrs b ∩ B).card : ℤ) + 2) ≤
        ∑ b ∈ B, ((rowMates B ψ b : ℤ) + (colMates B ψ b : ℤ)) :=
      Finset.sum_le_sum fun b hb => by exact_mod_cast key b hb
    have hl : (inner2 B : ℤ) + 2 * B.card = ∑ b ∈ B, (((nbrs b ∩ B).card : ℤ) + 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      unfold inner2
      push_cast
      ring
    linarith
  linarith

/-- **The `a = m + 1` grid bound.**  Under the embedding hypotheses, a set `B` of
`b = m + 1 + t` words (`1 ≤ t ≤ m - 2`) has `2e(B) ≤ m² - m + t² + 3t + 2`, which is at most
`P(b) - 2 - 2(m - 2 - t)` where `P(b) = m(m+1) + t(t+1)`. -/
theorem inner2_le_grid_bound (m t : ℕ) (hm : 4 ≤ m) (ht : 1 ≤ t) (htm : t + 2 ≤ m)
    (B : Finset (ArrVertex n (k + 2))) (c j : Fin (k + 2)) (hcj : c ≠ j)
    (u : Fin (k + 2) → Fin n) (F : Finset (Fin n)) (hF : F.card = m + 1)
    (hB : ∀ b ∈ B, (∀ q, q ≠ c → q ≠ j → b.val q = u q) ∧ b.val c ∈ F ∧ b.val j ∈ F)
    (hcard : B.card = m + 1 + t) :
    (inner2 B : ℤ) ≤ (m : ℤ) ^ 2 - m + t ^ 2 + 3 * t + 2 := by
  have h1 := inner2_add_le_grid_profile m hm B c j hcj u F hF hB
    (by rw [hcard]; nlinarith)
  rw [hcard] at h1
  have h2 : A2Profile.profile (m + 1) (m + 1 + t) =
      gq ((m + 1 : ℕ) : ℤ) 1 ((t : ℤ) + 1) := by
    apply A2Profile.profile_eq (m + 1) (m + 1 + t) (by omega) 1 ((t : ℤ) + 1) (by norm_num)
      (by positivity) (by push_cast; omega)
    push_cast; ring
  rw [h2] at h1
  unfold gq at h1
  have h3 : min ((t : ℤ) + 1) (((m + 1 : ℕ) : ℤ) - 1 - 1) = (t : ℤ) + 1 := by
    apply min_eq_left
    push_cast
    omega
  rw [h3] at h1
  push_cast at h1
  nlinarith

end Embedding

end Arrangement.ThirdRowGrid
