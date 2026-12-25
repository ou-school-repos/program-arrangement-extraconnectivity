import Mathlib

/-!
# K = 3: the slice boundary in the rook graph

For a slice `Q ⊆ P` (both subsets of a 2D grid), `rookBoundary P Q` is the set of
points of `P \ Q` sharing a row or a column with a point of `Q`.  Inclusion-exclusion:
`|∂Q| + |Q| = |P ∩ rowsQ| + |P ∩ colsQ| - |P ∩ rowsQ ∩ colsQ|`
(`rowsQ`, `colsQ` = points of the grid in a row/column hit by `Q`).
Matches the C++ check `src/lq_rook_check.cpp`.
-/

namespace Arrangement

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Points of `P` outside `Q` sharing a row or a column with `Q`. -/
def rookBoundary (P Q : Finset (α × β)) : Finset (α × β) :=
  P.filter fun y => y ∉ Q ∧ ((∃ u ∈ Q, u.1 = y.1) ∨ ∃ u ∈ Q, u.2 = y.2)

/-- Points of `P` whose row is hit by `Q`. -/
def rowHit (P Q : Finset (α × β)) : Finset (α × β) :=
  P.filter fun y => ∃ u ∈ Q, u.1 = y.1

/-- Points of `P` whose column is hit by `Q`. -/
def colHit (P Q : Finset (α × β)) : Finset (α × β) :=
  P.filter fun y => ∃ u ∈ Q, u.2 = y.2

theorem rookBoundary_card_add (P Q : Finset (α × β)) (hQ : Q ⊆ P) :
    (rookBoundary P Q).card + Q.card = (rowHit P Q).card + (colHit P Q).card
      - (rowHit P Q ∩ colHit P Q).card := by
  have hunion : rowHit P Q ∪ colHit P Q = rookBoundary P Q ∪ Q := by
    ext y
    simp only [rowHit, colHit, rookBoundary, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hy, h⟩ | ⟨hy, h⟩)
      · by_cases hq : y ∈ Q
        · exact Or.inr hq
        · exact Or.inl ⟨hy, hq, Or.inl h⟩
      · by_cases hq : y ∈ Q
        · exact Or.inr hq
        · exact Or.inl ⟨hy, hq, Or.inr h⟩
    · rintro (⟨hy, -, h | h⟩ | hq)
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
      · exact Or.inl ⟨hQ hq, ⟨y, hq, rfl⟩⟩
  have hdisj : Disjoint (rookBoundary P Q) Q := by
    rw [Finset.disjoint_left]
    intro y hy
    simp only [rookBoundary, Finset.mem_filter] at hy
    exact hy.2.1
  have h1 := Finset.card_union_add_card_inter (rowHit P Q) (colHit P Q)
  rw [hunion, Finset.card_union_of_disjoint hdisj] at h1
  omega

theorem rookBoundary_card_le (P Q : Finset (α × β)) (hQ : Q ⊆ P) :
    (rookBoundary P Q).card ≤ P.card - Q.card := by
  have hsub : rookBoundary P Q ⊆ P \ Q := by
    intro y hy
    simp only [rookBoundary, Finset.mem_filter] at hy
    exact Finset.mem_sdiff.mpr ⟨hy.1, hy.2.1⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_sdiff_of_subset hQ] at this

end Arrangement
