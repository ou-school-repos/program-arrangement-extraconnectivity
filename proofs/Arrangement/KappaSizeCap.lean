import Arrangement.ExtraConnectivity
import Arrangement.HullSliceRecurrence

/-!
# Size cap for the surviving component of a `g`-extra cut (`k ≥ 1`)

Two disjoint non-adjacent vertex sets of `A(n,k)` have disjoint `(k−1)`-root
sets in every coordinate (`k=2` special case: `k2_disjoint_projections`).  So the
total root count of two non-adjacent components is at most `Σ_p R_p`, where `R_p`
is the number of all `(k−1)`-roots.  Combined with the defect bound
`U(C) ≥ k|C| − E(|C|)` this caps the smaller component.
-/

namespace Arrangement.ExtraConnectivity

open Arrangement Arrangement.StarCut Finset

variable {n k : ℕ}

lemma adjacent_of_agree_off {c d : ArrVertex n k} (p : Fin k) (hne : c ≠ d)
    (hagree : ∀ q : Fin k, q ≠ p → c.1 q = d.1 q) : arr_adjacent c d := by
  classical
  unfold arr_adjacent
  have hp : c.1 p ≠ d.1 p := by
    intro h
    apply hne
    apply Subtype.ext
    funext q
    by_cases hq : q = p
    · rw [hq]; exact h
    · exact hagree q hq
  have : (Finset.univ.filter (fun r : Fin k => c.val r ≠ d.val r)) = {p} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hr; by_contra hrp; exact hr (hagree r hrp)
    · intro hr; rw [hr]; exact hp
  rw [this]; simp

/-- Disjoint non-adjacent sets have disjoint root sets in every coordinate. -/
lemma disjoint_roots_of_nonadjacent (C D : Finset (ArrVertex n k)) (hCD : Disjoint C D)
    (hna : ∀ c ∈ C, ∀ d ∈ D, ¬ arr_adjacent c d) (p : Fin k) :
    Disjoint (C.image (fun v => drop_pos v p)) (D.image (fun v => drop_pos v p)) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨d, hd, hcd⟩ := Finset.mem_image.1 hx'
  have hne : c ≠ d := fun h => Finset.disjoint_left.mp hCD hc (h ▸ hd)
  apply hna c hc d hd
  apply adjacent_of_agree_off p hne
  intro q hq
  exact (congrFun hcd ⟨q, hq⟩).symm

/-- Total root counts of two disjoint non-adjacent sets fit in the root universe. -/
lemma sum_unique_roots_add_le (C D : Finset (ArrVertex n k)) (hCD : Disjoint C D)
    (hna : ∀ c ∈ C, ∀ d ∈ D, ¬ arr_adjacent c d) :
    sum_unique_roots C + sum_unique_roots D ≤
      ∑ p : Fin k, ((Finset.univ : Finset (ArrVertex n k)).image (fun v => drop_pos v p)).card := by
  classical
  rw [sum_unique_roots_eq_sum, sum_unique_roots_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  unfold unique_roots
  rw [← Finset.card_union_of_disjoint (disjoint_roots_of_nonadjacent C D hCD hna p)]
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 h
    exact Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 h
    exact Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩

/-- **Size cap.** Every `g`-extra cut contains the boundary of a component `C` with
`g+1 ≤ |C|` and `2(k|C| − E|C|) ≤ Σ_p R_p` (written without subtraction). -/
theorem gExtraCut_size_cap {g : ℕ} {F : Finset (ArrVertex n k)} (hcut : IsGExtraCut F g) :
    ∃ C : Finset (ArrVertex n k), g + 1 ≤ C.card ∧ boundary C ⊆ F ∧
      2 * (C.card * k) ≤ 2 * E_seq C.card +
        ∑ p : Fin k, ((Finset.univ : Finset (ArrVertex n k)).image
          (fun v => drop_pos v p)).card := by
  classical
  obtain ⟨x, hx, y, hy, hsep⟩ := hcut.1
  let T := Finset.univ \ F
  let Cx := componentIn T x
  let Cy := componentIn T y
  have hdisj : Disjoint Cx Cy := by
    rw [Finset.disjoint_left]
    intro z hzCx hzCy
    exact hsep ((Finset.mem_filter.mp hzCx).2.trans (ReachIn.symm (Finset.mem_filter.mp hzCy).2))
  have hna : ∀ c ∈ Cx, ∀ d ∈ Cy, ¬ arr_adjacent c d := by
    intro c hc d hd hadj
    have hcT : c ∈ T := (Finset.mem_filter.mp hc).1
    have hdT : d ∈ T := (Finset.mem_filter.mp hd).1
    exact hsep (((Finset.mem_filter.mp hc).2.trans (ReachIn.single hcT hdT hadj)).trans
      (ReachIn.symm (Finset.mem_filter.mp hd).2))
  have hsum := sum_unique_roots_add_le Cx Cy hdisj hna
  have hx' := sum_unique_roots_lower_bound Cx.card Cx rfl
  have hy' := sum_unique_roots_lower_bound Cy.card Cy rfl
  by_cases hs : sum_unique_roots Cx ≤ sum_unique_roots Cy
  · exact ⟨Cx, hcut.2 x hx, boundary_component_subset_cut F hx, by omega⟩
  · exact ⟨Cy, hcut.2 y hy, boundary_component_subset_cut F hy, by omega⟩

end Arrangement.ExtraConnectivity
