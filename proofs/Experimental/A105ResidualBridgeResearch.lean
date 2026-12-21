import Experimental.A105ProfileClosureResearch
import Mathlib.Tactic

namespace Arrangement
open Finset
noncomputable section
open Classical

/-- Any `R=26` set in `A(10,5)` either has a plain-checkable sorted slice
target (already closed) or lies in the formal residual case. -/
theorem external_neighbors_ge_298_of_closedAll_or_residual
    (S : Finset (ArrVertex 10 5)) (hS : S.card = 26)
    (hres : (∀ a : ℕ,
      (a, sortedSliceList 9 (fun s : Fin 10 => (sliceAt S s).card)) ∉
        closedTargetsAll) →
      298 ≤ external_neighbors S) :
    298 ≤ external_neighbors S := by
  let target := sortedSliceList 9 (fun s : Fin 10 => (sliceAt S s).card)
  by_cases hclosed : ∃ a : ℕ, (a, target) ∈ closedTargetsAll
  · obtain ⟨a, ha⟩ := hclosed
    exact plain_state_closedAll_ge_298 S hS a target ha rfl
  · apply hres
    intro a ha
    exact hclosed ⟨a, ha⟩

/-- Conditional profile lower bound: if every residual `R=26` slice target
outside the plain-checkable list has external boundary at least `298`, then
`Φ_{10,5}(26) ≥ 298`. -/
theorem boundary_profile_26_10_5_ge_298_of_residual
    (hres : ∀ S : Finset (ArrVertex 10 5), S.card = 26 →
      (∀ a : ℕ,
        (a, sortedSliceList 9 (fun s : Fin 10 => (sliceAt S s).card)) ∉
          closedTargetsAll) →
      298 ≤ external_neighbors S) :
    298 ≤ boundary_profile 26 10 5 := by
  have hex : ∃ V : Finset (ArrVertex 10 5), V.card = 26 := by
    apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  obtain ⟨S, hS, hprof⟩ := boundary_profile_attained hex
  have hge := external_neighbors_ge_298_of_closedAll_or_residual S hS (hres S hS)
  rw [hprof] at hge
  exact hge

end

end Arrangement
