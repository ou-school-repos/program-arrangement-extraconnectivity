import Experimental.A105ProfileClosureResearch
import Arrangement.A105PairBoundary
import Mathlib.Tactic

namespace Arrangement
open Finset
noncomputable section
open Classical

/-- The pair-root cap also bounds the exact distance-three layer.  The source
cap counts all points at distance at least three, so this subset step is the
interface needed when combining it with `boundary_layer3_ge`. -/
theorem pair_root_exact_layer3_cap
    (u v : ArrVertex 9 4) (huv : arr_adjacent u v)
    (Q : Finset (ArrVertex 9 4)) (k c : ℕ)
    (hPairCard : (({u, v} : Finset (ArrVertex 9 4)) ∩ Q).card = k)
    (hBoundaryCard : ((Arrangement.A105.externalBoundaryPair u v) ∩ Q).card = c) :
    (Q.filter fun w => Arrangement.dd u w = 3).card ≤ Q.card - (k + c) := by
  have hsub : Q.filter (fun w => Arrangement.dd u w = 3) ⊆
      Q.filter (fun w => 3 ≤ Arrangement.dd u w) := by
    intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).1, by omega⟩
  exact (card_le_card hsub).trans
    (Arrangement.A105.pair_root_layer3_cap u v huv Q k c hPairCard hBoundaryCard)

/-- Combine the pair-root cap with the layer-three Bonferroni shadow: after
accounting for all `Q`-points that could occupy `L₃`, this much of the
two-layer shadow must remain in the external boundary of `Q`. -/
theorem pair_root_layer3_boundary_surplus
    (u v : ArrVertex 9 4) (huv : arr_adjacent u v)
    (Q : Finset (ArrVertex 9 4)) (k c : ℕ)
    (hPairCard : (({u, v} : Finset (ArrVertex 9 4)) ∩ Q).card = k)
    (hBoundaryCard : ((Arrangement.A105.externalBoundaryPair u v) ∩ Q).card = c) :
    let L2 := Finset.univ.filter fun y : ArrVertex 9 4 => Arrangement.dd u y = 2
    let L3 := Finset.univ.filter fun z : ArrVertex 9 4 => Arrangement.dd u z = 3
    10 * (Q ∩ L2).card - Nat.choose (Q ∩ L2).card 2 - (Q.card - (k + c)) ≤
      (Arrangement.A105Outside.edgeBoundary Q ∩ L3).card := by
  classical
  let L2 : Finset (ArrVertex 9 4) :=
    Finset.univ.filter fun y => Arrangement.dd u y = 2
  let L3 : Finset (ArrVertex 9 4) :=
    Finset.univ.filter fun z => Arrangement.dd u z = 3
  have hshadow := Arrangement.A105Outside.boundary_layer3_ge u Q
  change 10 * (Q ∩ L2).card - Nat.choose (Q ∩ L2).card 2 - (Q ∩ L3).card ≤
    (Arrangement.A105Outside.edgeBoundary Q ∩ L3).card at hshadow
  have hcap := pair_root_exact_layer3_cap u v huv Q k c hPairCard hBoundaryCard
  have hcap' : (Q ∩ L3).card ≤ Q.card - (k + c) := by
    simpa [L3, Finset.inter_comm] using hcap
  change 10 * (Q ∩ L2).card - Nat.choose (Q ∩ L2).card 2 -
      (Q.card - (k + c)) ≤ (Arrangement.A105Outside.edgeBoundary Q ∩ L3).card
  omega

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
