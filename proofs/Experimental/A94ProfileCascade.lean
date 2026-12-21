import Experimental.SliceCascade

/-!
# A profile consequence of the `A(9,4)` fault cascade

The finite cascade proves that every deletion of at most 106 vertices leaves a
component with at most 21 vertices outside it. Consequently, sets of sizes
22 through 1512 in `A(9,4)` have external boundary at least 107.
-/

namespace Arrangement.Cascade

open Arrangement
open Arrangement.StarCut
open Arrangement.ExtraConnectivity
open Finset

noncomputable section
open Classical

set_option maxHeartbeats 5000000 in
theorem boundary_profile_A94_ge_107_of_range {r : ℕ}
    (hrlo : 22 ≤ r) (hrhi : r ≤ 1512) :
    107 ≤ boundary_profile r 9 4 := by
  by_contra hnot
  have hex : ∃ S : Finset (ArrVertex 9 4), S.card = r := by
    have hu : (Finset.univ : Finset (ArrVertex 9 4)).card = 3024 := by
      rw [Finset.card_univ, card_arrVertex_eq]
      norm_num [Nat.descFactorial]
    have hcard : r ≤ (Finset.univ : Finset (ArrVertex 9 4)).card := by omega
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨S, hScard⟩
  obtain ⟨S, hScard, hSbd⟩ := boundary_profile_attained hex
  have hprof : boundary_profile r 9 4 < 107 := Nat.lt_of_not_ge hnot
  have hbd106 : external_neighbors S ≤ 106 := by rw [hSbd]; omega
  let F := extBoundarySet S
  have hFcard : F.card = external_neighbors S :=
    (external_neighbors_eq_card_extBoundarySet S).symm
  obtain ⟨z, hz, hrem⟩ := a94_cascade_data F (by rw [hFcard]; exact hbd106)
  let T := Finset.univ \ F
  let G := componentIn T z
  have htotal : (Finset.univ : Finset (ArrVertex 9 4)).card = 3024 := by
    rw [Finset.card_univ, card_arrVertex_eq]
    norm_num [Nat.descFactorial]
  have hTcard : T.card = 3024 - F.card := by
    dsimp [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), htotal]
  have hGsub : G ⊆ T := fun _ hx => (Finset.mem_filter.mp hx).1
  have hGcard : G.card + (remSet F z).card = T.card := by
    have hremEq : remSet F z = T \ G := rfl
    rw [hremEq, Finset.card_sdiff_of_subset hGsub]
    have hGle : G.card ≤ T.card := Finset.card_le_card hGsub
    omega
  have hFile : F.card ≤ 106 := by rw [hFcard]; exact hbd106
  have hGbig : 1512 < G.card := by
    have hremle : (remSet F z).card ≤ 21 := hrem.1
    omega
  have hSsubT : S ⊆ T := by
    intro x hxS
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hxF
    exact (Finset.mem_filter.mp hxF).2.1 hxS
  let O := T \ S
  have hTsplit : T = O ∪ S := by
    apply Finset.Subset.antisymm
    · intro x hxT
      by_cases hxS : x ∈ S
      · exact Finset.mem_union.mpr (Or.inr hxS)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hxT, hxS⟩))
    · intro x hx
      rcases Finset.mem_union.mp hx with hxO | hxS
      · exact (Finset.mem_sdiff.mp hxO).1
      · exact hSsubT hxS
  have hno : ∀ x ∈ O, ∀ y ∈ S, ¬ arr_adjacent x y := by
    intro x hxO y hyS hadj
    have hxF : x ∈ F := by
      change x ∈ Finset.univ.filter (fun w => w ∉ S ∧ ∃ v ∈ S, arr_adjacent v w)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(Finset.mem_sdiff.mp hxO).2, ⟨y, hyS, adj_symm hadj⟩⟩
    have hxT : x ∈ T := (Finset.mem_sdiff.mp hxO).1
    have hxnotF : x ∉ F := (Finset.mem_sdiff.mp hxT).2
    exact hxnotF hxF
  have hreach_stays_S : ∀ {x y : ArrVertex 9 4}, x ∈ S → ReachIn T x y → y ∈ S := by
    intro x y hx hreach
    exact ReachIn.stays_right hTsplit hno hx hreach
  have hSsubRem : S ⊆ remSet F z := by
    intro x hxS
    have hxT : x ∈ T := hSsubT hxS
    by_cases hxG : x ∈ G
    · have hzreach : ReachIn T z x := (Finset.mem_filter.mp hxG).2
      have hGsubS : G ⊆ S := by
        intro y hyG
        have hxy : ReachIn T x y :=
          (ReachIn.symm hzreach).trans (Finset.mem_filter.mp hyG).2
        exact hreach_stays_S hxS hxy
      have hGleS : G.card ≤ S.card := Finset.card_le_card hGsubS
      rw [hScard] at hGleS
      omega
    · exact Finset.mem_sdiff.mpr ⟨hxT, hxG⟩
  have hSle21 : S.card ≤ 21 := (Finset.card_le_card hSsubRem).trans hrem.1
  omega

end
end Arrangement.Cascade
