import Arrangement.ExtraConnectivity
import Arrangement.SliceIdentityResearch

/-!
# Generic remainder lemmas for the fiber-cascade program

These lemmas are unconditional graph-level infrastructure. They do not
instantiate the arrangement-specific slice bounds needed for the proposed
three-level cascade.
-/

namespace Arrangement.FiberCascadeResearch

open Arrangement.ExtraConnectivity
open Arrangement.StarCut
open Finset

variable {n k : ℕ}

/-- The external boundary of the vertices outside a surviving component lies
inside the deleted fault set. -/
theorem extSet_remainder_subset_faults (F : Finset (ArrVertex n (k + 1)))
    (z : ArrVertex n (k + 1)) :
    extSet
        ((Finset.univ \ F) \ componentIn (Finset.univ \ F) z) ⊆ F := by
  classical
  let T := Finset.univ \ F
  let C := componentIn T z
  let Rem := T \ C
  intro w hw
  have hwExt := mem_extSet_iff.mp hw
  by_contra hwF
  have hwT : w ∈ T := by
    simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact hwF
  have hwC : w ∈ C := by
    by_contra hwNotC
    have : w ∈ Rem := by
      exact Finset.mem_sdiff.mpr ⟨hwT, hwNotC⟩
    exact hwExt.1 this
  obtain ⟨v, hvRem, hadj⟩ := hwExt.2
  have hvT : v ∈ T := (Finset.mem_sdiff.mp hvRem).1
  have hvNotC : v ∉ C := (Finset.mem_sdiff.mp hvRem).2
  have hwReach : ReachIn T z w := (Finset.mem_filter.mp hwC).2
  have hvReach : ReachIn T z v :=
    hwReach.trans (ReachIn.single hwT hvT (Arrangement.arr_adjacent_symm hadj))
  have hvC : v ∈ C := Finset.mem_filter.mpr ⟨hvT, hvReach⟩
  exact hvNotC hvC

/-- Consequently, the remainder's external boundary is no larger than the
fault set. -/
theorem external_neighbors_remainder_le (F : Finset (ArrVertex n (k + 1)))
    (z : ArrVertex n (k + 1)) :
    external_neighbors
        ((Finset.univ \ F) \ componentIn (Finset.univ \ F) z) ≤ F.card := by
  rw [external_neighbors_eq_card_extSet]
  exact Finset.card_le_card (extSet_remainder_subset_faults F z)

/-- Reduce a coarse component-remainder bound using a profile lower bound on
every possible remainder set in the intervening size range. -/
theorem slash_largeComponentRemainder {F : Finset (ArrVertex n (k + 1))}
    {gSmall gLarge : ℕ}
    (hraw : HasLargeComponentRemainder F gLarge)
    (hprof : ∀ S : Finset (ArrVertex n (k + 1)),
      gSmall < S.card → S.card ≤ gLarge →
        F.card < external_neighbors S) :
    HasLargeComponentRemainder F gSmall := by
  classical
  rcases hraw with hconn | ⟨z, hz, hlarge⟩
  · exact Or.inl hconn
  · refine Or.inr ⟨z, hz, ?_⟩
    let Rem := (Finset.univ \ F) \ componentIn (Finset.univ \ F) z
    by_contra hnot
    have hsmall : gSmall < Rem.card := Nat.lt_of_not_ge hnot
    have hlarge' : Rem.card ≤ gLarge := by simpa [Rem] using hlarge
    have hstrict := hprof Rem hsmall hlarge'
    have hboundary : external_neighbors Rem ≤ F.card := by
      simpa [Rem] using external_neighbors_remainder_le F z
    omega

end Arrangement.FiberCascadeResearch
