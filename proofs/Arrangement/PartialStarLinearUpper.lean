/-
  PartialStarLinearUpper.lean
  ==========================
  A general linear-in-volume upper bound for arrangement-graph
  extra-connectivity, using a partial star and a neighborhood union bound.
-/

import Arrangement.FullStarBasic

set_option autoImplicit false

namespace Arrangement.PartialStarLinearUpper

open Arrangement Arrangement.StarCut Arrangement.ExtraConnectivity
open Arrangement.FullStar

variable {n k : ℕ}

private def neighbors (v : ArrVertex n k) : Finset (ArrVertex n k) :=
  Finset.univ.filter (fun w => arr_adjacent v w)

/-- The external boundary of any finite set is covered by the union of the
open neighborhoods of its vertices. -/
theorem boundary_card_le_card_mul_degree (S : Finset (ArrVertex n k)) :
    (boundary S).card ≤ S.card * (k * (n - k)) := by
  classical
  have hsub : boundary S ⊆ S.biUnion neighbors := by
    intro w hw
    simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨_, v, hv, hadj⟩ := hw
    simp only [Finset.mem_biUnion]
    exact ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
  calc
    (boundary S).card ≤ (S.biUnion neighbors).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ S, (neighbors v).card := Finset.card_biUnion_le
    _ = ∑ _v ∈ S, k * (n - k) := by simp [neighbors, card_neighborSet]
    _ = S.card * (k * (n - k)) := by simp

/-- Any requested size up to the closed star size is represented by a partial
star centered at an arbitrary vertex. -/
theorem exists_partialStar_of_card_le_closedStar
    (v : ArrVertex n k) (t : ℕ) (htpos : 1 ≤ t)
    (ht : t ≤ k * (n - k) + 1) :
    ∃ S : Finset (ArrVertex n k), PartialStar v S ∧ S.card = t := by
  classical
  let N := neighbors v
  have hN : N.card = k * (n - k) := card_neighborSet v
  have hsubcard : t - 1 ≤ N.card := by omega
  obtain ⟨U, hU, hUcard⟩ := Finset.exists_subset_card_eq hsubcard
  have hvN : v ∉ N := by
    simp only [N, neighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_adj_self v
  have hvU : v ∉ U := fun h => hvN (hU h)
  refine ⟨insert v U, ?_, ?_⟩
  · constructor
    · simp
    · intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hxU
      · exact Or.inl rfl
      · right
        have hxN : x ∈ N := hU hxU
        simpa [N, neighbors] using hxN
  · rw [Finset.card_insert_of_notMem hvU, hUcard]
    omega

/-- General partial-star upper bound: for `k ≥ 3`, every `g` with
`g+1 ≤ k(n-k)+1` satisfies `kappa_g(A(n,k)) ≤ (g+1)k(n-k)`. -/
theorem kappa_le_linear_partial_star
    (v : ArrVertex n k) (hk : 3 ≤ k) (hkn : k < n) (g : ℕ)
    (hg : g + 1 ≤ k * (n - k) + 1) :
    kappa g n k ≤ ((g + 1) * k * (n - k) : ℕ∞) := by
  obtain ⟨S, hS, hScard⟩ :=
    exists_partialStar_of_card_le_closedStar (n := n) (k := k)
      v (g + 1) (by omega) hg
  have hcut : IsGExtraCut (boundary S) g :=
    star_boundary_isGExtraCut hk hkn hS g (by omega)
  have hle : kappa g n k ≤ ((boundary S).card : ℕ∞) :=
    kappa_le_of_isGExtraCut hcut
  have hb := boundary_card_le_card_mul_degree S
  rw [hScard] at hb
  have hb' : (boundary S).card ≤ (g + 1) * k * (n - k) := by
    simpa [Nat.mul_assoc] using hb
  exact le_trans hle (by exact_mod_cast hb')

end Arrangement.PartialStarLinearUpper
