import Arrangement.A105PairBoundary
import Arrangement.A105OutsideRootLayer
import Mathlib.Tactic

namespace Arrangement
open Finset
noncomputable section
open Classical

/-- The pair endpoints and the pair boundary are disjoint. Splitting both
across the disjoint pool pieces `Q` and `X` gives the accounting inequality
used by the residual bridge. -/
lemma pair_pool_accounting
    {α : Type*} [DecidableEq α]
    (T B P Q X : Finset α) (x k cP cQ : ℕ)
    (hX : X.card = x)
    (hPX : P = Q ∪ X) (hQX : Disjoint Q X)
    (hTP : T ⊆ P) (hT : T.card = 2)
    (hTB : Disjoint T B)
    (hk : (T ∩ Q).card = k)
    (hcP : (B ∩ P).card = cP) (hcQ : (B ∩ Q).card = cQ) :
    cP + (2 - k) ≤ cQ + x := by
  let TX := T ∩ X
  let BX := B ∩ X
  have hTsplit : T = (T ∩ Q) ∪ TX := by
    ext z
    constructor
    · intro hz
      have hzP := hTP hz
      rw [hPX] at hzP
      rcases mem_union.mp hzP with hzQ | hzX
      · exact mem_union_left _ (mem_inter.mpr ⟨hz, hzQ⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hz, hzX⟩)
    · intro hz
      rcases mem_union.mp hz with hzQ | hzX
      · exact (mem_inter.mp hzQ).1
      · exact (mem_inter.mp hzX).1
  have hTQX : Disjoint (T ∩ Q) TX := by
    rw [disjoint_left]
    intro z hzQ hzX
    exact (Finset.disjoint_left.mp hQX) (mem_inter.mp hzQ).2 (mem_inter.mp hzX).2
  have hTXcard : TX.card = 2 - k := by
    have hsum := card_union_of_disjoint hTQX
    rw [← hTsplit, hT, hk] at hsum
    omega
  have hBsplit : B ∩ P = (B ∩ Q) ∪ BX := by
    rw [hPX]
    ext z
    simp only [mem_inter, mem_union, BX]
    tauto
  have hBQX : Disjoint (B ∩ Q) BX := by
    rw [disjoint_left]
    intro z hzQ hzX
    exact (Finset.disjoint_left.mp hQX) (mem_inter.mp hzQ).2 (mem_inter.mp hzX).2
  have hBcard : cP = cQ + BX.card := by
    rw [← hcP, hBsplit, card_union_of_disjoint hBQX, hcQ]
  have hTXBX : Disjoint TX BX := by
    rw [disjoint_left]
    intro z hzT hzB
    exact (Finset.disjoint_left.mp hTB) (mem_inter.mp hzT).1 (mem_inter.mp hzB).1
  have hTXBXsub : TX ∪ BX ⊆ X := by
    intro z hz
    rcases mem_union.mp hz with hzT | hzB
    · exact (mem_inter.mp hzT).2
    · exact (mem_inter.mp hzB).2
  have hmass : TX.card + BX.card ≤ x := by
    calc
      TX.card + BX.card = (TX ∪ BX).card := (card_union_of_disjoint hTXBX).symm
      _ ≤ X.card := card_le_card hTXBXsub
      _ = x := hX
  rw [hBcard, ← hTXcard]
  omega

/-- Pool accounting yields the endpoint/boundary mass needed by the pair-root
cap. No endpoint-in-`Q` condition is used. -/
theorem pair_pool_absorbed_lower
    (u v : ArrVertex 9 4) (huv : arr_adjacent u v)
    (Q P X : Finset (ArrVertex 9 4)) (a x e : ℕ)
    (hPcard : P.card = a + x)
    (hXcard : X.card = x) (hP36 : P.card ≤ 36)
    (hPX : P = Q ∪ X) (hQX : Disjoint Q X)
    (hPairP : ({u, v} : Finset (ArrVertex 9 4)) ⊆ P)
    (hPairBoundaryFloor : 34 ≤ (Arrangement.A105.externalBoundaryPair u v).card)
    (hOutsideBudget :
      (Arrangement.A105.externalBoundaryPair u v \ P).card ≤ 36 - P.card + e)
    : a - e ≤ (Arrangement.A105.externalBoundaryPair u v ∩ Q).card +
      (({u, v} : Finset (ArrVertex 9 4)) ∩ Q).card := by
  let T : Finset (ArrVertex 9 4) := {u, v}
  let B := Arrangement.A105.externalBoundaryPair u v
  let k := (T ∩ Q).card
  let cQ := (B ∩ Q).card
  let cP := (B ∩ P).card
  have huNeV : u ≠ v := by
    intro h
    subst v
    exact Arrangement.EdgeConnectivity.arr_adjacent_irrefl u huv
  have hTcard : T.card = 2 := by simp [T, huNeV]
  have hTB : Disjoint T B := by
    rw [Finset.disjoint_left]
    intro z hzT hzB
    exact (Finset.mem_filter.mp hzB).2.1 (by simpa [T] using hzT)
  have hsplit : B.card = (B \ P).card + cP := by
    dsimp [cP, B]
    exact (Finset.card_sdiff_add_card_inter
      (Arrangement.A105.externalBoundaryPair u v) P).symm
  have hcPlower : P.card - 2 - e ≤ cP := by
    have houtAdd : (B \ P).card + P.card ≤ 36 + e := by
      calc
        (B \ P).card + P.card ≤ (36 - P.card + e) + P.card :=
          Nat.add_le_add_right hOutsideBudget P.card
        _ = (36 - P.card + P.card) + e := by omega
        _ = 36 + e := by rw [Nat.sub_add_cancel hP36]
    have hsumlow : 34 ≤ (B \ P).card + cP := by
      rw [hsplit] at hPairBoundaryFloor
      exact hPairBoundaryFloor
    have hneed : P.card ≤ cP + 2 + e := by omega
    omega
  have haccount := pair_pool_accounting T B P Q X x k cP cQ
    hXcard hPX hQX hPairP hTcard hTB rfl rfl rfl
  have hkc : a - e ≤ cQ + k := by
    rw [hPcard] at hcPlower hP36
    omega
  exact hkc

/-- A small outside-pool excess forces the pair-root layer cap for either
endpoint, even when neither or only one endpoint belongs to the large slice.
The cancellation is the cardinality identity `cP + 2-k ≤ cQ+x`. -/
theorem pair_root_layer3_cap_of_pool_budget_general
    (u v : ArrVertex 9 4) (huv : arr_adjacent u v)
    (Q P X : Finset (ArrVertex 9 4)) (a x e : ℕ)
    (hQcard : Q.card = a) (hPcard : P.card = a + x)
    (hXcard : X.card = x) (hP36 : P.card ≤ 36)
    (hPX : P = Q ∪ X) (hQX : Disjoint Q X)
    (hPairP : ({u, v} : Finset (ArrVertex 9 4)) ⊆ P)
    (hPairBoundaryFloor : 34 ≤ (Arrangement.A105.externalBoundaryPair u v).card)
    (hOutsideBudget :
      (Arrangement.A105.externalBoundaryPair u v \ P).card ≤ 36 - P.card + e)
    (he : e ≤ 1) :
    (Q.filter fun w => 3 ≤ Arrangement.dd u w).card ≤ e := by
  let T : Finset (ArrVertex 9 4) := {u, v}
  let B := Arrangement.A105.externalBoundaryPair u v
  let k := (T ∩ Q).card
  let cQ := (B ∩ Q).card
  have hkc := pair_pool_absorbed_lower u v huv Q P X a x e hPcard
    hXcard hP36 hPX hQX hPairP hPairBoundaryFloor hOutsideBudget
  have hkc0 : a - e ≤ cQ + k := by simpa [B, T, cQ, k] using hkc
  have hPairCard : (T ∩ Q).card = k := rfl
  have hBoundaryCard : (B ∩ Q).card = cQ := rfl
  have hcap := Arrangement.A105.pair_root_layer3_cap u v huv Q k cQ
    hPairCard hBoundaryCard
  rw [hQcard] at hcap
  omega

/-- The pair's external boundary is unchanged when its endpoints are swapped. -/
lemma externalBoundaryPair_comm (u v : ArrVertex 9 4) :
    Arrangement.A105.externalBoundaryPair v u =
      Arrangement.A105.externalBoundaryPair u v := by
  have hp : ({u, v} : Finset (ArrVertex 9 4)) = {v, u} := by
    ext z
    simp [or_comm]
  unfold Arrangement.A105.externalBoundaryPair
  rw [hp]

/-- A pair with excess at most one caps the far layer from both endpoints.
The absorption inequality then selects an endpoint whose degree into `Q` is
large enough for the rooted boundary estimate. -/
theorem pair_pool_good_endpoint
    (u v : ArrVertex 9 4) (huv : arr_adjacent u v)
    (Q P X : Finset (ArrVertex 9 4)) (a x e : ℕ)
    (hQcard : Q.card = a) (hPcard : P.card = a + x)
    (hXcard : X.card = x) (hP36 : P.card ≤ 36)
    (hPX : P = Q ∪ X) (hQX : Disjoint Q X)
    (hPairP : ({u, v} : Finset (ArrVertex 9 4)) ⊆ P)
    (hPairBoundaryFloor : 34 ≤ (Arrangement.A105.externalBoundaryPair u v).card)
    (hOutsideBudget :
      (Arrangement.A105.externalBoundaryPair u v \ P).card ≤ 36 - P.card + e)
    (he : e ≤ 1) :
    ∃ w ∈ ({u, v} : Finset (ArrVertex 9 4)),
      a - e ≤ 2 * (Arrangement.EdgeConnectivity.nbrs w ∩ Q).card ∧
      (Q.filter fun z => 3 ≤ Arrangement.dd w z).card ≤ e := by
  classical
  let T : Finset (ArrVertex 9 4) := {u, v}
  let B := Arrangement.A105.externalBoundaryPair u v
  let k := (T ∩ Q).card
  let c := (B ∩ Q).card
  have hkc := pair_pool_absorbed_lower u v huv Q P X a x e hPcard hXcard
    hP36 hPX hQX hPairP hPairBoundaryFloor hOutsideBudget
  have hkc' : a - e ≤ k + c := by simpa [T, B, k, c, Nat.add_comm] using hkc
  have hpcU : (Q.filter fun z => 3 ≤ Arrangement.dd u z).card ≤ e :=
    pair_root_layer3_cap_of_pool_budget_general u v huv Q P X a x e hQcard
      hPcard hXcard hP36 hPX hQX hPairP hPairBoundaryFloor hOutsideBudget he
  have hBcomm := externalBoundaryPair_comm u v
  have hPairP' : ({v, u} : Finset (ArrVertex 9 4)) ⊆ P := by
    simpa [Finset.pair_comm] using hPairP
  have hFloor' : 34 ≤ (Arrangement.A105.externalBoundaryPair v u).card := by
    rw [hBcomm]
    exact hPairBoundaryFloor
  have hBudget' :
      (Arrangement.A105.externalBoundaryPair v u \ P).card ≤ 36 - P.card + e := by
    rw [hBcomm]
    exact hOutsideBudget
  have hpcV : (Q.filter fun z => 3 ≤ Arrangement.dd v z).card ≤ e :=
    pair_root_layer3_cap_of_pool_budget_general v u (Arrangement.arr_adjacent_symm huv)
      Q P X a x e hQcard hPcard hXcard hP36 hPX hQX hPairP' hFloor' hBudget' he
  let du := (Arrangement.EdgeConnectivity.nbrs u ∩ Q).card
  let dv := (Arrangement.EdgeConnectivity.nbrs v ∩ Q).card
  have hPairCard : (T ∩ Q).card = k := rfl
  have hAbs := Arrangement.A105.pair_boundary_absorption_le u v huv Q du dv k
    (by dsimp [du]) (by dsimp [dv]) hPairCard
  have hDegreeSum : a - e ≤ du + dv := by
    have hkc'' : k + c ≤ du + dv := by
      dsimp [c, B] at hAbs
      omega
    omega
  by_cases hdu : dv ≤ du
  · refine ⟨u, by simp, ?_, hpcU⟩
    dsimp [du]
    omega
  · refine ⟨v, by simp, ?_, hpcV⟩
    dsimp [dv]
    omega

end
end Arrangement
