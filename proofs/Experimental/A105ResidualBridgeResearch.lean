import Experimental.A105ProfileClosureResearch
import Arrangement.A105PairBoundary
import Arrangement.A105OutsideRootLayer
import Mathlib.Tactic

namespace Arrangement
open Finset
noncomputable section
open Classical

/-- Pool accounting cancels the number of pair endpoints already in the
large slice. The hypotheses encode that the pair boundary avoids both pair
endpoints, so at most `x - (2-k)` of its points in the pool lie in `X`. -/
lemma pair_pool_excess_cancel (a x k cP cQ : ℕ)
    (hk : k ≤ 2)
    (hcPlower : a + x - 3 ≤ cP)
    (hcPupper : cP ≤ cQ + x - (2 - k)) :
    a - 1 ≤ cQ + k := by
  omega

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

/-- If a pair lies in the large slice and its outside-pool boundary is within
one of the universal floor `36-|P|`, then at most one point of that slice can
lie at distance at least three from the pair root. -/
theorem pair_root_layer3_cap_of_pool_budget
    (u v : ArrVertex 9 4) (huv : arr_adjacent u v)
    (Q P X : Finset (ArrVertex 9 4)) (a x e : ℕ)
    (hQcard : Q.card = a) (hPcard : P.card = a + x) (hXcard : X.card = x)
    (hP36 : P.card ≤ 36)
    (hPsub : P ⊆ Q ∪ X)
    (hPair : ({u, v} : Finset (ArrVertex 9 4)) ⊆ Q)
    (hPairBoundaryFloor : 34 ≤ (Arrangement.A105.externalBoundaryPair u v).card)
    (hOutsideBudget :
      (Arrangement.A105.externalBoundaryPair u v \ P).card ≤ 36 - P.card + e)
    (he : e ≤ 1) :
    (Q.filter fun w => 3 ≤ Arrangement.dd u w).card ≤ 1 := by
  classical
  let B := Arrangement.A105.externalBoundaryPair u v
  let cQ := (B ∩ Q).card
  let cP := (B ∩ P).card
  have huNeV : u ≠ v := by
    intro h
    subst v
    exact arr_adjacent_irrefl u huv
  have hPairCard : (({u, v} : Finset (ArrVertex 9 4)) ∩ Q).card = 2 := by
    have hEq : ({u, v} : Finset (ArrVertex 9 4)) ∩ Q = {u, v} :=
      Finset.inter_eq_left.mpr hPair
    rw [hEq]
    simp [huNeV]
  have hAbsSub : B ∩ P ⊆ (B ∩ Q) ∪ X := by
    intro z hz
    have hzB := (mem_inter.mp hz).1
    have hzP := (mem_inter.mp hz).2
    rcases Finset.mem_union.mp (hPsub hzP) with hzQ | hzX
    · exact Finset.mem_union_left _ (mem_inter.mpr ⟨hzB, hzQ⟩)
    · exact Finset.mem_union_right _ hzX
  have hcPle : cP ≤ cQ + x := by
    calc
      cP = (B ∩ P).card := rfl
      _ ≤ ((B ∩ Q) ∪ X).card := card_le_card hAbsSub
      _ ≤ (B ∩ Q).card + X.card := Finset.card_union_le _ _
      _ = cQ + x := by rw [hXcard]; rfl
  have hsplit : B.card = (B \ P).card + cP := by
    dsimp [cP, B]
    exact (Finset.card_sdiff_add_card_inter
      (Arrangement.A105.externalBoundaryPair u v) P).symm
  have hOutsideBudget' : (B \ P).card ≤ 36 - P.card + e := by
    simpa [B] using hOutsideBudget
  have hcPlower : P.card - 3 ≤ cP := by
    rw [hsplit] at hPairBoundaryFloor
    omega
  have hcQlower : a - 3 ≤ cQ := by
    rw [hPcard, hXcard] at hcPle
    omega
  have hBoundaryCard : (B ∩ Q).card = cQ := rfl
  have hcap := Arrangement.A105.pair_root_layer3_cap u v huv Q 2 cQ
    hPairCard hBoundaryCard
  rw [hQcard] at hcap
  omega

/-- If at most `x` pair slices use exceptional pool points and at most one
pair spends two or more units of the total slack, some pair fully inside the
large slice spends at most one unit. -/
theorem exists_inside_pair_small_excess
    {ι : Type*} [DecidableEq ι]
    (Pairs Outside Bad : Finset ι) (x : ℕ) (excess : ι → ℕ)
    (hPairs : x + 2 ≤ Pairs.card)
    (hOutsideCard : Outside.card ≤ x) (hBadCard : Bad.card ≤ 1)
    (hSmall : ∀ i ∈ Pairs, i ∉ Bad → excess i ≤ 1) :
    ∃ i ∈ Pairs, i ∉ Outside ∧ excess i ≤ 1 := by
  have hUnionCard : (Outside ∪ Bad).card ≤ x + 1 := by
    calc
      (Outside ∪ Bad).card ≤ Outside.card + Bad.card := Finset.card_union_le _ _
      _ ≤ x + 1 := Nat.add_le_add hOutsideCard hBadCard
  have hnot : ¬ Pairs ⊆ Outside ∪ Bad := by
    intro hsub
    have hle := card_le_card hsub
    omega
  obtain ⟨i, hiPairs, hiNotUnion⟩ := Finset.not_subset.mp hnot
  have hiOutside : i ∉ Outside := by
    intro hi
    exact hiNotUnion (Finset.mem_union_left _ hi)
  have hiBad : i ∉ Bad := by
    intro hi
    exact hiNotUnion (Finset.mem_union_right _ hi)
  exact ⟨i, hiPairs, hiOutside, hSmall i hiPairs hiBad⟩

/-- With total excess at most two, at most one pair can have excess at least
two. -/
lemma card_pairs_with_large_excess_le_one
    {ι : Type*} [DecidableEq ι]
    (Pairs : Finset ι) (excess : ι → ℕ)
    (hbudget : (∑ i ∈ Pairs, excess i) ≤ 2) :
    (Pairs.filter fun i => 2 ≤ excess i).card ≤ 1 := by
  classical
  let Bad := Pairs.filter fun i => 2 ≤ excess i
  have hBadLower : 2 * Bad.card ≤ ∑ i ∈ Bad, excess i := by
    calc
      2 * Bad.card = ∑ _i ∈ Bad, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ Bad, excess i := by
        apply Finset.sum_le_sum
        intro i hi
        exact (mem_filter.mp hi).2
  have hBadSub : Bad ⊆ Pairs := Finset.filter_subset _ _
  have hBadUpper : (∑ i ∈ Bad, excess i) ≤ ∑ i ∈ Pairs, excess i :=
    Finset.sum_le_sum_of_subset_of_nonneg hBadSub (by
      intro i hi hnot
      exact Nat.zero_le _)
  have htwo : 2 * Bad.card ≤ 2 := hBadLower.trans (hBadUpper.trans hbudget)
  have hcard : Bad.card ≤ 1 := by omega
  simpa [Bad] using hcard

/-- Slack at most two, together with at most `x` pairs touched by the
exceptional pool and at least `x+2` pair slices, yields a pair in the large
slice whose excess is at most one. -/
theorem exists_inside_pair_with_excess_le_one
    {ι : Type*} [DecidableEq ι]
    (Pairs Outside : Finset ι) (x : ℕ) (excess : ι → ℕ)
    (hPairs : x + 2 ≤ Pairs.card) (hOutsideCard : Outside.card ≤ x)
    (hbudget : (∑ i ∈ Pairs, excess i) ≤ 2) :
    ∃ i ∈ Pairs, i ∉ Outside ∧ excess i ≤ 1 := by
  let Bad := Pairs.filter fun i => 2 ≤ excess i
  have hBadCard : Bad.card ≤ 1 := by
    simpa [Bad] using card_pairs_with_large_excess_le_one Pairs excess hbudget
  apply exists_inside_pair_small_excess Pairs Outside Bad x excess
    hPairs hOutsideCard hBadCard
  intro i hi hnot
  have hnotLarge : ¬ 2 ≤ excess i := by
    intro hlarge
    exact hnot (Finset.mem_filter.mpr ⟨hi, hlarge⟩)
  omega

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
  have hQL3 : Q ∩ L3 = Q.filter (fun w => Arrangement.dd u w = 3) := by
    ext w
    simp [L3]
  have hcap' : (Q ∩ L3).card ≤ Q.card - (k + c) := by
    rw [hQL3]
    exact hcap
  change 10 * (Q ∩ L2).card - Nat.choose (Q ∩ L2).card 2 -
      (Q.card - (k + c)) ≤ (Arrangement.A105Outside.edgeBoundary Q ∩ L3).card
  omega

/-- A second-layer neighbor of a root cell differs from the root in exactly
the cell coordinate and one other coordinate. -/
lemma rooted_cell_N2_distance_two
    (u : ArrVertex 9 4) (c : Arrangement.Cell u)
    {z : ArrVertex 9 4} (hz : z ∈ Arrangement.N2 u c) :
    Arrangement.dd u z = 2 := by
  obtain ⟨p, hp, hpc, hagree⟩ := Arrangement.N2_struct u c hz
  have hadj : arr_adjacent (Arrangement.cellV u c) z :=
    (mem_filter.mp hz).2.1
  have hpDiff : (Arrangement.cellV u c).val p ≠ z.val p := by
    intro heq
    have hzEq : z = Arrangement.cellV u c := by
      apply Subtype.ext
      funext q
      by_cases hq : q = p
      · subst q
        exact heq.symm
      · exact (hagree q hq).symm
    subst z
    exact arr_adjacent_irrefl (Arrangement.cellV u c) hadj
  have hrootC : u.val c.1.1 ≠ z.val c.1.1 := by
    intro heq
    exact c.2 c.1.1 (heq.trans hpc)
  have hrootP : u.val p ≠ z.val p := by
    have hval : (Arrangement.cellV u c).val p = u.val p := by
      simp [Arrangement.cellV_val, hp]
    rw [← hval]
    exact hpDiff
  have hdiff :
      Finset.univ.filter (fun q : Fin 4 => u.val q ≠ z.val q) = {c.1.1, p} := by
    ext q
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hne
      by_cases hqc : q = c.1.1
      · exact Or.inl hqc
      · by_cases hqp : q = p
        · exact Or.inr hqp
        · have hcell : (Arrangement.cellV u c).val q = u.val q := by
            simp [Arrangement.cellV_val, hqc]
          exact False.elim (hne (hcell.symm.trans (hagree q hqp)))
    · rintro (rfl | rfl)
      · exact hrootC
      · exact hrootP
  unfold Arrangement.dd
  rw [hdiff]
  simp [Ne.symm hp]

/-- Every graph neighbor of `u` is obtained from a unique unused-symbol cell. -/
lemma exists_cellV_eq_of_adjacent
    (u v : ArrVertex 9 4) (h : arr_adjacent u v) :
    ∃ c : Arrangement.Cell u, Arrangement.cellV u c = v := by
  obtain ⟨p, hpSet⟩ := Finset.card_eq_one.mp h
  have hpMem : p ∈ Finset.univ.filter
      (fun q : Fin 4 => u.val q ≠ v.val q) := by
    rw [hpSet]
    simp
  have hdiff := (mem_filter.mp hpMem).2
  have hagree : ∀ q : Fin 4, q ≠ p → u.val q = v.val q := by
    intro q hqp
    by_contra hne
    have hmem : q ∈ Finset.univ.filter
        (fun j : Fin 4 => u.val j ≠ v.val j) := by
      simp only [mem_filter, mem_univ, true_and]
      exact hne
    rw [hpSet] at hmem
    exact hqp (mem_singleton.mp hmem)
  have hfresh : ∀ q : Fin 4, u.val q ≠ v.val p := by
    intro q
    by_cases hqp : q = p
    · subst q
      exact hdiff
    · intro heq
      have hvEq : v.val q = v.val p := (hagree q hqp).symm.trans heq
      exact hqp (v.property hvEq)
  let c : Arrangement.Cell u := ⟨(p, v.val p), hfresh⟩
  refine ⟨c, ?_⟩
  apply Subtype.ext
  funext q
  by_cases hqp : q = p
  · subst q
    simp [Arrangement.cellV_val, c]
  · simp [Arrangement.cellV_val, c, hqp, hagree q hqp]

/-- The cell encoding of a neighbor recovers that neighbor. -/
noncomputable def cellOfNeighbor (u v : ArrVertex 9 4)
    (h : arr_adjacent u v) : Arrangement.Cell u :=
  Classical.choose (exists_cellV_eq_of_adjacent u v h)

lemma cellV_cellOfNeighbor (u v : ArrVertex 9 4) (h : arr_adjacent u v) :
    Arrangement.cellV u (cellOfNeighbor u v h) = v :=
  Classical.choose_spec (exists_cellV_eq_of_adjacent u v h)

/-- The points of `Q` neighboring a root have a cell set of the same size,
and every encoded cell vertex remains in `Q`. -/
lemma root_neighbor_cells (u : ArrVertex 9 4) (Q : Finset (ArrVertex 9 4)) :
    ∃ D : Finset (Arrangement.Cell u),
      D.card = (Arrangement.EdgeConnectivity.nbrs u ∩ Q).card ∧
      ∀ c ∈ D, Arrangement.cellV u c ∈ Q := by
  classical
  let A := Arrangement.EdgeConnectivity.nbrs u ∩ Q
  let f : A → Arrangement.Cell u := fun z =>
    cellOfNeighbor u z.1 (Arrangement.EdgeSmall.mem_nbrs.mp (mem_inter.mp z.property).1)
  let D := A.attach.image f
  refine ⟨D, ?_, ?_⟩
  · have hcard : D.card = A.card := by
      change (A.attach.image f).card = A.card
      rw [Finset.card_image_of_injective]
      · simp
      · intro x y hxy
        apply Subtype.ext
        have hval := congrArg (Arrangement.cellV u) hxy
        simpa only [cellV_cellOfNeighbor] using hval
    simpa [A] using hcard
  · intro c hc
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hc
    have hzAdj : arr_adjacent u z.1 :=
      Arrangement.EdgeSmall.mem_nbrs.mp (mem_inter.mp z.property).1
    rw [cellV_cellOfNeighbor u z.1 hzAdj]
    exact (mem_inter.mp z.property).2

/-- The balanced layer-two shadow forces external boundary points in `L₂`.
The cells themselves are points of `Q`, so every shadow point outside `Q` is
a boundary point. -/
theorem rooted_layer2_boundary_floor
    (u : ArrVertex 9 4) (Q : Finset (ArrVertex 9 4))
    (D : Finset (Arrangement.Cell u))
    (hCellInQ : ∀ c ∈ D, Arrangement.cellV u c ∈ Q) :
    max 0 (Arrangement.BMin 4 5 D.card -
      (Q.filter (fun z : ArrVertex 9 4 => Arrangement.dd u z = 2)).card) ≤
      (Arrangement.A105Outside.edgeBoundary Q ∩
        Finset.univ.filter (fun z : ArrVertex 9 4 => Arrangement.dd u z = 2)).card := by
  classical
  let U := Arrangement.U2 u D
  let L2 := Finset.univ.filter (fun z : ArrVertex 9 4 => Arrangement.dd u z = 2)
  have hshadow' : Arrangement.BMin 4 5 D.card ≤ U.card := by
    simpa [U] using Arrangement.BMin_le_shadow u (by omega) (by omega) D
  have hLayer : U ⊆ L2 := by
    intro z hz
    obtain ⟨c, hcD, hzN2⟩ := Finset.mem_biUnion.mp hz
    have hdist := rooted_cell_N2_distance_two u c hzN2
    exact mem_filter.mpr ⟨mem_univ _, hdist⟩
  have hUQ : (U ∩ Q).card ≤ (Q.filter (fun z : ArrVertex 9 4 =>
      Arrangement.dd u z = 2)).card := by
    apply card_le_card
    intro z hz
    have hzU := (mem_inter.mp hz).1
    have hzQ := (mem_inter.mp hz).2
    have hzL : z ∈ L2 := hLayer hzU
    exact mem_filter.mpr ⟨hzQ, (mem_filter.mp hzL).2⟩
  have hUQsplit : U.card = (U \ Q).card + (U ∩ Q).card := by
    simpa [U] using (card_sdiff_add_card_inter (Arrangement.U2 u D) Q).symm
  have houtside : Arrangement.BMin 4 5 D.card -
      (Q.filter (fun z : ArrVertex 9 4 => Arrangement.dd u z = 2)).card ≤
        (U \ Q).card := by
    have := hshadow'
    omega
  have hsub : U \ Q ⊆ Arrangement.A105Outside.edgeBoundary Q ∩ L2 := by
    intro z hz
    have hzU : z ∈ U := (mem_sdiff.mp hz).1
    have hzNotQ : z ∉ Q := (mem_sdiff.mp hz).2
    obtain ⟨c, hcD, hzN2⟩ := Finset.mem_biUnion.mp hzU
    have hzAdj : arr_adjacent (Arrangement.cellV u c) z :=
      (mem_filter.mp hzN2).2.1
    have hzBoundary : z ∈ Arrangement.A105Outside.edgeBoundary Q := by
      rw [Arrangement.A105Outside.edgeBoundary, mem_filter]
      exact ⟨mem_univ _, hzNotQ, Arrangement.cellV u c, hCellInQ c hcD, hzAdj⟩
    exact mem_inter.mpr ⟨hzBoundary, hLayer hzU⟩
  have hcard : (U \ Q).card ≤
      (Arrangement.A105Outside.edgeBoundary Q ∩ L2).card := card_le_card hsub
  have hnonneg : 0 ≤ (Arrangement.A105Outside.edgeBoundary Q ∩ L2).card := Nat.zero_le _
  exact max_le hnonneg (houtside.trans hcard)

/-- The `L₂` boundary floor stated directly in terms of the root's degree
inside `Q`; `root_neighbor_cells` supplies the exact cell encoding. -/
theorem rooted_layer2_boundary_floor_of_degree
    (u : ArrVertex 9 4) (Q : Finset (ArrVertex 9 4)) :
    max 0 (Arrangement.BMin 4 5 (Arrangement.EdgeConnectivity.nbrs u ∩ Q).card -
      (Q.filter (fun z : ArrVertex 9 4 => Arrangement.dd u z = 2)).card) ≤
      (Arrangement.A105Outside.edgeBoundary Q ∩
        Finset.univ.filter (fun z : ArrVertex 9 4 => Arrangement.dd u z = 2)).card := by
  obtain ⟨D, hDcard, hCellInQ⟩ := root_neighbor_cells u Q
  simpa [hDcard] using rooted_layer2_boundary_floor u Q D hCellInQ

/-- The root's unused neighbors give the exact first-layer contribution. -/
theorem rooted_layer1_boundary_floor
    (u : ArrVertex 9 4) (Q : Finset (ArrVertex 9 4)) (huQ : u ∈ Q) :
    20 - (Arrangement.EdgeConnectivity.nbrs u ∩ Q).card ≤
      (Arrangement.A105Outside.edgeBoundary Q ∩ Arrangement.EdgeConnectivity.nbrs u).card := by
  classical
  let N := Arrangement.EdgeConnectivity.nbrs u
  have hNcard : N.card = 20 := by
    change (Arrangement.EdgeConnectivity.nbrs u).card = 20
    rw [Arrangement.EdgeConnectivity.card_nbrs]
    norm_num
  have hsub : N \ Q ⊆ Arrangement.A105Outside.edgeBoundary Q ∩ N := by
    intro z hz
    have hzN : z ∈ N := (mem_sdiff.mp hz).1
    have hzNotQ : z ∉ Q := (mem_sdiff.mp hz).2
    have hzAdj : arr_adjacent u z := Arrangement.EdgeSmall.mem_nbrs.mp hzN
    have hzB : z ∈ Arrangement.A105Outside.edgeBoundary Q := by
      rw [Arrangement.A105Outside.edgeBoundary, mem_filter]
      exact ⟨mem_univ _, hzNotQ, u, huQ, hzAdj⟩
    exact mem_inter.mpr ⟨hzB, hzN⟩
  have hsplit : N.card = (N \ Q).card + (N ∩ Q).card := by
    simpa [N] using (card_sdiff_add_card_inter
      (Arrangement.EdgeConnectivity.nbrs u) Q).symm
  have hbound : (N \ Q).card ≤
      (Arrangement.A105Outside.edgeBoundary Q ∩ N).card := card_le_card hsub
  omega

/-- Adjacent vertices are in the first Hamming layer. -/
lemma rooted_neighbor_distance_one
    (u z : ArrVertex 9 4)
    (hz : z ∈ Arrangement.EdgeConnectivity.nbrs u) : Arrangement.dd u z = 1 := by
  have hadj : arr_adjacent u z := Arrangement.EdgeSmall.mem_nbrs.mp hz
  unfold Arrangement.dd arr_adjacent
  exact hadj

/-- Full inside-root inequality: the first three disjoint boundary layers
give the root-degree estimate used for the large slice. -/
theorem rooted_inside_boundary_bound
    (u : ArrVertex 9 4) (Q : Finset (ArrVertex 9 4)) (huQ : u ∈ Q) :
    let L2 := Finset.univ.filter fun z : ArrVertex 9 4 => Arrangement.dd u z = 2
    let L3 := Finset.univ.filter fun z : ArrVertex 9 4 => Arrangement.dd u z = 3
    20 - (Arrangement.EdgeConnectivity.nbrs u ∩ Q).card
      + max 0 (Arrangement.BMin 4 5 (Arrangement.EdgeConnectivity.nbrs u ∩ Q).card -
          (Q ∩ L2).card)
      + max 0 (10 * (Q ∩ L2).card - Nat.choose (Q ∩ L2).card 2 - (Q ∩ L3).card)
      ≤ (Arrangement.A105Outside.edgeBoundary Q).card := by
  classical
  let L2 : Finset (ArrVertex 9 4) :=
    Finset.univ.filter fun z => Arrangement.dd u z = 2
  let L3 : Finset (ArrVertex 9 4) :=
    Finset.univ.filter fun z => Arrangement.dd u z = 3
  let A1 := Arrangement.A105Outside.edgeBoundary Q ∩ Arrangement.EdgeConnectivity.nbrs u
  let A2 := Arrangement.A105Outside.edgeBoundary Q ∩ L2
  let A3 := Arrangement.A105Outside.edgeBoundary Q ∩ L3
  have h1 : 20 - (Arrangement.EdgeConnectivity.nbrs u ∩ Q).card ≤ A1.card := by
    exact rooted_layer1_boundary_floor u Q huQ
  have hQL2 : Q ∩ L2 = Q.filter (fun z => Arrangement.dd u z = 2) := by
    ext z
    simp [L2]
  have h2 : max 0 (Arrangement.BMin 4 5
      (Arrangement.EdgeConnectivity.nbrs u ∩ Q).card - (Q ∩ L2).card) ≤ A2.card := by
    rw [hQL2]
    exact rooted_layer2_boundary_floor_of_degree u Q
  have h3raw := Arrangement.A105Outside.boundary_layer3_ge u Q
  change 10 * (Q ∩ L2).card - Nat.choose (Q ∩ L2).card 2 - (Q ∩ L3).card ≤ A3.card at h3raw
  have h3 : max 0 (10 * (Q ∩ L2).card - Nat.choose (Q ∩ L2).card 2 -
      (Q ∩ L3).card) ≤ A3.card := max_le (Nat.zero_le _) h3raw
  have hA1dist : ∀ z ∈ A1, Arrangement.dd u z = 1 := by
    intro z hz
    exact rooted_neighbor_distance_one u z (mem_inter.mp hz).2
  have hA2dist : ∀ z ∈ A2, Arrangement.dd u z = 2 := by
    intro z hz
    exact (mem_filter.mp ((mem_inter.mp hz).2)).2
  have hA3dist : ∀ z ∈ A3, Arrangement.dd u z = 3 := by
    intro z hz
    exact (mem_filter.mp ((mem_inter.mp hz).2)).2
  have h12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1z := hA1dist z hz1
    have h2z := hA2dist z hz2
    omega
  have h13 : Disjoint A1 A3 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz3
    have h1z := hA1dist z hz1
    have h3z := hA3dist z hz3
    omega
  have h23 : Disjoint A2 A3 := by
    rw [Finset.disjoint_left]
    intro z hz2 hz3
    have h2z := hA2dist z hz2
    have h3z := hA3dist z hz3
    omega
  have h123 : Disjoint (A1 ∪ A2) A3 := by
    rw [Finset.disjoint_left]
    intro z hz hz3
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · exact (Finset.disjoint_left.mp h13) hz1 hz3
    · exact (Finset.disjoint_left.mp h23) hz2 hz3
  have hsub : A1 ∪ A2 ∪ A3 ⊆ Arrangement.A105Outside.edgeBoundary Q := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz12 | hz3
    · rcases Finset.mem_union.mp hz12 with hz1 | hz2
      · exact (mem_inter.mp hz1).1
      · exact (mem_inter.mp hz2).1
    · exact (mem_inter.mp hz3).1
  have hcard : (A1 ∪ A2 ∪ A3).card = A1.card + A2.card + A3.card := by
    rw [Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12]
    omega
  have htotal : (A1 ∪ A2 ∪ A3).card ≤ (Arrangement.A105Outside.edgeBoundary Q).card :=
    card_le_card hsub
  change 20 - (Arrangement.EdgeConnectivity.nbrs u ∩ Q).card
      + max 0 (Arrangement.BMin 4 5
          (Arrangement.EdgeConnectivity.nbrs u ∩ Q).card - (Q ∩ L2).card)
      + max 0 (10 * (Q ∩ L2).card - Nat.choose (Q ∩ L2).card 2 - (Q ∩ L3).card)
      ≤ (Arrangement.A105Outside.edgeBoundary Q).card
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
