import Experimental.A105ProfileClosureResearch
import Experimental.A105PairPoolBridge
import Arrangement.A105PairBoundary
import Arrangement.A105OutsideRootLayer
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

private lemma outside_root_scalar_floor (r : ℕ) (hr : 9 ≤ r) (hr18 : r ≤ 18) :
    153 ≤ 1 + max 0 (Arrangement.BMin 4 5 r - (18 - r)) +
      max 0 (10 * (18 - r) - Nat.choose (18 - r) 2) := by
  interval_cases r <;> norm_num [Arrangement.BMin, Arrangement.balPairSum]

/-- Outside-root version of the three-layer estimate for the residual
`18`-point slices. If the pair cap leaves no points at distance at least
three, the remaining `18-r` points all lie in layer two, and the singleton
root plus the `L₂` and `L₃` bounds give at least `153` boundary points. -/
theorem rooted_outside_boundary_bound_from_layer2
    (u : ArrVertex 9 4) (Q : Finset (ArrVertex 9 4))
    (huQ : u ∉ Q) (hQcard : Q.card = 18)
    (hr : 9 ≤ (Arrangement.EdgeConnectivity.nbrs u ∩ Q).card)
    (htail : (Q.filter fun z => 3 ≤ Arrangement.dd u z).card = 0)
    (hL2bound : max 0 (Arrangement.BMin 4 5
        (Arrangement.EdgeConnectivity.nbrs u ∩ Q).card -
        (Q.filter fun z => Arrangement.dd u z = 2).card) ≤
      (Arrangement.A105Outside.edgeBoundary Q ∩
        Finset.univ.filter fun z => Arrangement.dd u z = 2).card) :
    153 ≤ (Arrangement.A105Outside.edgeBoundary Q).card := by
  classical
  let N := Arrangement.EdgeConnectivity.nbrs u ∩ Q
  let L2 := Finset.univ.filter fun z : ArrVertex 9 4 => Arrangement.dd u z = 2
  let Y := Q ∩ L2
  let r := N.card
  have hr18 : r ≤ 18 := by
    dsimp [r, N]
    exact card_le_card inter_subset_right |>.trans_eq hQcard
  have hQsplit : Q = N ∪ Y := by
    ext z
    constructor
    · intro hzQ
      by_cases hzN : z ∈ Arrangement.EdgeConnectivity.nbrs u
      · exact mem_union_left _ (mem_inter.mpr ⟨hzN, hzQ⟩)
      · have hne : z ≠ u := by
          intro heq
          subst z
          exact huQ hzQ
        have hdistpos : 0 < Arrangement.dd u z := by
          by_contra hnotpos
          have hzero : Arrangement.dd u z = 0 := by omega
          have hcard :
              (Finset.univ.filter fun i : Fin 4 => u.val i ≠ z.val i).card = 0 := by
            simpa [Arrangement.dd] using hzero
          have heq : u = z := by
            apply Subtype.ext
            funext i
            by_contra hneval
            have hmem : i ∈ Finset.univ.filter
                (fun j : Fin 4 => u.val j ≠ z.val j) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneval⟩
            have hpos : 0 <
                (Finset.univ.filter fun j : Fin 4 => u.val j ≠ z.val j).card :=
              Finset.card_pos.mpr ⟨i, hmem⟩
            omega
          exact hne heq.symm
        have hnotone : Arrangement.dd u z ≠ 1 := by
          intro hd
          have hadj : arr_adjacent u z := by simpa [Arrangement.dd, arr_adjacent] using hd
          exact hzN (Arrangement.EdgeSmall.mem_nbrs.mpr hadj)
        have hlt3 : Arrangement.dd u z < 3 := by
          by_contra hge
          have : z ∈ Q.filter fun w => 3 ≤ Arrangement.dd u w :=
            mem_filter.mpr ⟨hzQ, by omega⟩
          have hpos := Finset.card_pos.mpr ⟨z, this⟩
          rw [htail] at hpos
          omega
        have htwo : Arrangement.dd u z = 2 := by omega
        exact mem_union_right _ (mem_inter.mpr
          ⟨hzQ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htwo⟩⟩)
    · intro hz
      rcases mem_union.mp hz with hzN | hzY
      · exact (mem_inter.mp hzN).2
      · exact (mem_inter.mp hzY).1
  have hdisj : Disjoint N Y := by
    rw [Finset.disjoint_left]
    intro z hzN hzY
    have hone : Arrangement.dd u z = 1 := by
      have hadj := Arrangement.EdgeSmall.mem_nbrs.mp (mem_inter.mp hzN).1
      unfold Arrangement.dd Arrangement.arr_adjacent at hadj ⊢
      exact hadj
    have htwo := (Finset.mem_filter.mp (mem_inter.mp hzY).2).2
    omega
  have hYcard : Y.card = 18 - r := by
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [← hQsplit, hQcard] at hcard
    dsimp [r, N] at hcard ⊢
    omega
  have huBoundary : u ∈ Arrangement.A105Outside.edgeBoundary Q := by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show N.card > 0 by omega)
    have hzQ : z ∈ Q := (mem_inter.mp hz).2
    have huz : arr_adjacent u z := Arrangement.EdgeSmall.mem_nbrs.mp (mem_inter.mp hz).1
    rw [Arrangement.A105Outside.edgeBoundary, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, huQ, z, hzQ, Arrangement.arr_adjacent_symm huz⟩
  have hL2 : max 0 (Arrangement.BMin 4 5 r - Y.card) ≤
      (Arrangement.A105Outside.edgeBoundary Q ∩ L2).card := by
    simpa [N, Y, r, L2] using hL2bound
  let L3 := Finset.univ.filter fun z : ArrVertex 9 4 => Arrangement.dd u z = 3
  have hL3raw := Arrangement.A105Outside.boundary_layer3_ge u Q
  change 10 * Y.card - Nat.choose Y.card 2 - (Q ∩ L3).card ≤
    (Arrangement.A105Outside.edgeBoundary Q ∩ L3).card at hL3raw
  have hQ3 : (Q ∩ L3).card = 0 := by
    have hsub : Q ∩ L3 ⊆ Q.filter fun z => 3 ≤ Arrangement.dd u z := by
      intro z hz
      exact mem_filter.mpr ⟨(mem_inter.mp hz).1, by
        have hh := (Finset.mem_filter.mp (mem_inter.mp hz).2).2
        omega⟩
    have := card_le_card hsub
    rw [htail] at this
    exact Nat.eq_zero_of_le_zero this
  rw [hQ3, Nat.sub_zero] at hL3raw
  have hL3 : max 0 (10 * Y.card - Nat.choose Y.card 2) ≤
      (Arrangement.A105Outside.edgeBoundary Q ∩ L3).card :=
    max_le (Nat.zero_le _) hL3raw
  have huL3 : u ∉ L2 ∪ L3 := by
    simp [L2, L3, Arrangement.dd]
  have hdisj0 : Disjoint ({u} : Finset (ArrVertex 9 4)) (Arrangement.A105Outside.edgeBoundary Q ∩ L2) := by
    rw [Finset.disjoint_left]
    intro z hz0 hz2
    have hzu : z = u := by simpa using hz0
    have htwo := (Finset.mem_filter.mp (mem_inter.mp hz2).2).2
    subst z
    simp [Arrangement.dd] at htwo
  have hdisj03 : Disjoint ({u} : Finset (ArrVertex 9 4))
      (Arrangement.A105Outside.edgeBoundary Q ∩ L3) := by
    rw [Finset.disjoint_left]
    intro z hz0 hz3
    have hzu : z = u := by simpa using hz0
    have hthree := (Finset.mem_filter.mp (mem_inter.mp hz3).2).2
    subst z
    simp [Arrangement.dd] at hthree
  have hdisj23 : Disjoint (Arrangement.A105Outside.edgeBoundary Q ∩ L2)
      (Arrangement.A105Outside.edgeBoundary Q ∩ L3) := by
    rw [Finset.disjoint_left]
    intro z hz2 hz3
    have htwo := (Finset.mem_filter.mp (mem_inter.mp hz2).2).2
    have hthree := (Finset.mem_filter.mp (mem_inter.mp hz3).2).2
    omega
  have hsubset : ({u} : Finset (ArrVertex 9 4)) ∪
      (Arrangement.A105Outside.edgeBoundary Q ∩ L2) ∪
      (Arrangement.A105Outside.edgeBoundary Q ∩ L3) ⊆
        Arrangement.A105Outside.edgeBoundary Q := by
    intro z hz
    rcases mem_union.mp hz with hz0 | hz23
    · have : z = u := by simpa using hz0
      subst z
      exact huBoundary
    · rcases mem_union.mp hz23 with hz2 | hz3
      · exact (mem_inter.mp hz2).1
      · exact (mem_inter.mp hz3).1
  have hdisj023 : Disjoint
      (({u} : Finset (ArrVertex 9 4)) ∪
        (Arrangement.A105Outside.edgeBoundary Q ∩ L2))
      (Arrangement.A105Outside.edgeBoundary Q ∩ L3) := by
    rw [Finset.disjoint_left]
    intro z hz hz3
    rcases mem_union.mp hz with hz0 | hz2
    · exact (Finset.disjoint_left.mp hdisj03) hz0 hz3
    · exact (Finset.disjoint_left.mp hdisj23) hz2 hz3
  have hsumcard : (({u} : Finset (ArrVertex 9 4)) ∪
      (Arrangement.A105Outside.edgeBoundary Q ∩ L2) ∪
      (Arrangement.A105Outside.edgeBoundary Q ∩ L3)).card =
      1 + (Arrangement.A105Outside.edgeBoundary Q ∩ L2).card +
        (Arrangement.A105Outside.edgeBoundary Q ∩ L3).card := by
    rw [Finset.card_union_of_disjoint hdisj023,
      Finset.card_union_of_disjoint hdisj0]
    simp
  have hsumle : 1 + max 0 (Arrangement.BMin 4 5 r - Y.card) +
      max 0 (10 * Y.card - Nat.choose Y.card 2) ≤
      (Arrangement.A105Outside.edgeBoundary Q).card := by
    have hcardle := card_le_card hsubset
    have hsumLower := Nat.add_le_add (Nat.add_le_add_left hL2 1) hL3
    rw [← hsumcard] at hsumLower
    exact hsumLower.trans hcardle
  rw [hYcard] at hsumle
  have hscalar := outside_root_scalar_floor r hr hr18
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

/-- The outside-root three-layer estimate with its second-layer input supplied
by the rooted shadow theorem above. -/
theorem rooted_outside_boundary_bound
    (u : ArrVertex 9 4) (Q : Finset (ArrVertex 9 4))
    (huQ : u ∉ Q) (hQcard : Q.card = 18)
    (hr : 9 ≤ (Arrangement.EdgeConnectivity.nbrs u ∩ Q).card)
    (htail : (Q.filter fun z => 3 ≤ Arrangement.dd u z).card = 0) :
    153 ≤ (Arrangement.A105Outside.edgeBoundary Q).card := by
  apply rooted_outside_boundary_bound_from_layer2 u Q huQ hQcard hr htail
  simpa using rooted_layer2_boundary_floor_of_degree u Q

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
