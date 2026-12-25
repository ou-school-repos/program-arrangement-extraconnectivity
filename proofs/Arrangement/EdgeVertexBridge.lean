import Arrangement.CollisionVolume
import Arrangement.IncidenceFactorization

/-!
# The edge–vertex bridge: `|∂_E V| = |∂_V V| + X(V) + Ψ(V)`

An exterior vertex `w` is reached from `V` along `k` coordinate lines.  Its edge
degree into `V` is the sum of the fiber sizes `|fiber V p w|`.  That sum splits
into one for every occupied line (these give `|∂_V V|` and the multiplicity
excess `X`) and the surplus `|fiber| - 1` on each occupied line (these give `Ψ`).
-/

namespace Arrangement.Incidence

open Arrangement Arrangement.ExtraConnectivity Finset

variable {n k : ℕ}

/-- Ordered edges leaving `V`: the first end is in `V`, the second is not. -/
def edgeBoundary (V : Finset (ArrVertex n k)) :
    Finset (ArrVertex n k × ArrVertex n k) :=
  (V ×ˢ (Finset.univ \ V)).filter (fun e => arr_adjacent e.1 e.2)

/-- `Ψ(V)`: the surplus `|fiber| - 1`, summed over exterior vertices and
coordinates (empty fibers contribute `0`). -/
def psi (V : Finset (ArrVertex n k)) : ℕ :=
  ∑ w ∈ Finset.univ \ V, ∑ p : Fin k, ((fiber V p w).card - 1)

/-- The edge boundary counted from the exterior end. -/
lemma card_edgeBoundary_eq_sum (V : Finset (ArrVertex n k)) :
    (edgeBoundary V).card =
      ∑ w ∈ Finset.univ \ V, (V.filter (fun u => arr_adjacent u w)).card := by
  unfold edgeBoundary
  simp only [Finset.card_filter, Finset.sum_product_right]

/-- The neighbours in `V` of an exterior vertex are split by coordinate. -/
lemma card_neighbors_eq_sum_fiber (V : Finset (ArrVertex n k)) (w : ArrVertex n k)
    (hw : w ∉ V) :
    (V.filter (fun u => arr_adjacent u w)).card = ∑ p : Fin k, (fiber V p w).card := by
  classical
  have hunion : V.filter (fun u => arr_adjacent u w) =
      Finset.univ.biUnion (fun p => fiber V p w) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, hadj⟩
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hadj
      refine ⟨p, mem_fiber.mpr ⟨hu, fun q hq => ?_⟩⟩
      by_contra h
      have hmem : q ∈ Finset.univ.filter (fun r : Fin k => u.val r ≠ w.val r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hp] at hmem
      exact hq (Finset.mem_singleton.mp hmem)
    · rintro ⟨p, hp⟩
      obtain ⟨hu, hagree⟩ := mem_fiber.mp hp
      have hne : u ≠ w := fun h => hw (h ▸ hu)
      exact ⟨hu, adjacent_of_agree_off p hne hagree⟩
  have hdisj : ∀ p ∈ (Finset.univ : Finset (Fin k)), ∀ p' ∈ (Finset.univ : Finset (Fin k)),
      p ≠ p' → Disjoint (fiber V p w) (fiber V p' w) := by
    intro p _ p' _ hpp
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨huV, hagree⟩ := mem_fiber.mp hu
    apply hw
    have huw : u = w := by
      apply Subtype.ext
      funext q
      by_cases hq : q = p
      · rw [hq]
        exact (mem_fiber.mp hu').2 p hpp
      · exact hagree q hq
    exact huw ▸ huV
  rw [hunion, Finset.card_biUnion hdisj]

/-- For exterior `w`, the multiplicity counts the occupied lines through `w`. -/
lemma mult_eq_card_occupied (V : Finset (ArrVertex n k)) (w : ArrVertex n k)
    (hw : w ∉ V) :
    mult V w = ∑ p : Fin k, (if 1 ≤ (fiber V p w).card then 1 else 0) := by
  classical
  unfold mult
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun p _ => if_congr ?_ rfl rfl)
  rw [Finset.one_le_card]
  simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold fiber
  constructor
  · rintro ⟨_, v, hv, hdrop⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hdrop.symm⟩⟩
  · rintro ⟨v, hv⟩
    obtain ⟨hvV, hdrop⟩ := Finset.mem_filter.mp hv
    exact ⟨hw, v, hvV, hdrop.symm⟩

lemma mult_eq_zero_of_mem (V : Finset (ArrVertex n k)) (w : ArrVertex n k)
    (hw : w ∈ V) : mult V w = 0 := by
  unfold mult
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact hp.1 hw

/-- **Edge–vertex bridge.** -/
theorem card_edgeBoundary_eq (V : Finset (ArrVertex n k)) :
    (edgeBoundary V).card = external_neighbors V + cross_collisions V + psi V := by
  classical
  have hpoint : ∀ w ∈ Finset.univ \ V,
      (V.filter (fun u => arr_adjacent u w)).card =
        ((if 1 ≤ mult V w then 1 else 0) + (mult V w - 1)) +
          ∑ p : Fin k, ((fiber V p w).card - 1) := by
    intro w hw
    have hwV : w ∉ V := (Finset.mem_sdiff.mp hw).2
    have hmult : (if 1 ≤ mult V w then 1 else 0) + (mult V w - 1) = mult V w := by
      split_ifs <;> omega
    rw [hmult, card_neighbors_eq_sum_fiber V w hwV, mult_eq_card_occupied V w hwV,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs <;> omega
  have hext : external_neighbors V =
      ∑ w ∈ Finset.univ \ V, (if 1 ≤ mult V w then 1 else 0) := by
    rw [external_neighbors_eq_sum_ind]
    refine (Finset.sum_subset Finset.sdiff_subset (fun w _ hw => ?_)).symm
    have hwV : w ∈ V := by simpa using hw
    simp [mult_eq_zero_of_mem V w hwV]
  have hX : cross_collisions V = ∑ w ∈ Finset.univ \ V, (mult V w - 1) := by
    rw [cross_collisions_eq_sum]
    refine (Finset.sum_subset Finset.sdiff_subset (fun w _ hw => ?_)).symm
    have hwV : w ∈ V := by simpa using hw
    simp [mult_eq_zero_of_mem V w hwV]
  rw [card_edgeBoundary_eq_sum, Finset.sum_congr rfl hpoint, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hext, hX]
  rfl

/-- `Ψ` counted line by line: an occupied line with `f` members of `V` has
`n - k + 1 - f` exterior points, each contributing `f - 1`. -/
theorem psi_eq_sum_lines (V : Finset (ArrVertex n k)) (hnk : k ≤ n) :
    psi V = ∑ p : Fin k, ∑ r ∈ rootsAt V p,
      ((V.filter (fun v => drop_pos v p = r)).card - 1) *
        (n - k + 1 - (V.filter (fun v => drop_pos v p = r)).card) := by
  classical
  unfold psi
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  set E := (Finset.univ \ V).filter (fun w => drop_pos w p ∈ rootsAt V p) with hE
  have hrestrict : ∑ w ∈ E, ((fiber V p w).card - 1) =
      ∑ w ∈ Finset.univ \ V, ((fiber V p w).card - 1) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun w hw hwE => ?_)
    have hempty : fiber V p w = ∅ := by
      unfold fiber
      rw [Finset.filter_eq_empty_iff]
      intro v hv h
      exact hwE (Finset.mem_filter.mpr ⟨hw, Finset.mem_image.mpr ⟨v, hv, h⟩⟩)
    simp [hempty]
  have hmaps : ∀ w ∈ E, drop_pos w p ∈ rootsAt V p :=
    fun w hw => (Finset.mem_filter.mp hw).2
  rw [← hrestrict, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hsub : V.filter (fun v => drop_pos v p = r) ⊆ root_fiber p r := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
  have hline : E.filter (fun w => drop_pos w p = r) =
      root_fiber p r \ V.filter (fun v => drop_pos v p = r) := by
    ext w
    simp only [hE, root_fiber, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨hwV, _⟩, hwr⟩
      exact ⟨hwr, fun h => hwV h.1⟩
    · rintro ⟨hwr, hnot⟩
      exact ⟨⟨fun hwV => hnot ⟨hwV, hwr⟩, hwr ▸ hr⟩, hwr⟩
  have hconst : ∀ w ∈ E.filter (fun w => drop_pos w p = r),
      (fiber V p w).card - 1 = (V.filter (fun v => drop_pos v p = r)).card - 1 := by
    intro w hw
    unfold fiber
    rw [(Finset.mem_filter.mp hw).2]
  have hinj : Function.Injective r := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr
    intro x y hxy
    exact Subtype.ext (v.property hxy)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hline,
    Finset.card_sdiff_of_subset hsub, root_fiber_card_eq' p r hinj hnk, Nat.mul_comm]

/-- With one spare symbol (`n = k + 1`) every line has two points, so
`|∂_E V| = 2U - kR`. -/
theorem card_edgeBoundary_add_of_one_spare (V : Finset (ArrVertex n k)) (hn : n = k + 1) :
    (edgeBoundary V).card + V.card * k = 2 * sum_unique_roots V := by
  have hpsi : psi V = 0 := by
    rw [psi_eq_sum_lines V (by omega)]
    refine Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun r _ => ?_))
    have h2 : n - k + 1 = 2 := by omega
    rw [h2, Nat.mul_eq_zero]
    omega
  have hle : external_neighbors V ≤ total_coord_edges V := by
    rw [external_neighbors_eq_sum_ind, total_coord_edges_eq_sum_mult]
    refine Finset.sum_le_sum (fun w _ => ?_)
    split_ifs <;> omega
  have hsum : external_neighbors V + cross_collisions V = total_coord_edges V := by
    unfold cross_collisions
    omega
  have htot := total_coord_edges_eq V (show k ≤ n by omega)
  rw [show n - k = 1 by omega, mul_one] at htot
  rw [card_edgeBoundary_eq, hpsi, Nat.add_zero, hsum]
  omega

/-- The bridge combined with the collision-volume bound. -/
theorem mul_card_edgeBoundary_le (V : Finset (ArrVertex n k)) (hne : V.Nonempty) :
    k * (edgeBoundary V).card ≤
      k * (external_neighbors V + psi V) +
        (k - 1) * V.card * (sum_unique_roots V - k) := by
  have hX := collision_volume_bound V hne
  rw [card_edgeBoundary_eq,
    show external_neighbors V + cross_collisions V + psi V =
      (external_neighbors V + psi V) + cross_collisions V by omega, Nat.mul_add]
  exact Nat.add_le_add_left hX _

end Arrangement.Incidence
