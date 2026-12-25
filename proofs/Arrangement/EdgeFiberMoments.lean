import Arrangement.EdgeVertexBridge
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Fiber moments and the projection Cauchy bound

For one coordinate, the occupied line sizes sum to `|V|`, their squares are
the fiber-incidence count from `IncidenceFactorization`, and Cauchy--Schwarz
gives a lower bound in terms of the number of distinct roots.
-/

namespace Arrangement.Incidence

open Arrangement Finset

variable {n k : ℕ}

/-- Occupancy of the coordinate-`p` line indexed by root `r`. -/
def lineSize (V : Finset (ArrVertex n k)) (p : Fin k)
    (r : {x : Fin k // x ≠ p} → Fin n) : ℕ :=
  (V.filter fun v => drop_pos v p = r).card

/-- The second moment of occupied line sizes in coordinate `p`. -/
def lineSquareSum (V : Finset (ArrVertex n k)) (p : Fin k) : ℕ :=
  ∑ r ∈ rootsAt V p, (lineSize V p r) ^ 2

/-- The same second moment counted by incidences from vertices of `V`. -/
def fiberSquareSum (V : Finset (ArrVertex n k)) (p : Fin k) : ℕ :=
  ∑ u ∈ V, (fiber V p u).card

theorem sum_lineSize_eq_card (V : Finset (ArrVertex n k)) (p : Fin k) :
    ∑ r ∈ rootsAt V p, lineSize V p r = V.card := by
  classical
  unfold lineSize
  have h := Finset.sum_card_fiberwise_eq_card_filter V (rootsAt V p)
    (fun v => drop_pos v p)
  have hfilter : V.filter (fun v => drop_pos v p ∈ rootsAt V p) = V := by
    ext v
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hv
      exact ⟨hv, Finset.mem_image_of_mem _ hv⟩
  rw [hfilter] at h
  exact h

theorem lineSquareSum_eq_fiberSquareSum (V : Finset (ArrVertex n k)) (p : Fin k) :
    lineSquareSum V p = fiberSquareSum V p := by
  classical
  unfold lineSquareSum fiberSquareSum lineSize
  have hmaps : ∀ u ∈ V, drop_pos u p ∈ rootsAt V p :=
    fun u hu => Finset.mem_image_of_mem _ hu
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro r hr
  have hline : ∀ u ∈ V.filter (fun u => drop_pos u p = r),
      (fiber V p u).card = (V.filter (fun v => drop_pos v p = r)).card := by
    intro u hu
    unfold fiber
    rw [(Finset.mem_filter.mp hu).2]
  have hinner :
      (∑ u ∈ V.filter (fun u => drop_pos u p = r), (fiber V p u).card) =
        (V.filter (fun v => drop_pos v p = r)).card ^ 2 := by
    calc
      (∑ u ∈ V.filter (fun u => drop_pos u p = r), (fiber V p u).card) =
          ∑ u ∈ V.filter (fun u => drop_pos u p = r),
            (V.filter (fun v => drop_pos v p = r)).card := by
              apply Finset.sum_congr rfl
              intro u hu
              exact hline u hu
      _ = (V.filter (fun v => drop_pos v p = r)).card ^ 2 := by
          simp [pow_two]
  exact hinner.symm

theorem card_sq_le_roots_mul_fiberSquareSum (V : Finset (ArrVertex n k))
    (p : Fin k) :
    V.card ^ 2 ≤ unique_roots p V * fiberSquareSum V p := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (rootsAt V p)
    (fun _ => (1 : ℕ)) (fun r => lineSize V p r)
  have hleft : (∑ r ∈ rootsAt V p, (1 : ℕ) * lineSize V p r) = V.card := by
    simpa using sum_lineSize_eq_card V p
  have hright : ∑ r ∈ rootsAt V p, lineSize V p r ^ 2 = fiberSquareSum V p :=
    lineSquareSum_eq_fiberSquareSum V p
  rw [hleft, hright] at hcs
  simpa [unique_roots, rootsAt] using hcs

/-- Internal degree contributed by coordinate `p` at `z ∈ V`. -/
def internalFiberDegree (V : Finset (ArrVertex n k)) (p : Fin k)
    (z : ArrVertex n k) : ℕ :=
  (fiber V p z).card - 1

/-- Degree of `z` in the subgraph induced by `V`. -/
def inducedDegree (V : Finset (ArrVertex n k)) (z : ArrVertex n k) : ℕ :=
  (V.filter fun v => arr_adjacent z v).card

/-- Sum of squared induced degrees. -/
def inducedDegreeSquareSum (V : Finset (ArrVertex n k)) : ℕ :=
  ∑ z ∈ V, (inducedDegree V z) ^ 2

/-- Ordered open wedges, with both coordinate orders counted. -/
def orderedWedgeSum (V : Finset (ArrVertex n k)) : ℕ :=
  ∑ z ∈ V, ∑ p : Fin k,
    ∑ q ∈ (Finset.univ.erase p), internalFiberDegree V p z * internalFiberDegree V q z

/-- The third fiber moment, summing `f(f-1)^2` over occupied coordinate lines. -/
def lineThirdMoment (V : Finset (ArrVertex n k)) : ℕ :=
  ∑ p : Fin k, ∑ r ∈ rootsAt V p,
    lineSize V p r * (lineSize V p r - 1) ^ 2

/-- The same third moment, counted from vertices on each occupied line. -/
def vertexFiberSquareSum (V : Finset (ArrVertex n k)) : ℕ :=
  ∑ z ∈ V, ∑ p : Fin k, (internalFiberDegree V p z) ^ 2

private lemma sum_sq_decomp {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → ℕ) :
    (∑ i, a i) ^ 2 = (∑ i, (a i) ^ 2) +
      ∑ i, ∑ j ∈ (Finset.univ.erase i), a i * a j := by
  classical
  calc
    (∑ i, a i) ^ 2 = ∑ i, ∑ j, a i * a j := by
      rw [pow_two, Finset.sum_mul_sum]
    _ = ∑ i, (a i ^ 2 + ∑ j ∈ (Finset.univ.erase i), a i * a j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_erase_add (Finset.univ) (fun j => a i * a j) (Finset.mem_univ i)]
      simp only [pow_two]
      ring
    _ = _ := by rw [Finset.sum_add_distrib]

theorem sum_internalFiberDegree_eq_inducedDegree (V : Finset (ArrVertex n k))
    (z : ArrVertex n k) (hz : z ∈ V) :
    (∑ p : Fin k, internalFiberDegree V p z) = inducedDegree V z := by
  classical
  have hpos : ∀ p : Fin k, 1 ≤ (fiber V p z).card := by
    intro p
    apply Finset.card_pos.mpr
    exact ⟨z, mem_fiber.mpr ⟨hz, fun _ _ => rfl⟩⟩
  have hsplit :
      (∑ p : Fin k, internalFiberDegree V p z) + k =
        ∑ p : Fin k, (fiber V p z).card := by
    calc
      (∑ p : Fin k, internalFiberDegree V p z) + k =
          ∑ p : Fin k, (internalFiberDegree V p z + 1) := by
            simp [Finset.sum_add_distrib]
      _ = ∑ p : Fin k, (fiber V p z).card := by
        apply Finset.sum_congr rfl
        intro p hp
        exact Nat.sub_add_cancel (hpos p)
  have hdegree := sum_card_fiber_eq_degree_add V z hz
  unfold inducedDegree
  omega

theorem lineThirdMoment_eq_vertexFiberSquareSum (V : Finset (ArrVertex n k)) :
    lineThirdMoment V = vertexFiberSquareSum V := by
  classical
  unfold lineThirdMoment vertexFiberSquareSum lineSize internalFiberDegree
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have hmaps : ∀ z ∈ V, drop_pos z p ∈ rootsAt V p :=
    fun z hz => Finset.mem_image_of_mem _ hz
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro r hr
  have hline : ∀ z ∈ V.filter (fun z => drop_pos z p = r),
      (fiber V p z).card = (V.filter (fun v => drop_pos v p = r)).card := by
    intro z hz
    unfold fiber
    rw [(Finset.mem_filter.mp hz).2]
  have hconst : ∀ z ∈ V.filter (fun z => drop_pos z p = r),
      ((fiber V p z).card - 1) ^ 2 =
        ((V.filter (fun v => drop_pos v p = r)).card - 1) ^ 2 := by
    intro z hz
    rw [hline z hz]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

theorem fiber_third_moment_identity (V : Finset (ArrVertex n k)) :
    orderedWedgeSum V + lineThirdMoment V = inducedDegreeSquareSum V := by
  classical
  unfold orderedWedgeSum inducedDegreeSquareSum
  have hpoint : ∀ z ∈ V,
      (inducedDegree V z) ^ 2 =
        (∑ p : Fin k, (internalFiberDegree V p z) ^ 2) +
          ∑ p : Fin k, ∑ q ∈ (Finset.univ.erase p),
            internalFiberDegree V p z * internalFiberDegree V q z := by
    intro z hz
    rw [← sum_internalFiberDegree_eq_inducedDegree V z hz]
    exact sum_sq_decomp (internalFiberDegree V · z)
  have hsum := Finset.sum_congr rfl hpoint
  rw [Finset.sum_add_distrib] at hsum
  have hthird := lineThirdMoment_eq_vertexFiberSquareSum V
  have hsum' : inducedDegreeSquareSum V =
      vertexFiberSquareSum V + orderedWedgeSum V := by
    simpa [vertexFiberSquareSum, inducedDegreeSquareSum, orderedWedgeSum] using hsum
  calc
    orderedWedgeSum V + lineThirdMoment V =
        orderedWedgeSum V + vertexFiberSquareSum V := by omega
    _ = inducedDegreeSquareSum V := by omega

end Arrangement.Incidence
