/-
  StarConnectivity.lean
  =====================
  Definitions and elementary lemmas for residual connectivity of partial-star
  cuts in the arrangement graph `A(n,k)`.

  The main analytic input still to formalize is the connectivity of the
  fully-differing stratum relative to a base vertex.
-/

import Arrangement.ArrDefs
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace Arrangement

variable {n k : ℕ}

/-- Positions at which `x` differs from the base vertex `v`. -/
def vertexDiff (v x : ArrVertex n k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => x.val i ≠ v.val i)

/-- Number of positions at which `x` differs from `v`. -/
def hue (v x : ArrVertex n k) : ℕ := (vertexDiff v x).card

/-- The closed neighbourhood of a vertex. -/
def closedNeighborhood (v : ArrVertex n k) : Finset (ArrVertex n k) :=
  insert v (Finset.univ.filter (fun x => arr_adjacent v x))

/-- A set containing `v` and otherwise consisting only of neighbours of `v`. -/
def IsPartialStar (v : ArrVertex n k) (S : Finset (ArrVertex n k)) : Prop :=
  v ∈ S ∧ ∀ x ∈ S, x = v ∨ arr_adjacent v x

/-- The external vertex boundary as a finset, rather than only its cardinality. -/
def externalBoundarySet (S : Finset (ArrVertex n k)) : Finset (ArrVertex n k) :=
  Finset.univ.filter (fun w => w ∉ S ∧ ∃ u ∈ S, arr_adjacent u w)

/-- The vertices left after deleting a set and its external boundary. -/
def farSet (S : Finset (ArrVertex n k)) : Finset (ArrVertex n k) :=
  Finset.univ \ (S ∪ externalBoundarySet S)

/-- Vertices differing from `v` in every position. -/
def fullyDiff (v : ArrVertex n k) : Finset (ArrVertex n k) :=
  Finset.univ.filter (fun x => ∀ i : Fin k, x.val i ≠ v.val i)

/-- Arrangement-graph reachability. -/
def ArrReachable (u v : ArrVertex n k) : Prop :=
  Relation.ReflTransGen (fun a b => arr_adjacent a b) u v

lemma mem_closedNeighborhood_iff {v x : ArrVertex n k} :
    x ∈ closedNeighborhood v ↔ x = v ∨ arr_adjacent v x := by
  simp [closedNeighborhood]

lemma partialStar_subset_closedNeighborhood {v : ArrVertex n k}
    {S : Finset (ArrVertex n k)} (hS : IsPartialStar v S) :
    S ⊆ closedNeighborhood v := by
  intro x hx
  rw [mem_closedNeighborhood_iff]
  exact hS.2 x hx

lemma mem_farSet_iff {S : Finset (ArrVertex n k)} {x : ArrVertex n k} :
    x ∈ farSet S ↔ x ∉ S ∧ x ∉ externalBoundarySet S := by
  simp [farSet]

lemma mem_externalBoundarySet_iff {S : Finset (ArrVertex n k)}
    {x : ArrVertex n k} :
    x ∈ externalBoundarySet S ↔ x ∉ S ∧ ∃ u ∈ S, arr_adjacent u x := by
  simp [externalBoundarySet]

lemma not_mem_farSet_of_mem {S : Finset (ArrVertex n k)}
    {x : ArrVertex n k} (hx : x ∈ S) : x ∉ farSet S := by
  rw [mem_farSet_iff]
  exact fun h => h.1 hx

lemma not_mem_farSet_of_adjacent {S : Finset (ArrVertex n k)}
    {u x : ArrVertex n k} (hu : u ∈ S) (hux : arr_adjacent u x) :
    x ∉ farSet S := by
  rw [mem_farSet_iff]
  intro h
  exact h.2 ((mem_externalBoundarySet_iff).2 ⟨h.1, u, hu, hux⟩)

lemma exists_unique_diff_of_adjacent {u x : ArrVertex n k}
    (h : arr_adjacent u x) :
    ∃ i : Fin k, u.val i ≠ x.val i ∧ ∀ j : Fin k, j ≠ i → u.val j = x.val j := by
  classical
  unfold arr_adjacent at h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  have hi_mem : i ∈ Finset.univ.filter (fun p : Fin k => u.val p ≠ x.val p) := by
    rw [hi]
    simp
  have hi_ne : u.val i ≠ x.val i := by
    simpa using hi_mem
  refine ⟨i, hi_ne, ?_⟩
  intro j hj
  by_contra hne
  have hj_mem : j ∈ Finset.univ.filter (fun p : Fin k => u.val p ≠ x.val p) := by
    simp [hne]
  rw [hi] at hj_mem
  simp only [Finset.mem_singleton] at hj_mem
  exact hj hj_mem

lemma hue_le_succ_of_adjacent (v u x : ArrVertex n k)
    (h : arr_adjacent u x) :
    hue v x ≤ hue v u + 1 := by
  classical
  obtain ⟨i, hix, hsame⟩ := exists_unique_diff_of_adjacent h
  have hsub : vertexDiff v x ⊆ insert i (vertexDiff v u) := by
    intro j hj
    simp only [vertexDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_cases hji : j = i
    · exact Finset.mem_insert.mpr (Or.inl hji)
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsame j hji]
      exact hj
  calc
    hue v x = (vertexDiff v x).card := rfl
    _ ≤ (insert i (vertexDiff v u)).card := Finset.card_le_card hsub
    _ ≤ (vertexDiff v u).card + 1 := Finset.card_insert_le _ _
    _ = hue v u + 1 := by rw [hue]

lemma hue_eq_zero_of_eq {v x : ArrVertex n k} (h : x = v) : hue v x = 0 := by
  subst h
  simp [hue, vertexDiff]

lemma hue_le_one_of_mem_partialStar {v : ArrVertex n k}
    {S : Finset (ArrVertex n k)} (hS : IsPartialStar v S)
    {x : ArrVertex n k} (hx : x ∈ S) : hue v x ≤ 1 := by
  rcases hS.2 x hx with hxv | hxv
  · rw [hue_eq_zero_of_eq hxv]
    omega
  · simpa [hue, vertexDiff, arr_adjacent, ne_comm] using hxv.le

lemma hue_eq_card_of_mem_fullyDiff {v x : ArrVertex n k}
    (hx : x ∈ fullyDiff v) : hue v x = k := by
  classical
  have hdiff : ∀ i : Fin k, x.val i ≠ v.val i := by
    simpa [fullyDiff] using hx
  have huniv : vertexDiff v x = Finset.univ := by
    ext i
    simp [vertexDiff, hdiff i]
  rw [hue, huniv, Finset.card_univ, Fintype.card_fin]

lemma fullyDiff_subset_farSet {v : ArrVertex n k}
    {S : Finset (ArrVertex n k)} (hS : IsPartialStar v S) (hk : 3 ≤ k) :
    fullyDiff v ⊆ farSet S := by
  intro x hx
  rw [mem_farSet_iff]
  constructor
  · intro hxS
    have hle := hue_le_one_of_mem_partialStar hS hxS
    have heq := hue_eq_card_of_mem_fullyDiff hx
    omega
  · intro hxBoundary
    obtain ⟨-, u, huS, hux⟩ := (mem_externalBoundarySet_iff).1 hxBoundary
    have hle_u := hue_le_one_of_mem_partialStar hS huS
    have hle_x := hue_le_succ_of_adjacent v u x hux
    have heq := hue_eq_card_of_mem_fullyDiff hx
    omega

end Arrangement
