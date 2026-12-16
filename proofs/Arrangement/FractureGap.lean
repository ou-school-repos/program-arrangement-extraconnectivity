import Arrangement.Claims
import Arrangement.FractureArith
import Arrangement.HullSliceRecurrence

/-!
# Geometric part of the power-of-two fracture gap

For `S ⊆ A(n, k+1)` with `|S| = 2^d`, slice by the last coordinate.  The
deficit decomposition (`HullSliceRecurrence`) together with the partition gap
(`FractureArith`) gives `defect S + (d−1) ≤ E(2^d)` whenever the positive slice
sizes form at least two parts other than `(2^(d-1), 2^(d-1))`.

This module imports `Claims` one-way (for `defect`, `IsBox`) and is not imported
by it.
-/

namespace Arrangement

open Finset

noncomputable section
open Classical

variable {n k : ℕ}

/-- The positive last-coordinate slice sizes of `S`, in symbol order. -/
def posSliceSizes (S : Finset (ArrVertex n (k + 1))) : List ℕ :=
  ((List.finRange n).map (fun s => (sliceAt S s).card)).filter (fun a => 0 < a)

lemma fg_sum_filter_pos (l : List ℕ) : (l.filter (fun a => 0 < a)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : 0 < a
    · simp [h, ih]
    · have : a = 0 := by omega
      subst this; simp [ih]

lemma fg_foldr_max_filter_pos (l : List ℕ) :
    (l.filter (fun a => 0 < a)).foldr max 0 = l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : 0 < a
    · simp [h, ih]
    · have : a = 0 := by omega
      subst this; simp [ih]

lemma fg_map_E_sum_filter_pos (l : List ℕ) :
    ((l.filter (fun a => 0 < a)).map E_seq).sum = (l.map E_seq).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : 0 < a
    · simp [h, ih]
    · have : a = 0 := by omega
      subst this; simp [ih, E_seq]

lemma posSliceSizes_pos (S : Finset (ArrVertex n (k + 1))) :
    ∀ a ∈ posSliceSizes S, 0 < a := by
  intro a ha
  unfold posSliceSizes at ha
  simpa using (List.mem_filter.mp ha).2

lemma posSliceSizes_sum (S : Finset (ArrVertex n (k + 1))) :
    (posSliceSizes S).sum = S.card := by
  unfold posSliceSizes
  rw [fg_sum_filter_pos, ← Fin.sum_univ_def]
  exact sum_card_sliceAt S

lemma posSliceSizes_max (S : Finset (ArrVertex n (k + 1))) :
    (posSliceSizes S).foldr max 0 = maxSliceSize S := by
  unfold posSliceSizes maxSliceSize
  rw [fg_foldr_max_filter_pos]

lemma posSliceSizes_E (S : Finset (ArrVertex n (k + 1))) :
    ((posSliceSizes S).map E_seq).sum = ∑ s : Fin n, E_seq (sliceAt S s).card := by
  unfold posSliceSizes
  rw [fg_map_E_sum_filter_pos, Fin.sum_univ_def, List.map_map]
  rfl

/-- **Many-slice case.** If `|S| = 2^d`, `d ≥ 1`, and the positive last-coordinate
slice sizes form at least two parts other than `(2^(d-1), 2^(d-1))`, then
`defect S + (d−1) ≤ E(2^d)`. -/
theorem many_slice_deficit (d : ℕ) (S : Finset (ArrVertex n (k + 1))) (hd : 1 ≤ d)
    (hS : S.card = 2 ^ d) (hlen : 2 ≤ (posSliceSizes S).length)
    (hne : posSliceSizes S ≠ [2 ^ (d - 1), 2 ^ (d - 1)]) :
    Claims.PaperLevel.defect S + (d - 1) ≤ E_seq (2 ^ d) := by
  have hgap := partition_gap_arith d (posSliceSizes S) hd (posSliceSizes_pos S)
    hlen (by rw [posSliceSizes_sum, hS]) hne
  rw [posSliceSizes_E, posSliceSizes_max] at hgap
  obtain ⟨hM, hsum, hdec⟩ := deficit_slice_decomposition S
  have hbound := sum_unique_roots_lower_bound S.card S rfl
  have hMR : maxSliceSize S ≤ S.card := hM.trans (card_pool_le S)
  unfold Claims.PaperLevel.defect
  rw [hS] at hdec hsum hMR hbound ⊢
  omega

end

end Arrangement
