import Arrangement.LevRudnevSlope
import Arrangement.HullSliceRecurrence

/-!
# The all-volume `σ`-deficit decomposition

`U(S) - σ_{k+1}(|S|)` splits into three nonnegative parts at every volume: the
pool excess over the largest slice, the slack in Lev–Rudnev Theorem 2.4, and
the deficits of the slices.
-/

namespace Arrangement

open Finset Classical

/-- Every set has at least `σ_K(|W|)` roots. -/
theorem sigma_le_sum_unique_roots {n K : ℕ} (W : Finset (ArrVertex n K)) :
    sigma K W.card ≤ sum_unique_roots W := by
  have hD := defect_le_Fk K W
  unfold Claims.PaperLevel.defect at hD
  rw [Fk_eq_cube] at hD
  unfold cube at hD
  have h1 := sigma_le_mul K W.card
  have h2 := sum_unique_roots_le W
  have e : K * W.card = W.card * K := Nat.mul_comm _ _
  omega

/-- The Theorem 2.4 slack of a slicing is nonnegative. -/
theorem sigma_le_max_add_sum {n k : ℕ} (S : Finset (ArrVertex n (k + 1))) (s0 : Fin n)
    (hmax : ∀ s, (sliceAt S s).card ≤ (sliceAt S s0).card) :
    sigma (k + 1) S.card ≤
      (sliceAt S s0).card + ∑ s : Fin n, sigma k (sliceAt S s).card := by
  set L := (Finset.univ : Finset (Fin n)).toList.map (fun s => (sliceAt S s).card) with hL
  have hsum : L.sum = S.card := by
    rw [hL, Finset.sum_map_toList]; exact sum_card_sliceAt S
  have hT := T24_all (k + 1) (by omega) (sliceAt S s0).card L
    (List.mem_map.mpr ⟨s0, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
    (fun x hx => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      exact hmax s)
  rw [hsum, Nat.add_sub_cancel, hL, List.map_map, Finset.sum_map_toList] at hT
  exact hT

/-- **All-volume deficit decomposition.** With `M` the largest slice, `P` the
projection pool and `U` the number of roots, all three summands on the right are
genuine (nonnegative) differences. -/
theorem sigma_deficit_decomposition {n k : ℕ} (S : Finset (ArrVertex n (k + 1)))
    (s0 : Fin n) (hmax : ∀ s, (sliceAt S s).card ≤ (sliceAt S s0).card) :
    sum_unique_roots S - sigma (k + 1) S.card =
      ((projectionPool S).card - (sliceAt S s0).card) +
      ((sliceAt S s0).card + ∑ s : Fin n, sigma k (sliceAt S s).card -
        sigma (k + 1) S.card) +
      ∑ s : Fin n, (sum_unique_roots (sliceAt S s) - sigma k (sliceAt S s).card) := by
  have hrec := sum_unique_roots_slice S
  have hP : (sliceAt S s0).card ≤ (projectionPool S).card :=
    Finset.card_le_card (sliceAt_subset_pool S s0)
  have hT := sigma_le_max_add_sum S s0 hmax
  have hsl : ∀ s ∈ (Finset.univ : Finset (Fin n)),
      sigma k (sliceAt S s).card ≤ sum_unique_roots (sliceAt S s) :=
    fun s _ => sigma_le_sum_unique_roots _
  have hle := Finset.sum_le_sum hsl
  rw [Finset.sum_tsub_distrib _ hsl]
  have := sigma_le_sum_unique_roots S
  omega

end Arrangement
