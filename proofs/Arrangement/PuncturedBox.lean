import Arrangement.PuncturedBoxArith
import Arrangement.FractureGap
import Arrangement.HammingKappa

/-!
# Punctured-box rigidity: structural steps

Step 1: a `(2^(j+2)−1)`-set of maximum defect has exactly two nonempty last-coordinate
slices, of sizes `2^(j+1)` and `2^(j+1)−1`.
-/

namespace Arrangement

open Classical

private lemma foldr_max_le_sum (l : List ℕ) : l.foldr max 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.foldr, List.sum_cons]; omega

/-- **Step 1.** Slice sizes of a maximum-defect `(2^(j+2)−1)`-set. -/
theorem punctured_slices {n j : ℕ} (hj : 1 ≤ j)
    (S : Finset (ArrVertex n ((j + 1) + 1))) (hcard : S.card = 2 ^ (j + 2) - 1)
    (hD : Claims.PaperLevel.defect S = E_seq S.card) :
    ∃ s1 s2 : Fin n, s1 ≠ s2 ∧ (sliceAt S s1).card = 2 ^ (j + 1) ∧
      (sliceAt S s2).card = 2 ^ (j + 1) - 1 ∧
      ∀ s, s ≠ s1 → s ≠ s2 → (sliceAt S s).card = 0 := by
  obtain ⟨-, hpart, hslice⟩ := zero_deficit_slice_decomposition S hD.symm
  have hbd : ∀ s : Fin n, (sliceAt S s).card ≤ 3 * 2 ^ j := by
    intro s
    have h := hslice s
    unfold Claims.PaperLevel.defect at h
    have := defect_eq_E_seq_le_three_two_pow (n := n) (k := j + 1) (by omega)
      (sliceAt S s) rfl h.symm
    simpa using this
  have hl_bd : ∀ a ∈ posSliceSizes S, a ≤ 3 * 2 ^ j := by
    intro a ha
    unfold posSliceSizes at ha
    obtain ⟨hm, -⟩ := List.mem_filter.mp ha
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hm
    exact hbd s
  have hsum := posSliceSizes_sum S
  have hmax := posSliceSizes_max S
  have hE := posSliceSizes_E S
  have hle := foldr_max_le_sum (posSliceSizes S)
  have heq : E_seq (posSliceSizes S).sum + (posSliceSizes S).foldr max 0 =
      ((posSliceSizes S).map E_seq).sum + (posSliceSizes S).sum := by
    rw [hsum, hmax, hE]
    rw [hsum, hmax] at hle
    omega
  have hperm := two_slice_forced hj (posSliceSizes_pos S) hl_bd
    (by rw [hsum, hcard]) heq
  have hmem : ∀ x, x ∈ posSliceSizes S ↔ ∃ s, 0 < (sliceAt S s).card ∧ (sliceAt S s).card = x := by
    intro x
    unfold posSliceSizes
    simp only [List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨s, rfl⟩, hp⟩; exact ⟨s, hp, rfl⟩
    · rintro ⟨s, hp, rfl⟩; exact ⟨⟨s, rfl⟩, hp⟩
  have h2pos : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨s1, -, hs1⟩ := (hmem _).mp (hperm.mem_iff.mpr (by simp : 2 ^ (j + 1) ∈ [2 ^ (j + 1) - 1, 2 ^ (j + 1)]))
  obtain ⟨s2, -, hs2⟩ := (hmem _).mp (hperm.mem_iff.mpr (by simp : 2 ^ (j + 1) - 1 ∈ [2 ^ (j + 1) - 1, 2 ^ (j + 1)]))
  have hne : s1 ≠ s2 := by
    intro h; subst h; omega
  have hlen : (Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)).card = 2 := by
    rw [← length_posSliceSizes, hperm.length_eq]; rfl
  refine ⟨s1, s2, hne, hs1, hs2, ?_⟩
  intro s h1 h2
  by_contra hs
  have hsub : ({s1, s2, s} : Finset (Fin n)) ⊆
      Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl <;> omega
  have := Finset.card_le_card hsub
  rw [hlen, Finset.card_insert_of_notMem (by simp [hne, Ne.symm h1]),
    Finset.card_insert_of_notMem (by simp [Ne.symm h2])] at this
  simp at this

end Arrangement
