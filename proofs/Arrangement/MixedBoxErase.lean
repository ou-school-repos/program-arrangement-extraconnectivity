import Arrangement.MixedBoxFiberExact

/-!
# Cross-collisions after erasing points from a disjoint-pool box

For a full product box `poolBox P` with pairwise-disjoint coordinate pools,
every external vertex with two coordinate-boundary directions must lie inside
the box.  Consequently, erasing a set `T` from the box leaves at most
`|T| (K − 1)` cross-collisions.
-/

namespace Arrangement

open Finset Classical

lemma mult_le_coords {n k : ℕ} (V : Finset (ArrVertex n k))
    (w : ArrVertex n k) : mult V w ≤ k := by
  unfold mult
  calc
    (Finset.univ.filter (fun p : Fin k => w ∈ coord_boundary V p)).card
        ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
    _ = k := by simp

/-- Erasing `T` from a disjoint-pool box yields at most `|T|(K−1)`
cross-collisions. -/
theorem cross_collisions_erase_poolBox_le {n k : ℕ}
    (Pbox : Fin k → Finset (Fin n)) (T : Finset (ArrVertex n k)) :
    cross_collisions (poolBox Pbox \ T) ≤ T.card * (k - 1) := by
  classical
  set P := poolBox Pbox with hP
  set C := P \ T with hC
  have hCsub : C ⊆ P := Finset.sdiff_subset
  -- If `w ∉ T`, then `w` lies in at most one coordinate boundary of `C`.
  have houtside : ∀ w : ArrVertex n k, w ∉ T → mult C w ≤ 1 := by
    intro w hwT
    by_cases hwC : w ∈ C
    · have hzero : mult C w = 0 := mult_eq_zero_of_mem C hwC
      omega
    · have hwP : w ∉ P := by
        intro hwP'
        apply hwC
        rw [hC, Finset.mem_sdiff]
        exact ⟨hwP', hwT⟩
      have hnot : ¬ ∀ p, w.1 p ∈ Pbox p := by simpa [P, mem_poolBox] using hwP
      push Not at hnot
      obtain ⟨r, hr⟩ := hnot
      have hcard1 : (Finset.univ.filter (fun p : Fin k =>
          w ∈ coord_boundary C p)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro p hp q hq
        have hp' : w ∈ coord_boundary C p :=
          (Finset.mem_filter.mp hp).2
        have hq' : w ∈ coord_boundary C q :=
          (Finset.mem_filter.mp hq).2
        have hp2 : w ∉ C ∧ ∃ v ∈ C, drop_pos w p = drop_pos v p := by
          simpa [coord_boundary] using hp'
        have hq2 : w ∉ C ∧ ∃ v ∈ C, drop_pos w q = drop_pos v q := by
          simpa [coord_boundary] using hq'
        obtain ⟨-, vp, hvpC, hdropp⟩ := hp2
        obtain ⟨-, vq, hvqC, hdropq⟩ := hq2
        have hvpP : vp ∈ P := hCsub hvpC
        have hvqP : vq ∈ P := hCsub hvqC
        have hpr : p = r := by
          by_contra hne
          have hwr : w.1 r = vp.1 r := by
            have := congrFun hdropp ⟨r, fun h => hne h.symm⟩
            simpa [drop_pos] using this
          exact hr (hwr ▸ (mem_poolBox.mp hvpP) r)
        have hqr : q = r := by
          by_contra hne
          have hwr : w.1 r = vq.1 r := by
            have := congrFun hdropq ⟨r, fun h => hne h.symm⟩
            simpa [drop_pos] using this
          exact hr (hwr ▸ (mem_poolBox.mp hvqP) r)
        omega
      simpa [mult] using hcard1
  -- Pointwise bound by the indicator of `T`.
  have hterm : ∀ w : ArrVertex n k,
      mult C w - 1 ≤ if w ∈ T then k - 1 else 0 := by
    intro w
    by_cases hwT : w ∈ T
    · simp only [hwT, ite_true]
      exact Nat.sub_le_sub_right (mult_le_coords C w) 1
    · simp only [hwT, ite_false]
      have := houtside w hwT
      omega
  have hX := cross_collisions_eq_sum C
  rw [hX]
  calc
    (∑ w : ArrVertex n k, (mult C w - 1))
        ≤ ∑ w : ArrVertex n k, (if w ∈ T then k - 1 else 0) :=
          Finset.sum_le_sum (fun w _ => hterm w)
    _ = ∑ w ∈ T, (k - 1) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = T.card * (k - 1) := by rw [Finset.sum_const, smul_eq_mul]

end Arrangement
