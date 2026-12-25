import Arrangement.SliceBasic
import Arrangement.ProfileBridge
import Mathlib.Tactic

/-!
# Two-coordinate facts for the three-coordinate slice reduction

This leaf records the finite-set projection facts used by the `A(n,3)` slice
argument.  It is deliberately kept separate from the finite certificate.
-/

namespace Arrangement

open Finset

noncomputable section
open Classical

/-- First-coordinate symbols appearing in a set of two-coordinate words. -/
def proj0Two {n : ℕ} (Q : Finset (ArrVertex n 2)) : Finset (Fin n) :=
  Q.image fun x => x.1 0

/-- Second-coordinate symbols appearing in a set of two-coordinate words. -/
def proj1Two {n : ℕ} (Q : Finset (ArrVertex n 2)) : Finset (Fin n) :=
  Q.image fun x => x.1 1

/-- A word avoiding `s` is in the slice closure of `Q` precisely when one of
its coordinate symbols occurs in the corresponding projection of `Q`. -/
theorem mem_union_sliceBoundary_two {n : ℕ} (s : Fin n)
    (Q : Finset (ArrVertex n 2)) (w : ArrVertex n 2) (hw : Avoids s w) :
    w ∈ Q ∪ sliceBoundary s Q ↔
      w.1 0 ∈ proj0Two Q ∨ w.1 1 ∈ proj1Two Q := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with hQ | hB
    · left
      exact Finset.mem_image.mpr ⟨w, hQ, rfl⟩
    · have hBw := Finset.mem_filter.mp hB |>.2.1
      have hnot := Finset.mem_filter.mp hB |>.2.2.1
      obtain ⟨q, hq, hAdj⟩ := Finset.mem_filter.mp hB |>.2.2.2
      have hsame : q.1 0 = w.1 0 ∨ q.1 1 = w.1 1 := by
        by_contra hn
        push Not at hn
        have htwo : (Finset.univ.filter
            (fun p : Fin 2 => q.1 p ≠ w.1 p)) = Finset.univ := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          fin_cases p <;> simp_all
        change (Finset.univ.filter (fun p : Fin 2 => q.1 p ≠ w.1 p)).card = 1 at hAdj
        rw [htwo] at hAdj
        norm_num at hAdj
      rcases hsame with h0 | h1
      · exact Or.inl (Finset.mem_image.mpr ⟨q, hq, h0⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨q, hq, h1⟩)
  · intro h
    by_cases hwQ : w ∈ Q
    · exact Finset.mem_union.mpr (Or.inl hwQ)
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hw, hwQ, ?_⟩
      rcases h with h0 | h1
      · obtain ⟨q, hq, hq0⟩ := Finset.mem_image.mp h0
        refine ⟨q, hq, ?_⟩
        have hdiff : q.1 1 ≠ w.1 1 := by
          intro heq
          have hEq : w = q := by
            apply Subtype.ext
            funext p
            fin_cases p
            · exact hq0.symm
            · exact heq.symm
          exact hwQ (hEq ▸ hq)
        have hfilter : (Finset.univ.filter
            (fun p : Fin 2 => q.1 p ≠ w.1 p)) = {1} := by
          ext p
          fin_cases p <;> simp [hq0, hdiff]
        unfold arr_adjacent
        rw [hfilter]
        simp
      · obtain ⟨q, hq, hq1⟩ := Finset.mem_image.mp h1
        refine ⟨q, hq, ?_⟩
        have hdiff : q.1 0 ≠ w.1 0 := by
          intro heq
          have hEq : w = q := by
            apply Subtype.ext
            funext p
            fin_cases p
            · exact heq.symm
            · exact hq1.symm
          exact hwQ (hEq ▸ hq)
        have hfilter : (Finset.univ.filter
            (fun p : Fin 2 => q.1 p ≠ w.1 p)) = {0} := by
          ext p
          fin_cases p <;> simp [hq1, hdiff]
        unfold arr_adjacent
        rw [hfilter]
        simp

/-- Enlarging the alphabet by `d` symbols adds exactly `d` new external
neighbors for each occupied root, while preserving the collision data. -/
theorem external_neighbors_embed_add_sym {n n' k R : ℕ}
    (hn : n ≤ n') (hkn : k ≤ n) (V : Finset (ArrVertex n k))
    (hV : V.card = R) :
    external_neighbors (V.image (embedVertex hn)) =
      external_neighbors V + (n' - n) * sum_unique_roots V := by
  have hEmbed : (V.image (embedVertex hn)).card = R := by
    rw [Finset.card_image_of_injective]
    · exact hV
    · exact embedVertex_injective hn
  have hU := sum_unique_roots_embed hn V
  have hX := cross_collisions_embed hn V
  have h1 := score_identity V hV hkn
  have h2 := score_identity (V.image (embedVertex hn)) hEmbed (by omega)
  rw [show n' - k = (n - k) + (n' - n) by omega,
      Nat.mul_add] at h2
  rw [hU, hX] at h2
  have hcoef : n - k + (n' - n) + 1 = (n - k + 1) + (n' - n) := by omega
  rw [hcoef] at h2
  have hroots : R * k = (R * k - sum_unique_roots V) + sum_unique_roots V := by
    have hle := sum_unique_roots_le_rk R V hV
    omega
  have hle := sum_unique_roots_le_rk R V hV
  nlinarith [h1, h2, hroots, hle]

end
end Arrangement
