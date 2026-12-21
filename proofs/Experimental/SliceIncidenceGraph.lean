import Experimental.A105FrequencyCoupled
import Arrangement.RootedLayerGraph
import Arrangement.SliceArithmeticResearch
import Mathlib.Tactic

/-!
# Incidence counting for the extra slice stage

The extra-stage allocation has two graph inputs: a pool word can be incident
to a boundary of a secondary slice only when its final symbol avoids that
word, and every pool word belongs to at least one slice.  This leaf isolates
the finite-incidence double count from the rooted-layer and allocation
arithmetic.
-/

namespace Arrangement

/-- If every incidence at `w` uses an available label, and each `w` has at
least one available label at which it is not incident, then the total
incidence count is at most the total available-label count minus one per
word.  This is the abstract form of the `m₀/m₁` extra-budget estimate. -/
theorem incidence_sum_le_available_minus_one
    {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (E : Finset α) (J : Finset ι) (B : ι → Finset α) (A : α → Finset ι)
    (havailable : ∀ i ∈ J, ∀ w ∈ E, w ∈ B i → i ∈ A w)
    (hmiss : ∀ w ∈ E, ∃ i ∈ J, i ∈ A w ∧ w ∉ B i) :
    (∑ i ∈ J, (B i ∩ E).card) ≤
      (∑ w ∈ E, (A w).card) - E.card := by
  have hdouble : (∑ i ∈ J, (B i ∩ E).card) =
      ∑ w ∈ E, (J.filter fun i => w ∈ B i).card := by
    calc
      (∑ i ∈ J, (B i ∩ E).card) =
          ∑ i ∈ J, ∑ w ∈ E, if w ∈ B i then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        have heq : B i ∩ E = E.filter (fun w => w ∈ B i) := by
          ext w
          simp [and_comm]
        rw [heq, Finset.card_filter]
      _ = ∑ w ∈ E, ∑ i ∈ J, if w ∈ B i then 1 else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ w ∈ E, (J.filter fun i => w ∈ B i).card := by
        apply Finset.sum_congr rfl
        intro w hw
        rw [Finset.card_filter]
  rw [hdouble]
  have hpoint : ∀ w ∈ E,
      (J.filter fun i => w ∈ B i).card ≤ (A w).card - 1 := by
    intro w hw
    obtain ⟨i, hiJ, hiA, hnot⟩ := hmiss w hw
    have hsub : (J.filter fun j => w ∈ B j) ⊆ A w := by
      intro j hj
      exact havailable j (Finset.mem_filter.mp hj).1 w hw
        (Finset.mem_filter.mp hj).2
    have hsub' : (J.filter fun j => w ∈ B j) ⊆ (A w).erase i := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, hsub hj⟩
      intro hji
      subst j
      exact hnot (Finset.mem_filter.mp hj).2
    have hcard := Finset.card_le_card hsub'
    have hiAc : i ∈ A w := hiA
    rw [Finset.card_erase_of_mem hiAc] at hcard
    exact hcard
  calc
    (∑ w ∈ E, (J.filter fun i => w ∈ B i).card) ≤
        ∑ w ∈ E, ((A w).card - 1) :=
      Finset.sum_le_sum fun w hw => hpoint w hw
    _ = (∑ w ∈ E, (A w).card) - E.card := by
      have hpos : ∀ w ∈ E, 1 ≤ (A w).card := by
        intro w hw
        obtain ⟨i, _, hiA, _⟩ := hmiss w hw
        exact Finset.card_pos.mpr ⟨i, hiA⟩
      have heq := Finset.sum_tsub_distrib (s := E)
        (f := fun w => (A w).card) (g := fun _ => 1) (fun w hw => hpos w hw)
      simpa using heq

section
open Classical

/-- Apply the abstract double count to the pool left after removing the large
slice.  Each pool word is available only to occupied secondary symbols that
it avoids, and its own slice is one available symbol where it is not a
boundary incidence.

This is the graph input that caps total secondary-slice absorption; combined
with the per-word availability count it yields the `m₀·x + δ·f₀` extra
budget. -/
theorem extra_pool_incidence_available_bound {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1))) (s0 : Fin n) :
    (∑ s ∈ occupiedLastSymbols S \ {s0},
        (sliceBoundary s (sliceAt S s) ∩ (projectionPool S \ sliceAt S s0)).card) ≤
      (∑ w ∈ projectionPool S \ sliceAt S s0,
        ((occupiedLastSymbols S \ {s0}).filter fun s => Avoids s w).card) -
        (projectionPool S \ sliceAt S s0).card := by
  classical
  exact incidence_sum_le_available_minus_one
    (E := projectionPool S \ sliceAt S s0)
    (J := occupiedLastSymbols S \ {s0})
    (fun s => sliceBoundary s (sliceAt S s))
    (fun w => (occupiedLastSymbols S \ {s0}).filter fun s => Avoids s w)
    (by
      intro s hs w hw hinc
      exact Finset.mem_filter.mpr ⟨hs, (mem_sliceBoundary_iff.mp hinc).1⟩)
    (by
      intro w hw
      obtain ⟨v, hvS, hp⟩ :=
        Finset.mem_image.mp (Finset.mem_sdiff.mp hw).1
      have hq : w ∈ sliceAt S (lastSym v) :=
        mem_sliceAt.mpr ⟨v, hvS, rfl, hp⟩
      have hsocc : lastSym v ∈ occupiedLastSymbols S :=
        Finset.mem_image.mpr ⟨v, hvS, rfl⟩
      have hsne : lastSym v ≠ s0 := fun heq =>
        (Finset.mem_sdiff.mp hw).2 (by simpa [heq] using hq)
      have hav : Avoids (lastSym v) w := sliceAt_avoids S (lastSym v) hq
      have hsJ : lastSym v ∈ occupiedLastSymbols S \ {s0} :=
        Finset.mem_sdiff.mpr ⟨hsocc, by simp [hsne]⟩
      refine ⟨lastSym v, hsJ, Finset.mem_filter.mpr ⟨hsJ, hav⟩, ?_⟩
      exact fun hB => (mem_sliceBoundary_iff.mp hB).2.1 hq)

end

end Arrangement
