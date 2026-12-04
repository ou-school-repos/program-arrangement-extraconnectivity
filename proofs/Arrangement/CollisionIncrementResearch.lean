import Arrangement.ArrangementExtraconnectivity

/-!
# One-step cross-collision increment research

This file records the exact Lean interface for the local inequality needed to
prove Hamming collision-maximality. The equivalent natural-number form avoids
subtracting the target when it is negative:

    X(child) + 2 * popcount(t) ≤ X(parent) + 1 + bit_length(t).

The finite-host enumerator is `src/collision_step_exhaustive.cpp`; this research
statement is not part of the capstone dependency chain.

The intended proof will need a structural analysis of how the added vertex's
coordinate roots are covered by the parent, rather than more finite search.
-/

/-- Defect in a fixed arrangement host. -/
def arrangementDefect {n k : ℕ} (S : Finset (ArrVertex n k)) : ℕ :=
  S.card * k - sum_unique_roots S

/-- The proposed local collision increment bound for every maximum-defect
    parent and every one-vertex extension that is also maximum-defect. Here
    `t` is the parent size `R−1`; the `t=0` case corresponds to `R=1`. -/
def CollisionIncrementBound : Prop :=
  ∀ (n k t : ℕ) (S : Finset (ArrVertex n k)) (v : ArrVertex n k),
    S.card = t → v ∉ S →
    arrangementDefect S = E_seq t →
    arrangementDefect (insert v S) = E_seq (t + 1) →
    cross_collisions (insert v S) + 2 * popcount t ≤
      cross_collisions S + 1 + bit_length t

/-- At `t=0`, the displayed target is `1`, as expected for the singleton step. -/
theorem collision_increment_target_zero :
    1 + bit_length 0 - 2 * popcount 0 = 1 := by
  simp [bit_length, popcount]

/-- The displayed natural-number statement is equivalent over integers to
    `ΔX ≤ 1 + bit_length(t) − 2*popcount(t)`. -/
theorem collision_increment_bound_as_int (xChild xParent t : ℕ) :
    (xChild + 2 * popcount t ≤ xParent + 1 + bit_length t) ↔
      ((xChild : ℤ) - xParent ≤
        (1 : ℤ) + bit_length t - 2 * popcount t) := by
  omega
