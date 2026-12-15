import Mathlib.Tactic

/-!
# Arithmetic lemmas for the slice-bound relaxation

These small lemmas isolate the natural-number arithmetic used when a slice
boundary loses points to a projection pool.  The combinatorial absorption
claims are documented separately; this file only formalizes their arithmetic
consequences.
-/

namespace Arrangement

/-- Rewrite the residual after at most `f` projection incidences have been
used. The hypothesis says that the slice's `a` words and its `f` pool words
fit inside the pool of size `P`. -/
theorem slice_residual_rewrite (phi P a f : ℕ) (h : f + a ≤ P) :
    max 0 (phi - (P - f - a)) = max 0 (phi + a + f - P) := by
  omega

/-- The zero-incidence residual forced by both the projection pool and an
absorption cap. -/
def slice_residual_base (phi P a cap : ℕ) : ℕ :=
  max (max 0 (phi + a - P)) (max 0 (phi - cap))

/-- Number of incidences that can be assigned before the raw pool residual
exceeds the zero-incidence floor, capped by the slice's total capacity. -/
def slice_residual_useful (phi P a base : ℕ) : ℕ :=
  min (P - a) (P + base - phi - a)

/-- Residual after `f` incidences, including the independent absorption cap. -/
def slice_residual (phi P a f cap : ℕ) : ℕ :=
  max (max 0 (phi + a + f - P)) (max 0 (phi - cap))

/-- Exact piecewise-linear form of the residual used by the incidence
allocation relaxation. -/
theorem slice_residual_allocation_identity
    (phi P a f cap : ℕ) (hf : f ≤ P - a) :
    slice_residual phi P a f cap =
      slice_residual_base phi P a cap +
        max 0 (f - slice_residual_useful phi P a
          (slice_residual_base phi P a cap)) := by
  unfold slice_residual slice_residual_base slice_residual_useful
  omega

/-- Any incidence allocation meeting quota `q` pays at least the quota in
excess of the total per-slice useful capacities. This is the global
`max(0, quota - freecap)` step in the slice relaxation. -/
theorem sum_incidence_excess_lower_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f u : ι → ℕ) (q : ℕ)
    (hquota : q ≤ ∑ i, f i) :
    max 0 (q - ∑ i, u i) ≤ ∑ i, max 0 (f i - u i) := by
  have hpoint : ∀ i, f i ≤ u i + max 0 (f i - u i) := by
    intro i
    omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpoint i
  rw [Finset.sum_add_distrib] at hsum
  omega

/-- Summing the exact per-slice allocation identity yields the global
base-residual plus quota-overflow lower bound used in the slice relaxation. -/
theorem sum_slice_residual_lower_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (phi P a f cap : ι → ℕ) (q : ℕ)
    (hf : ∀ i, f i ≤ P i - a i)
    (hquota : q ≤ ∑ i, f i) :
    (∑ i, slice_residual (phi i) (P i) (a i) (f i) (cap i)) ≥
      (∑ i, slice_residual_base (phi i) (P i) (a i) (cap i)) +
        max 0 (q - ∑ i, slice_residual_useful (phi i) (P i) (a i)
          (slice_residual_base (phi i) (P i) (a i) (cap i))) := by
  have hsum :
      (∑ i, slice_residual (phi i) (P i) (a i) (f i) (cap i)) =
        (∑ i, slice_residual_base (phi i) (P i) (a i) (cap i)) +
          ∑ i, max 0 (f i - slice_residual_useful (phi i) (P i) (a i)
            (slice_residual_base (phi i) (P i) (a i) (cap i))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact slice_residual_allocation_identity (phi i) (P i) (a i) (f i)
      (cap i) (hf i)
  have hexcess := sum_incidence_excess_lower_bound f
    (fun i => slice_residual_useful (phi i) (P i) (a i)
      (slice_residual_base (phi i) (P i) (a i) (cap i))) q hquota
  rw [hsum]
  omega

end Arrangement
