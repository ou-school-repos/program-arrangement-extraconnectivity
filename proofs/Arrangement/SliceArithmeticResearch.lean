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

end Arrangement
