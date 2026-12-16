import Arrangement.FiberCascadeResearch

/-!
# Arithmetic endpoint of the proposed A(10,5) heavy/light cascade

This file isolates and proves the numerical last step of the proposed
finite-slack cascade.  Its hypotheses are the slice-remainder and
cross-edge-count estimates; those graph-theoretic estimates are deliberately
not asserted here.
-/

namespace Arrangement

/-- Given the proposed heavy/light accounting, a surviving component outside
the light-slice giant has at most 60 vertices.  The three cases correspond to
zero, one, or two heavy last-symbol slices. -/
theorem a105_heavy_light_arithmetic_cap
    {h rem f p c : ℕ}
    (hh : h ≤ 2)
    (hrem : rem ≤ if h = 0 then 25 else if h = 1 then 17 else 8)
    (hf : f ≤ if h = 0 then 297 else if h = 1 then 197 else 97)
    (hedge : (6 - h) * p ≤ f + rem)
    (hcomp : c ≤ h * p + rem) :
    c ≤ 60 := by
  interval_cases h <;> simp at * <;> omega

/-- In the no-heavy-slice case, the proposed light-remainder accounting is
already below the first unresolved component size. -/
theorem a105_no_heavy_remainder_lt_26 {rem c : ℕ}
    (hrem : rem ≤ 25) (hcomp : c ≤ rem) : c < 26 := by omega

end Arrangement
