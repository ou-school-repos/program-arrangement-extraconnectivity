import Arrangement.Claims
import Arrangement.FractureArith

/-!
# `PartitionGapArithmetic` holds

`Claims.PaperLevel.PartitionGapArithmetic` was a paper-proved `Prop` with Lean
status "open".  `FractureArith.partition_gap_arith` proves it; this module states
that against the `Prop` itself.  It is separate from `Claims.lean` so the digest
can adopt it later without a dependency cycle.

This is only the arithmetic sublemma.  `PowerOfTwoFractureGap` (the geometric
statement) is still open: its equal-slice case and the equality-forces-a-box
direction need separate proofs.
-/

namespace Arrangement.Claims

/-- The power-of-two partition gap holds. -/
theorem partitionGapArithmetic_holds : PaperLevel.PartitionGapArithmetic :=
  Arrangement.partition_gap_arith

end Arrangement.Claims
