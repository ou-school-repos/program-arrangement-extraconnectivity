import Arrangement.Claims
import Arrangement.FractureGap

/-!
# The power-of-two ladder, unconditionally

`Claims.PaperLevel.power_of_two_ladder` takes the fracture gap as a hypothesis.
`FractureGap.power_of_two_fracture_gap` proves that hypothesis, so the ladder
holds with no assumption.  (Kept as a separate module because `Claims` cannot
import the geometric proof without a dependency cycle.)
-/

namespace Arrangement.Claims

open PaperLevel

/-- **Power-of-two ladder.** For `n − k + 1` large against `R² − R`, a `d`-box of size
`2^d` minimizes the boundary among all `2^d`-sets, and
`Φ + (n−k+1)·E(2^d) = R·k·(n−k)`. No hypotheses beyond the slack. -/
theorem power_of_two_ladder_unconditional
    {n k d : ℕ} (hnk : k ≤ n) {B : Finset (ArrVertex n k)}
    (hB : IsBox d B) (hcard : B.card = 2 ^ d)
    (hslack : 2 ^ d * 2 ^ d - 2 ^ d < max 1 (d - 1) * (n - k + 1)) :
    (∀ S : Finset (ArrVertex n k), S.card = 2 ^ d →
        external_neighbors B ≤ external_neighbors S) ∧
      boundary_profile (2 ^ d) n k = external_neighbors B ∧
      boundary_profile (2 ^ d) n k + (n - k + 1) * E_seq (2 ^ d) =
        2 ^ d * k * (n - k) :=
  Conditional.power_of_two_ladder Arrangement.power_of_two_fracture_gap hnk hB hcard hslack

end Arrangement.Claims
