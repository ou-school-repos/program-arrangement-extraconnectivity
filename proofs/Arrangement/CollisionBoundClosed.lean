import Arrangement.MaxDefectCollisions
import Arrangement.SliceBoxFiber

/-!
# Unconditional top collision bound

Discharges the box-fiber hypothesis of `cross_collisions_le_Xi_of_box_fiber` with
`box_fiber_collision_bound`.
-/

namespace Arrangement

/-- **Top collision bound.** A maximum-defect `R`-set in `A(n,K)` has at most `Xi K R`
cross-collisions. -/
theorem cross_collisions_le_Xi :
    ∀ (K : ℕ), 1 ≤ K →
      ∀ {n R : ℕ} (S : Finset (ArrVertex n K)),
        S.card = R → Claims.PaperLevel.defect S = E_seq R →
        cross_collisions S ≤ Xi K R :=
  cross_collisions_le_Xi_of_box_fiber (by
    intro m k r b s P Q hQP hQavoid hBox _hPcard hQcard hQdef
    exact box_fiber_collision_bound s hQP hQavoid hBox hQcard hQdef)

end Arrangement
