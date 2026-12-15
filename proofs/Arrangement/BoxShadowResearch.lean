import Arrangement.ArrDefs
import Arrangement.CubeEdgeIsoperimetryResearch
import Mathlib.Tactic

/-!
# Shadow count for the canonical binary 4-box in `A(9,4)`

The canonical box maps `Cube4` to words with coordinate `p` taking symbol
`2p` or `2p+1`.  For a subset with six-point complement `C`, the number of
external neighbours outside the box is `4 * (32 - cubeEdges C)`.  This is the
finite shadow identity used in the `(16,10), P=16` closure.
-/

namespace Arrangement
open Finset

/-- Canonical embedding of the 4-cube into `A(9,4)` using symbol pairs
`{0,1}, {2,3}, {4,5}, {6,7}`. -/
def canonBoxWord (v : Cube4) : ArrVertex 9 4 :=
  ⟨fun p : Fin 4 => ⟨2 * p.val + (if v p then 1 else 0), by
      have hp := p.isLt
      omega⟩, by
    intro p q h
    have hval := congrArg Fin.val h
    by_cases hp : v p = true <;> by_cases hq : v q = true <;>
      simp [hp, hq] at hval <;> (apply Fin.ext; omega)⟩

/-- The canonical 16-point binary box in `A(9,4)`. -/
def canonBox : Finset (ArrVertex 9 4) :=
  Finset.univ.image canonBoxWord

/-- External boundary outside the canonical box of the 10-point subset whose
cube complement is `C`. -/
def canonOutsideBoundary (C : Finset Cube4) : ℕ :=
  let B : Finset (ArrVertex 9 4) :=
    (Finset.univ.filter (fun v : Cube4 => v ∉ C)).image canonBoxWord
  (Finset.univ.filter (fun w : ArrVertex 9 4 =>
    w ∉ canonBox ∧ w ∉ B ∧ ∃ b ∈ B, arr_adjacent b w)).card

/-- Exact shadow count for the canonical binary box: for a six-point
complement `C`, the outside-box boundary is `4 * (32 - cubeEdges C)`. -/
theorem canonOutsideBoundary_eq (C : Finset Cube4) (hC : C.card = 6) :
    canonOutsideBoundary C = 4 * (32 - cubeEdges C) := by
  revert C
  native_decide

theorem canonOutsideBoundary_ge_100 (C : Finset Cube4) (hC : C.card = 6) :
    100 ≤ canonOutsideBoundary C := by
  rw [canonOutsideBoundary_eq C hC]
  have hE := cube4_six_edges_le_seven C hC
  omega

end Arrangement
