import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Edge-isoperimetric bound for six vertices in `Q_4`

We count ordered adjacent pairs in an induced subgraph of the 4-cube.  For a
six-vertex subset the bound `orderedEdges ≤ 14` is the small finite fact used
in the binary-box closure of the `(16,10), P=16` state.
-/

namespace Arrangement
open Finset

/-- The 4-dimensional Boolean cube. -/
abbrev Cube4 := Fin 4 → Bool

/-- Number of coordinates in which two cube vertices differ. -/
def hammingDiff4 (u v : Cube4) : ℕ :=
  (Finset.univ.filter (fun p : Fin 4 => u p ≠ v p)).card

/-- Cube adjacency: Hamming distance one. -/
def cubeAdj4 (u v : Cube4) : Prop := hammingDiff4 u v = 1

instance (u v : Cube4) : Decidable (cubeAdj4 u v) := by
  unfold cubeAdj4; infer_instance

/-- Ordered adjacent pairs inside a cube subset. -/
def orderedCubeEdges (C : Finset Cube4) : ℕ :=
  (C.product C).filter (fun p : Cube4 × Cube4 => cubeAdj4 p.1 p.2) |>.card

/-- Unordered induced edge count. -/
def cubeEdges (C : Finset Cube4) : ℕ := orderedCubeEdges C / 2

/-- Every six-vertex subset of `Q_4` induces at most seven edges.
The finite ordered-edge count is checked by `native_decide`; this finite check
uses Lean's compiler reduction axiom, not a hand-expanded kernel proof. -/
theorem cube4_six_edges_le_seven (C : Finset Cube4) (hC : C.card = 6) :
    cubeEdges C ≤ 7 := by
  have hord : orderedCubeEdges C ≤ 14 := by
    revert C
    native_decide
  unfold cubeEdges
  exact (Nat.div_le_div_right hord).trans (by norm_num)

end Arrangement
