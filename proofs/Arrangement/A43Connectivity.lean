/-
  A43Connectivity.lean
  ====================
  A kernel-checked finite certificate that `A(4,3)` remains connected after
  deleting any set of at most two vertices.  The graph has 24 vertices and is
  enumerated explicitly; the checker uses 24-bit neighbour masks.
-/

import Arrangement.ExtraConnectivity
import Mathlib.Tactic

set_option autoImplicit false

namespace Arrangement.A43

open Arrangement Arrangement.StarCut

def tuple3 (a b c : Fin 4) : Fin 3 → Fin 4 :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else c

/-- An explicit enumeration of all 24 vertices of `A(4,3)`. -/
def verts43 : List (ArrVertex 4 3) := [
  ⟨tuple3 0 1 2, by decide⟩,
  ⟨tuple3 0 1 3, by decide⟩,
  ⟨tuple3 0 2 1, by decide⟩,
  ⟨tuple3 0 2 3, by decide⟩,
  ⟨tuple3 0 3 1, by decide⟩,
  ⟨tuple3 0 3 2, by decide⟩,
  ⟨tuple3 1 0 2, by decide⟩,
  ⟨tuple3 1 0 3, by decide⟩,
  ⟨tuple3 1 2 0, by decide⟩,
  ⟨tuple3 1 2 3, by decide⟩,
  ⟨tuple3 1 3 0, by decide⟩,
  ⟨tuple3 1 3 2, by decide⟩,
  ⟨tuple3 2 0 1, by decide⟩,
  ⟨tuple3 2 0 3, by decide⟩,
  ⟨tuple3 2 1 0, by decide⟩,
  ⟨tuple3 2 1 3, by decide⟩,
  ⟨tuple3 2 3 0, by decide⟩,
  ⟨tuple3 2 3 1, by decide⟩,
  ⟨tuple3 3 0 1, by decide⟩,
  ⟨tuple3 3 0 2, by decide⟩,
  ⟨tuple3 3 1 0, by decide⟩,
  ⟨tuple3 3 1 2, by decide⟩,
  ⟨tuple3 3 2 0, by decide⟩,
  ⟨tuple3 3 2 1, by decide⟩,
]

lemma verts43_length : verts43.length = 24 := by decide

/-- Indexed vertex of `A(4,3)`. -/
def v43 (i : Fin 24) : ArrVertex 4 3 :=
  verts43.get ⟨i.val, by rw [verts43_length]; exact i.isLt⟩

/-- Adjacency bit masks in the explicit vertex enumeration. -/
def nbrMask : Nat → Nat
  | 0 => 2097186
  | 1 => 32777
  | 2 => 8388632
  | 3 => 518
  | 4 => 131108
  | 5 => 2065
  | 6 => 526464
  | 7 => 8768
  | 8 => 4195840
  | 9 => 392
  | 10 => 67840
  | 11 => 1120
  | 12 => 401408
  | 13 => 36992
  | 14 => 1146880
  | 15 => 24578
  | 16 => 148480
  | 17 => 69648
  | 18 => 8916992
  | 19 => 2359360
  | 20 => 6307840
  | 21 => 1572865
  | 22 => 9437440
  | 23 => 4456452
  | _ => 0

def adjFin (i j : Fin 24) : Bool := (nbrMask i.val).testBit j.val

lemma nbrMask_spec : ∀ i j : Fin 24,
    adjFin i j = decide (arr_adjacent (v43 i) (v43 j)) := by decide

/-- The 24-bit universe mask. -/
def mask24 : Nat := 2 ^ 24 - 1

def nbrUnionFrom : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, A =>
      nbrUnionFrom k A ||| (if A.testBit k then nbrMask k else 0)

def nbrUnion (A : Nat) : Nat := nbrUnionFrom 24 A

def closureStep (del A : Nat) : Nat :=
  (A ||| nbrUnion A) &&& (mask24 ^^^ del)

def closure (del : Nat) : Nat → Nat → Nat
  | 0, A => A
  | fuel + 1, A =>
      let A' := closureStep del A
      if A' = A then A else closure del fuel A'

def startVertex (del : Nat) : Nat :=
  if !(del.testBit 0) then 0 else if !(del.testBit 1) then 1 else 2

def connectedAfterDelete (del : Nat) : Bool :=
  closure del 23 (1 <<< startVertex del) = (mask24 ^^^ del)

/-- All masks of cardinality at most two among 24 vertices. -/
def smallDeletions : List Nat :=
  0 :: (List.range 24).map (fun i => 1 <<< i) ++
    (List.range 24).flatMap (fun i =>
      (List.range 24).filterMap (fun j =>
        if i < j then some ((1 <<< i) ||| (1 <<< j)) else none))

def checkDeletions : Bool :=
  smallDeletions.all fun del =>
    !(del.testBit (startVertex del)) && connectedAfterDelete del

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma checkDeletions_true : checkDeletions = true := by decide

end Arrangement.A43
