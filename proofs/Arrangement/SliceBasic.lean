import Arrangement.ArrDefs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-!
# Basic last-coordinate slice definitions

Core definitions for slicing `A(n,k+1)` by the last coordinate, kept below the
slice-identity and hull-recurrence modules.
-/

namespace Arrangement
open Finset

noncomputable section
open Classical

variable {n k : ℕ}

/-- Delete the last coordinate. -/
def projLast (v : ArrVertex n (k + 1)) : ArrVertex n k :=
  ⟨fun i => v.1 i.castSucc, by
    intro i j hij
    have h := v.2 hij
    exact Fin.castSucc_inj.mp h⟩

/-- Last coordinate symbol. -/
def lastSym (v : ArrVertex n (k + 1)) : Fin n := v.1 (Fin.last k)

/-- A projection word avoids symbol `s`. -/
def Avoids (s : Fin n) (w : ArrVertex n k) : Prop :=
  ∀ i, w.1 i ≠ s

/-- Extend a length-`k` word by a final symbol not already present. -/
def appendLast (w : ArrVertex n k) (s : Fin n) (hs : Avoids s w) :
    ArrVertex n (k + 1) :=
  ⟨Fin.lastCases s (fun i => w.1 i), by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j =>
            have hjs : s = w.1 j := by
              simpa using hij
            exact False.elim (hs j hjs.symm)
    | cast i =>
        induction j using Fin.lastCases with
        | last =>
            have his : w.1 i = s := by
              simpa using hij
            exact False.elim (hs i his)
        | cast j =>
            exact congrArg Fin.castSucc (w.2 (by simpa using hij))⟩

/-- Projection pool of a set. -/
def projectionPool (S : Finset (ArrVertex n (k + 1))) : Finset (ArrVertex n k) :=
  S.image projLast

/-- Slice at final symbol `s`. -/
def sliceAt (S : Finset (ArrVertex n (k + 1))) (s : Fin n) : Finset (ArrVertex n k) :=
  (S.filter (fun v => lastSym v = s)).image projLast

/-- Boundary of a slice inside the alphabet avoiding `s`. -/
def sliceBoundary (s : Fin n) (Q : Finset (ArrVertex n k)) : Finset (ArrVertex n k) :=
  Finset.univ.filter (fun w => Avoids s w ∧ w ∉ Q ∧ ∃ q ∈ Q, arr_adjacent q w)

/-- External boundary set in `A(n, k+1)`. -/
def extSet (S : Finset (ArrVertex n (k + 1))) : Finset (ArrVertex n (k + 1)) :=
  Finset.univ.filter (fun w => w ∉ S ∧ ∃ v ∈ S, arr_adjacent v w)

end
end Arrangement
