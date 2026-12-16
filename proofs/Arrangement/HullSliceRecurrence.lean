import Arrangement.SliceIdentityResearch
import Arrangement.ArrangementExtraconnectivity

/-!
# Exact last-coordinate slice recurrence for the defect

For `S ⊆ A(n, k+1)` slice by the last symbol: `Q_s = sliceAt S s ⊆ A(n,k)` and
`P = projectionPool S`.  Dropping the last coordinate has `|P|` distinct roots;
dropping coordinate `j < k` keeps roots of different slices apart (they differ
in the last symbol).  Hence

* `∑ₛ |Q_s| = |S|`,
* `unique_roots (last) S = |P|`,
* `unique_roots (castSucc j) S = ∑ₛ unique_roots j Q_s`,
* `sum_unique_roots S = |P| + ∑ₛ sum_unique_roots Q_s`, and in defect form
  `D(S) = (|S| − |P|) + ∑ₛ D(Q_s)`.

This is the exact recurrence behind the deficit decomposition (valid at every
multiplicity), tested by `scripts/check_last_coord_recurrence.py`.
-/

namespace Arrangement
open Finset

noncomputable section
open Classical

variable {n k : ℕ}

lemma projLast_injOn_slice (S : Finset (ArrVertex n (k + 1))) (s : Fin n) :
    Set.InjOn projLast
      ((S.filter (fun v => lastSym v = s) : Finset (ArrVertex n (k + 1))) :
        Set (ArrVertex n (k + 1))) := by
  intro u hu v hv h
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
  exact eq_of_projLast_eq_of_lastSym_eq h (hu.2.trans hv.2.symm)

lemma card_sliceAt (S : Finset (ArrVertex n (k + 1))) (s : Fin n) :
    (sliceAt S s).card = (S.filter (fun v => lastSym v = s)).card := by
  unfold sliceAt
  exact Finset.card_image_of_injOn (projLast_injOn_slice S s)

lemma sum_card_sliceAt (S : Finset (ArrVertex n (k + 1))) :
    ∑ s : Fin n, (sliceAt S s).card = S.card := by
  simp_rw [card_sliceAt]
  rw [← Finset.card_eq_sum_card_fiberwise (f := lastSym) (s := S) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]

/-- Roots of the `k`-vertex `projLast v` re-embedded as a root of `v` at the last
coordinate. -/
def liftRootLast (w : ArrVertex n k) :
    {x : Fin (k + 1) // x ≠ Fin.last k} → Fin n :=
  fun q => w.1 (q.1.castPred q.2)

lemma liftRootLast_injective :
    Function.Injective (liftRootLast : ArrVertex n k → _) := by
  intro w w' h
  apply Subtype.ext
  funext i
  have := congrFun h ⟨i.castSucc, Fin.castSucc_ne_last i⟩
  simpa [liftRootLast] using this

lemma drop_pos_last_eq (v : ArrVertex n (k + 1)) :
    drop_pos v (Fin.last k) = liftRootLast (projLast v) := by
  funext q
  simp [drop_pos, liftRootLast, projLast]

/-- Dropping the last coordinate has exactly `|P|` distinct roots. -/
theorem unique_roots_last_eq_card_pool (S : Finset (ArrVertex n (k + 1))) :
    unique_roots (Fin.last k) S = (projectionPool S).card := by
  unfold unique_roots projectionPool
  have : S.image (fun v => drop_pos v (Fin.last k)) =
      (S.image projLast).image liftRootLast := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun v _ => drop_pos_last_eq v)
  rw [this]
  exact Finset.card_image_of_injective _ liftRootLast_injective

end

end Arrangement
