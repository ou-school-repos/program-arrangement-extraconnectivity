import Arrangement.PlainRecursionResearch

/-! Structural last-coordinate slice lifting lemmas shared by production proofs.
The finite profile cascade that uses them lives in `Experimental.SliceCascade`.
-/

namespace Arrangement.Cascade

open Arrangement
open Finset

noncomputable section
open Classical

/-- Lift a word in `A(m,k)` to the last-coordinate slice `s` of `A(m+1,k+1)`. -/
def liftSlice {m k : ℕ} (s : Fin (m + 1)) (v : ArrVertex m k) :
    ArrVertex (m + 1) (k + 1) :=
  appendLast (addWord s v) s (addWord_avoids s v)

lemma liftSlice_lastSym {m k : ℕ} (s : Fin (m + 1)) (v : ArrVertex m k) :
    lastSym (liftSlice s v) = s := by
  simp [liftSlice, lastSym_appendLast]

lemma liftSlice_projLast {m k : ℕ} (s : Fin (m + 1)) (v : ArrVertex m k) :
    projLast (liftSlice s v) = addWord s v := by
  simp [liftSlice, projLast_appendLast]

lemma liftSlice_injective {m k : ℕ} (s : Fin (m + 1)) :
    Function.Injective (liftSlice (k := k) s) := by
  intro u v h
  have h1 := congrArg projLast h
  rw [liftSlice_projLast, liftSlice_projLast] at h1
  apply Subtype.ext
  funext i
  have h2 := congrFun (congrArg Subtype.val h1) i
  simp only [addWord] at h2
  exact addSym_injective s h2

lemma arr_adjacent_liftSlice_iff {m k : ℕ} (s : Fin (m + 1))
    (u v : ArrVertex m k) :
    arr_adjacent (liftSlice s u) (liftSlice s v) ↔ arr_adjacent u v := by
  constructor
  · intro h
    have hl : lastSym (liftSlice s u) = lastSym (liftSlice s v) := by
      rw [liftSlice_lastSym, liftSlice_lastSym]
    have hp := arr_adjacent_projLast_of_lastSym_eq hl h
    rw [liftSlice_projLast, liftSlice_projLast] at hp
    have hiff := arr_adjacent_avoidEquiv s (addWord s u) (addWord s v)
      (addWord_avoids s u) (addWord_avoids s v)
    simpa using hiff.mpr hp
  · intro h
    have hiff := arr_adjacent_avoidEquiv s (addWord s u) (addWord s v)
      (addWord_avoids s u) (addWord_avoids s v)
    have hp : arr_adjacent (addWord s u) (addWord s v) := by
      apply hiff.mp
      simpa using h
    exact arr_adjacent_appendLast (addWord_avoids s u) (addWord_avoids s v) hp

lemma projLast_avoids_lastSym {n k : ℕ} (v : ArrVertex n (k + 1)) :
    Avoids (lastSym v) (projLast v) :=
  avoids_lastSym_projLast v

lemma liftSlice_removeWord_projLast {m k : ℕ} (s : Fin (m + 1))
    (x : ArrVertex (m + 1) (k + 1)) (hx : lastSym x = s) :
    liftSlice s (removeWord s (projLast x) (by
      rw [← hx]; exact projLast_avoids_lastSym x)) = x := by
  classical
  let hw : Avoids s (projLast x) := by rw [← hx]; exact projLast_avoids_lastSym x
  apply eq_of_projLast_eq_of_lastSym_eq
  · rw [liftSlice_projLast]
    exact addWord_removeWord s (projLast x) hw
  · rw [liftSlice_lastSym, hx]

lemma mem_liftSlice_image_iff {m k : ℕ} (s : Fin (m + 1))
    (x : ArrVertex (m + 1) (k + 1)) :
    x ∈ (Finset.univ : Finset (ArrVertex m k)).image (liftSlice s) ↔
      lastSym x = s := by
  constructor
  · intro hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hx
    exact liftSlice_lastSym s v
  · intro hx
    refine Finset.mem_image.mpr ⟨removeWord s (projLast x) ?_, Finset.mem_univ _, ?_⟩
    · rw [← hx]; exact projLast_avoids_lastSym x
    · exact liftSlice_removeWord_projLast s x hx

end

end Arrangement.Cascade
