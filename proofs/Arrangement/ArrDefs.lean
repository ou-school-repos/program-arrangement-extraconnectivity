/-
  ArrDefs.lean
  ============
  Shared definitions for Arrangement Graph A(n,k).

  This module defines the core types and operations used by other files.
-/

import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic

set_option autoImplicit false

variable {n k : ℕ}

-- A vertex in A(n,k) is an injective sequence of k symbols from {0..n-1}
def ArrVertex (n k : ℕ) := { f : Fin k → Fin n // Function.Injective f }

-- Provide Fintype and DecidableEq for ArrVertex (injective functions)
instance {n k : ℕ} : DecidableEq (ArrVertex n k) := by
  unfold ArrVertex; infer_instance

instance {n k : ℕ} : Fintype (ArrVertex n k) := by
  unfold ArrVertex; infer_instance

-- ADJACENCY

/-- Two vertices in A(n,k) are adjacent if they differ in exactly one position. -/
def arr_adjacent {n k : ℕ} (u v : ArrVertex n k) : Prop :=
  (Finset.univ.filter (fun p : Fin k => u.val p ≠ v.val p)).card = 1

instance {n k : ℕ} (u v : ArrVertex n k) : Decidable (arr_adjacent u v) := by
  unfold arr_adjacent; infer_instance

/-- The arrangement graph `A(n,k)`: vertices are `ArrVertex n k` and two
vertices are adjacent exactly when they differ in one coordinate. -/
def Ank (n k : ℕ) : SimpleGraph (ArrVertex n k) where
  Adj := arr_adjacent
  symm := ⟨by
    intro u v h
    simpa [arr_adjacent, ne_comm] using h⟩
  loopless := ⟨by
    intro u h
    simp [arr_adjacent] at h⟩

/-- The paper's explicit adjacency formulation: two vertices agree away from
some coordinate `p`, and `v` replaces `u`'s symbol at `p` by a symbol unused
by `u`. -/
def arr_adjacent_replace {n k : ℕ} (u v : ArrVertex n k) : Prop :=
  ∃ p : Fin k,
    (∀ q : Fin k, q ≠ p → u.val q = v.val q) ∧
    v.val p ∉ Finset.univ.image u.val

/-- The one-coordinate-difference adjacency and the paper's unused-symbol
replacement formulation coincide on injective tuples. -/
theorem arr_adjacent_iff_replace {n k : ℕ} (u v : ArrVertex n k) :
    arr_adjacent u v ↔ arr_adjacent_replace u v := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
    have hp_mem : p ∈ Finset.univ.filter (fun p : Fin k => u.val p ≠ v.val p) := by
      rw [hp]
      simp
    have hp_ne : u.val p ≠ v.val p := (Finset.mem_filter.mp hp_mem).2
    refine ⟨p, ?_, ?_⟩
    · intro q hqp
      by_contra hne
      have hq_mem : q ∈ Finset.univ.filter (fun p : Fin k => u.val p ≠ v.val p) := by
        simp [hne]
      rw [hp] at hq_mem
      exact hqp (Finset.mem_singleton.mp hq_mem)
    · intro hmem
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hmem
      by_cases hqp : q = p
      · subst q
        exact hp_ne hq
      · have hq_eq : u.val q = v.val q := by
          by_contra hne
          have hq_mem : q ∈ Finset.univ.filter (fun p : Fin k => u.val p ≠ v.val p) := by
            simp [hne]
          rw [hp] at hq_mem
          exact hqp (Finset.mem_singleton.mp hq_mem)
        exact hqp (v.property (hq_eq.symm.trans hq))
  · rintro ⟨p, hagree, hunused⟩
    have hp_ne : u.val p ≠ v.val p := by
      intro heq
      apply hunused
      exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, heq⟩
    have hfilter : Finset.univ.filter (fun q : Fin k => u.val q ≠ v.val q) = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hne
        by_contra hqp
        exact hne (hagree q hqp)
      · intro hqp
        subst q
        exact hp_ne
    unfold arr_adjacent
    rw [hfilter]
    simp

/-- Paper-facing adjacency characterization for `A(n,k)`. -/
theorem Ank_adj_iff_replace {n k : ℕ} (u v : ArrVertex n k) :
    (Ank n k).Adj u v ↔ arr_adjacent_replace u v :=
  arr_adjacent_iff_replace u v

-- EXTERNAL NEIGHBORS (computable)

/-- Computable definition of the external boundary.
    Counts vertices outside V' that are adjacent to at least one member of V'. -/
def external_neighbors {n k : ℕ} (V' : Finset (ArrVertex n k)) : ℕ :=
  (Finset.univ.filter (fun v => v ∉ V' ∧ ∃ u ∈ V', arr_adjacent u v)).card
