import Arrangement.ArrDefs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Binary-box coordinate uniqueness

If a 16-set in `A(n,4)` uses at most two symbols in every coordinate, then each
coordinate uses exactly two symbols, the symbol pairs are pairwise disjoint,
and the set is exactly the full injective product box. This is the
coordinate-symbol portion of the low-state uniqueness argument for
`A(9,4), R=16`.
-/

namespace Arrangement
open Finset

noncomputable section
open Classical

variable {n : ℕ}

/-- Symbols appearing in coordinate `p` of a set of vertices. -/
def coordSymbols (Q : Finset (ArrVertex n 4)) (p : Fin 4) : Finset (Fin n) :=
  Q.image (fun v => v.1 p)

/-- The set of arrangement vertices whose coordinate `p` lies in `S p`. -/
def symbolBox (S : Fin 4 → Finset (Fin n)) : Finset (ArrVertex n 4) :=
  Finset.univ.filter (fun v => ∀ p, v.1 p ∈ S p)

lemma card_symbolBox_le (S : Fin 4 → Finset (Fin n)) :
    (symbolBox S).card ≤ ∏ p : Fin 4, (S p).card := by
  have hle : (symbolBox S).card ≤ (Fintype.piFinset S).card := by
    apply Finset.card_le_card_of_injOn (fun v : ArrVertex n 4 => v.1)
    · intro v hv
      simpa [symbolBox, Fintype.mem_piFinset] using hv
    · intro u hu v hv heq
      exact Subtype.ext heq
  calc
    (symbolBox S).card ≤ (Fintype.piFinset S).card := hle
    _ = ∏ p : Fin 4, (S p).card := Fintype.card_piFinset S

lemma prod_four_eq_two_of_le_two (f : Fin 4 → ℕ)
    (hle : ∀ p, f p ≤ 2) (hprod : ∏ p, f p = 16) :
    ∀ p, f p = 2 := by
  have h0 : f 0 ≤ 2 := hle 0
  have h1 : f 1 ≤ 2 := hle 1
  have h2 : f 2 ≤ 2 := hle 2
  have h3 : f 3 ≤ 2 := hle 3
  have hp : f 0 * f 1 * f 2 * f 3 = 16 := by
    simpa [Fin.prod_univ_four] using hprod
  have hvals : f 0 = 2 ∧ f 1 = 2 ∧ f 2 = 2 ∧ f 3 = 2 := by
    interval_cases f 0 <;> interval_cases f 1 <;>
      interval_cases f 2 <;> interval_cases f 3 <;> omega
  intro p
  fin_cases p
  · exact hvals.1
  · exact hvals.2.1
  · exact hvals.2.2.1
  · exact hvals.2.2.2

lemma symbolBox_pairs_disjoint (S : Fin 4 → Finset (Fin n))
    (hcard : (symbolBox S).card = 16) (hsym : ∀ p, (S p).card = 2) :
    ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q) := by
  have hpiCard : (Fintype.piFinset S).card = 16 := by
    rw [Fintype.card_piFinset]
    simp only [hsym]
    norm_num
  let im := (symbolBox S).image (fun v : ArrVertex n 4 => v.1)
  have himCard : im.card = 16 := by
    dsimp only [im]
    rw [Finset.card_image_of_injective]
    · exact hcard
    · intro u v heq
      exact Subtype.ext heq
  have himSub : im ⊆ Fintype.piFinset S := by
    intro x hx
    dsimp only [im] at hx
    rw [Finset.mem_image] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    simpa [symbolBox, Fintype.mem_piFinset] using hv
  have hpiSubIm : Fintype.piFinset S ⊆ im := by
    have hEq : im = Fintype.piFinset S :=
      Finset.eq_of_subset_of_card_le himSub (by rw [hpiCard, himCard])
    rw [← hEq]
  intro p q hpq
  refine Finset.disjoint_left.mpr ?_
  intro a hp hq
  have hnonempty : ∀ r, (S r).Nonempty := by
    intro r
    rw [← Finset.card_pos, hsym r]
    norm_num
  let choice : Fin 4 → Fin n := fun r => Classical.choose (hnonempty r)
  have hchoice : ∀ r, choice r ∈ S r := fun r => Classical.choose_spec (hnonempty r)
  let x : Fin 4 → Fin n := fun r =>
    if r = p then a else if r = q then a else choice r
  have hxpi : x ∈ Fintype.piFinset S := by
    rw [Fintype.mem_piFinset]
    intro r
    simp only [x]
    by_cases hrp : r = p
    · simp [hrp, hp]
    · by_cases hrq : r = q
      · simp [hrq, hq]
      · simp [hrp, hrq, hchoice r]
  have hxim : x ∈ im := hpiSubIm hxpi
  rw [Finset.mem_image] at hxim
  obtain ⟨v, hv, hvx⟩ := hxim
  have hvp : v.1 p = a := by
    have := congrArg (fun f : Fin 4 → Fin n => f p) hvx
    simpa [x, hp] using this
  have hvq : v.1 q = a := by
    have := congrArg (fun f : Fin 4 → Fin n => f q) hvx
    have hqp : q ≠ p := hpq.symm
    simpa [x, hqp] using this
  exact hpq (v.2 (hvp.trans hvq.symm))

/-- A 16-set in `A(n,4)` using at most two symbols per coordinate is a full
two-symbol product box with pairwise disjoint symbol pairs. -/
theorem eq_symbolBox_of_coordSymbols_card_le_two
    (Q : Finset (ArrVertex n 4)) (hcard : Q.card = 16)
    (hcoord : ∀ p : Fin 4, (coordSymbols Q p).card ≤ 2) :
    let S : Fin 4 → Finset (Fin n) := fun p => coordSymbols Q p
    (∀ p, (S p).card = 2) ∧
      (∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q)) ∧
      (∀ v : ArrVertex n 4, v ∈ Q ↔ ∀ p, v.1 p ∈ S p) := by
  let S : Fin 4 → Finset (Fin n) := fun p => coordSymbols Q p
  have hsubset : Q ⊆ symbolBox S := by
    intro v hv
    simp only [symbolBox, Finset.mem_filter, Finset.mem_univ, true_and]
    intro p
    simp only [S, coordSymbols, Finset.mem_image]
    exact ⟨v, hv, rfl⟩
  have hboxle := card_symbolBox_le S
  have hprodle : ∏ p : Fin 4, (S p).card ≤ 16 := by
    have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin 4)))
      (f := fun p => (S p).card) (g := fun _ => 2)
      (fun p _ => hcoord p)
    simpa using h
  have hQle : 16 ≤ (symbolBox S).card := by
    rw [← hcard]
    exact Finset.card_le_card hsubset
  have hboxeq : (symbolBox S).card = 16 := by omega
  have hprodeq : ∏ p : Fin 4, (S p).card = 16 := by omega
  have hsym : ∀ p, (S p).card = 2 :=
    prod_four_eq_two_of_le_two (fun p => (S p).card) hcoord hprodeq
  refine ⟨hsym, symbolBox_pairs_disjoint S hboxeq hsym, ?_⟩
  intro v
  have hQbox : Q = symbolBox S := by
    apply Finset.eq_of_subset_of_card_le hsubset
    rw [hcard, hboxeq]
  constructor
  · intro hv p
    have hvbox : v ∈ symbolBox S := hsubset hv
    have hforall : ∀ q, v.1 q ∈ S q := by simpa [symbolBox] using hvbox
    simpa [S] using hforall p
  · intro hv
    rw [hQbox]
    simpa [symbolBox] using hv

end

end Arrangement
