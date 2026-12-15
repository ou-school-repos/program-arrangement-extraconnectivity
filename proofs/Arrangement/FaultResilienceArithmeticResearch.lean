/-
  FaultResilienceArithmeticResearch.lean
  ======================================
  Finite matching lemmas for the fiber-induction proof of fault resilience.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arrangement.FaultResilienceArithmeticResearch

/-- The sum of squares of nonnegative integers is at most the square of the
sum. -/
theorem sum_sq_le_sq_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hsq : (f a + ∑ x ∈ s, f x) ^ 2 =
          f a ^ 2 + (∑ x ∈ s, f x) ^ 2 + 2 * f a * (∑ x ∈ s, f x) := by ring
      rw [hsq]
      nlinarith [ih, Nat.zero_le (f a), Nat.zero_le (∑ x ∈ s, f x)]

/-- With at least two positive parts, the sum of their squares is maximized
by concentrating all but one unit in a single part. This is the sharp
quadratic concentration estimate used in the fault-resilience induction. -/
theorem sum_sq_le_one_plus_predecessor_sq
    {α : Type*} [DecidableEq α] (I : Finset α) (p : α → ℕ) (r : ℕ)
    (hsum : (∑ i ∈ I, p i) = r)
    (hpos : ∃ i ∈ I, 0 < p i ∧ ∃ j ∈ I, j ≠ i ∧ 0 < p j) :
    (∑ i ∈ I, p i ^ 2) ≤ (r - 1) ^ 2 + 1 := by
  classical
  obtain ⟨i, hiI, hipos, j, hjI, hji, hjpos⟩ := hpos
  let J := I.erase i
  let a := p i
  let b := ∑ x ∈ J, p x
  have hjJ : j ∈ J := by simp [J, hjI, hji]
  have hbpos : 0 < b := by
    have hsingle : p j ≤ b := by
      dsimp [b]
      exact Finset.single_le_sum
        (s := J) (f := p) (fun x hx => Nat.zero_le (p x)) hjJ
    omega
  have hsumSplit : a + b = r := by
    have hsplit := Finset.sum_erase_add I p hiI
    dsimp [J, a, b]
    omega
  have hsquareSplit : (∑ x ∈ I, p x ^ 2) = a ^ 2 + ∑ x ∈ J, p x ^ 2 := by
    have hsplit := Finset.sum_erase_add I (fun x => p x ^ 2) hiI
    dsimp [J, a]
    omega
  have htail := sum_sq_le_sq_sum J p
  have htail' : (∑ x ∈ J, p x ^ 2) ≤ b ^ 2 := by
    simpa [b] using htail
  have hr : r - 1 = a + b - 1 := by omega
  have hmain : a ^ 2 + b ^ 2 ≤ (a + b - 1) ^ 2 + 1 := by
    let x := a - 1
    let y := b - 1
    have ha' : a = x + 1 := by omega
    have hb' : b = y + 1 := by omega
    rw [ha', hb']
    have hsub : x + 1 + (y + 1) - 1 = x + y + 1 := by omega
    rw [hsub]
    nlinarith [Nat.zero_le x, Nat.zero_le y, Nat.zero_le (x * y)]
  rw [hsquareSplit, hr]
  omega

/-- Twice the scalar threshold in the arrangement-graph fault induction.
The integer scaling avoids half-integral expressions. -/
def faultBudget2 (dimension spare count : ℤ) : ℤ :=
  (2 * count * (dimension - 2) + 4 - count ^ 2) * spare

/-- If a total of `r` exceptional vertices is split among at least two
nonempty coordinate fibers, the sum of their lower-bound budgets in dimension
`k-1` exceeds the dimension-`k` budget. -/
theorem child_fault_budgets_dominate
    {α : Type*} [DecidableEq α] (I : Finset α) (p : α → ℕ)
    (k m r : ℕ) (hm : 0 < m)
    (hsum : (∑ i ∈ I, p i) = r)
    (hpos : ∃ i ∈ I, 0 < p i ∧ ∃ j ∈ I, j ≠ i ∧ 0 < p j) :
    (∑ i ∈ I, faultBudget2 ((k : ℤ) - 1) m (p i)) ≥
      faultBudget2 k m r + (2 : ℤ) * m := by
  classical
  have hsq := sum_sq_le_one_plus_predecessor_sq I p r hsum hpos
  have hsumZ : (∑ i ∈ I, (p i : ℤ)) = r := by exact_mod_cast hsum
  obtain ⟨i, hiI, hipos, j, hjI, hji, hjpos⟩ := hpos
  have hsumErase := Finset.sum_erase_add I p hiI
  have hjErase : j ∈ I.erase i := Finset.mem_erase.mpr ⟨hji, hjI⟩
  have hjBound : p j ≤ ∑ x ∈ I.erase i, p x :=
    Finset.single_le_sum (s := I.erase i) (f := p)
      (fun x hx => Nat.zero_le (p x)) hjErase
  have hrTwo : 2 ≤ r := by
    rw [← hsum]
    omega
  have hsqNatZ :
      (∑ i ∈ I, p i ^ 2 : ℕ) ≤ (r - 1) ^ 2 + 1 := hsq
  have hsqZ0 : (∑ i ∈ I, (p i : ℤ) ^ 2) ≤ ((r - 1) ^ 2 + 1 : ℕ) := by
    exact_mod_cast hsqNatZ
  have hcastSq : (((r - 1) ^ 2 + 1 : ℕ) : ℤ) =
      (r : ℤ) ^ 2 - 2 * r + 2 := by
    have hcastSub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
      norm_num [Nat.cast_sub (by omega : 1 ≤ r)]
    change ((r - 1 : ℕ) : ℤ) ^ 2 + 1 = _
    rw [hcastSub]
    ring
  have hsqZ : (∑ i ∈ I, (p i : ℤ) ^ 2) ≤ (r : ℤ) ^ 2 - 2 * r + 2 := by
    rw [← hcastSq]
    exact hsqZ0
  have hcard : 2 ≤ I.card := by
    exact Finset.one_lt_card.mpr ⟨i, hiI, j, hjI, hji.symm⟩
  have hcardZ : (2 : ℤ) ≤ (I.card : ℤ) := by exact_mod_cast hcard
  have hcoeff :
      (∑ i ∈ I, (2 * (p i : ℤ) * ((k : ℤ) - 3) + 4 - (p i : ℤ) ^ 2)) =
      2 * (r : ℤ) * ((k : ℤ) - 3) + 4 * (I.card : ℤ) -
        (∑ i ∈ I, (p i : ℤ) ^ 2) := by
    have hintegrand (i : α) :
        2 * (p i : ℤ) * ((k : ℤ) - 3) + 4 - (p i : ℤ) ^ 2 =
          2 * (p i : ℤ) * ((k : ℤ) - 3) + 4 + -((p i : ℤ) ^ 2) := by ring
    simp_rw [hintegrand]
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hlinear :
        (∑ i ∈ I, 2 * (p i : ℤ) * ((k : ℤ) - 3)) =
          2 * ((k : ℤ) - 3) * (r : ℤ) := by
      calc
        _ = ∑ i ∈ I, (2 * ((k : ℤ) - 3)) * (p i : ℤ) := by
          congr 1
          ext i
          ring
        _ = (2 * ((k : ℤ) - 3)) * (∑ i ∈ I, (p i : ℤ)) := by
          rw [Finset.mul_sum]
        _ = _ := by rw [hsumZ]
    have hconst : (∑ _i ∈ I, (4 : ℤ)) = 4 * (I.card : ℤ) := by
      simp
      ring
    rw [hlinear, hconst]
    ring
  have hsumExpand :
      (∑ i ∈ I,
        (2 * (p i : ℤ) * ((k : ℤ) - 3) + 4 - (p i : ℤ) ^ 2) * (m : ℤ)) =
      (2 * (r : ℤ) * ((k : ℤ) - 3) + 4 * (I.card : ℤ) -
        ∑ i ∈ I, (p i : ℤ) ^ 2) * (m : ℤ) := by
    calc
      _ = (∑ i ∈ I,
        (2 * (p i : ℤ) * ((k : ℤ) - 3) + 4 - (p i : ℤ) ^ 2)) * (m : ℤ) := by
          rw [Finset.sum_mul]
      _ = _ := congrArg (fun z : ℤ => z * (m : ℤ)) hcoeff
  have hchild :
      (∑ i ∈ I, faultBudget2 ((k : ℤ) - 1) (m : ℤ) (p i)) =
      (∑ i ∈ I,
        (2 * (p i : ℤ) * ((k : ℤ) - 3) + 4 - (p i : ℤ) ^ 2) * (m : ℤ)) := by
    congr 1
    ext i
    unfold faultBudget2
    ring
  rw [hchild, hsumExpand]
  have hmZ : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hsqSlack :
      0 ≤ (r : ℤ) ^ 2 - 2 * r + 2 - ∑ i ∈ I, (p i : ℤ) ^ 2 := by linarith
  have hprod := mul_nonneg hsqSlack (le_of_lt hmZ)
  unfold faultBudget2
  nlinarith [hprod, hcardZ]

/-- If a family of pairwise vertex-disjoint two-point sets is hit by a finite
set `F`, then `F` has at least as many elements as the family. The two maps
`left` and `right` encode the endpoints; the hypotheses state that all
endpoints are distinct across the entire family. -/
theorem card_le_of_every_pair_hit
    {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (I : Finset ι) (F : Finset α) (left right : ι → α)
    (hleft : ∀ i ∈ I, ∀ j ∈ I, left i = left j → i = j)
    (hright : ∀ i ∈ I, ∀ j ∈ I, right i = right j → i = j)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, left i ≠ right j)
    (hhit : ∀ i ∈ I, left i ∈ F ∨ right i ∈ F) :
    I.card ≤ F.card := by
  classical
  let pickVal : {i // i ∈ I} → α := fun i =>
    if h : left i.1 ∈ F then left i.1 else right i.1
  have hmem : ∀ i : {i // i ∈ I}, pickVal i ∈ F := by
    intro i
    dsimp [pickVal]
    split
    · assumption
    · rename_i hleftNot
      rcases hhit i.1 i.2 with h | h
      · exact False.elim (hleftNot h)
      · exact h
  let pick : {i // i ∈ I} → {x // x ∈ F} := fun i => ⟨pickVal i, hmem i⟩
  have hinj : Function.Injective pick := by
    intro i j hij
    have hval : pickVal i = pickVal j := congrArg Subtype.val hij
    by_cases hi : left i.1 ∈ F
    · by_cases hj : left j.1 ∈ F
      · have heq : left i.1 = left j.1 := by
          simpa [pickVal, hi, hj] using hval
        exact Subtype.ext (hleft i.1 i.2 j.1 j.2 heq)
      · have heq : left i.1 = right j.1 := by
          simpa [pickVal, hi, hj] using hval
        exact False.elim (hcross i.1 i.2 j.1 j.2 heq)
    · by_cases hj : left j.1 ∈ F
      · have heq : right i.1 = left j.1 := by
          simpa [pickVal, hi, hj] using hval
        exact False.elim (hcross j.1 j.2 i.1 i.2 heq.symm)
      · have heq : right i.1 = right j.1 := by
          simpa [pickVal, hi, hj] using hval
        exact Subtype.ext (hright i.1 i.2 j.1 j.2 heq)
  have hcard := Fintype.card_le_of_injective pick hinj
  simpa using hcard

end Arrangement.FaultResilienceArithmeticResearch
