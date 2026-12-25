import Arrangement.RootedLayerShadow3
import Mathlib.Tactic

/-!
# O₃ incidence reduction

This leaf records the general finite-incidence inequality needed by the rooted
O₃ argument. The graph-specific degree and codegree estimates can be supplied
later; this theorem converts them directly into a lower bound for the external
neighbourhood inside a chosen layer.
-/

namespace Arrangement

/-- Bonferroni with codegree at most `c`: the union of `A i` covers at least
the sum of the individual lower bounds, less the pairwise-overlap allowance. -/
theorem bonferroni_codegree {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (D : Finset ι) (A : ι → Finset α) (a c : ℕ)
    (hA : ∀ i ∈ D, a ≤ (A i).card)
    (hI : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → (A i ∩ A j).card ≤ c) :
    D.card * a ≤ (D.biUnion A).card + c * D.card.choose 2 := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
      have ih' := ih
        (fun i hi => hA i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij =>
          hI i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      have hcu := Finset.card_union_add_card_inter (A x) (D.biUnion A)
      have hint : (A x ∩ D.biUnion A).card ≤ D.card * c := by
        rw [Finset.inter_biUnion]
        calc
          (D.biUnion fun y => A x ∩ A y).card ≤
              ∑ y ∈ D, (A x ∩ A y).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _y ∈ D, c := Finset.sum_le_sum fun y hy =>
            hI x (Finset.mem_insert_self _ _) y
              (Finset.mem_insert_of_mem hy) (fun h => hx (h ▸ hy))
          _ = D.card * c := by simp [mul_comm]
      have hxA := hA x (Finset.mem_insert_self _ _)
      rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hx]
      have hchoose : (D.card + 1).choose 2 = D.card.choose 2 + D.card := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [hchoose]
      nlinarith [ih', hcu, hint, hxA]

/-- Layer-boundary form of `bonferroni_codegree`. If each source vertex has at
least `a` neighbours in `V`, and distinct sources share at most `c` such
neighbours, then at least the Bonferroni remainder lies outside the source set. -/
theorem layer_external_incidence_bound {α : Type*} [DecidableEq α]
    (D : Finset α) (A : α → Finset α) (a c : ℕ)
    (hA : ∀ i ∈ D, a ≤ (A i).card)
    (hI : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → (A i ∩ A j).card ≤ c) :
    D.card * a ≤ ((D.biUnion A) \ D).card +
      D.card + c * D.card.choose 2 := by
  have hbon := bonferroni_codegree D A a c
    hA hI
  have hsub : D.biUnion A ⊆ (D.biUnion A \ D) ∪ D := by
    intro x hx
    by_cases hxin : x ∈ D
    · exact Finset.mem_union.mpr (Or.inr hxin)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxin⟩))
  have hcard := Finset.card_le_card hsub
  have hUnion := Finset.card_union_le (D.biUnion A \ D) D
  omega

end Arrangement
