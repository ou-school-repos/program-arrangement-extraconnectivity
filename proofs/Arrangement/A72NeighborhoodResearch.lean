import Arrangement.ArrDefs
import Mathlib.Tactic

namespace Arrangement
open Finset

noncomputable section
open Classical

abbrev V72 := ArrVertex 7 2
def i0 : Fin 2 := ⟨0, by decide⟩
def i1 : Fin 2 := ⟨1, by decide⟩

def lineFirst (a : Fin 7) : Finset V72 := Finset.univ.filter (fun v => v.val i0 = a)
def lineSecond (b : Fin 7) : Finset V72 := Finset.univ.filter (fun v => v.val i1 = b)

lemma lineFirst_card (a : Fin 7) : (lineFirst a).card = 6 := by
  have hbij : (lineFirst a).card = (Finset.univ.erase a).card := by
    refine Finset.card_nbij (fun v : V72 => v.val i1) ?_ ?_ ?_
    · intro v hv
      change v ∈ lineFirst a at hv
      rw [lineFirst, Finset.mem_filter] at hv
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      intro h
      have h01 : v.val i0 = v.val i1 := by rw [hv.2, h]
      exact (by decide : i0 ≠ i1) (v.2 h01)
    · intro v hv w hw heq
      apply Subtype.ext; funext i
      change v ∈ lineFirst a at hv
      change w ∈ lineFirst a at hw
      have hv0 : v.val i0 = a := (Finset.mem_filter.mp hv).2
      have hw0 : w.val i0 = a := (Finset.mem_filter.mp hw).2
      fin_cases i
      · simpa [i0] using hv0.trans hw0.symm
      · simpa [i1] using heq
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hb
      let v : V72 := ⟨fun i => if i = i0 then a else b, by
        intro p q hpq
        fin_cases p <;> fin_cases q <;> simp [i0, i1] at hpq ⊢
        all_goals try rfl
        · exfalso; exact hb hpq.symm
        · exfalso; exact hb hpq⟩
      refine ⟨v, ?_, ?_⟩
      · simp only [Finset.mem_coe, lineFirst, Finset.mem_filter, Finset.mem_univ, true_and]
        simp [v, i0]
      · simp [v, i0, i1]
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ a)]; simp

lemma lineSecond_card (b : Fin 7) : (lineSecond b).card = 6 := by
  have hbij : (lineSecond b).card = (Finset.univ.erase b).card := by
    refine Finset.card_nbij (fun v : V72 => v.val i0) ?_ ?_ ?_
    · intro v hv
      change v ∈ lineSecond b at hv
      rw [lineSecond, Finset.mem_filter] at hv
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      intro h
      have h01 : v.val i0 = v.val i1 := by rw [h, hv.2]
      exact (by decide : i0 ≠ i1) (v.2 h01)
    · intro v hv w hw heq
      apply Subtype.ext; funext i
      change v ∈ lineSecond b at hv
      change w ∈ lineSecond b at hw
      have hv1 : v.val i1 = b := (Finset.mem_filter.mp hv).2
      have hw1 : w.val i1 = b := (Finset.mem_filter.mp hw).2
      fin_cases i
      · simpa [i0] using heq
      · simpa [i1] using hv1.trans hw1.symm
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at ha
      let v : V72 := ⟨fun i => if i = i0 then a else b, by
        intro p q hpq
        fin_cases p <;> fin_cases q <;> simp [i0, i1] at hpq ⊢
        all_goals try rfl
        · exfalso; exact ha hpq
        · exfalso; exact ha hpq.symm⟩
      refine ⟨v, ?_, ?_⟩
      · simp only [Finset.mem_coe, lineSecond, Finset.mem_filter, Finset.mem_univ, true_and]
        simp [v, i0, i1]
      · simp [v, i0, i1]
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ b)]; simp

def firstVals (Q : Finset V72) : Finset (Fin 7) :=
  Finset.univ.filter (fun a => ∃ v ∈ Q, v.val i0 = a)
def secondVals (Q : Finset V72) : Finset (Fin 7) :=
  Finset.univ.filter (fun b => ∃ v ∈ Q, v.val i1 = b)
def changeSecondNbrs (Q : Finset V72) : Finset V72 :=
  (firstVals Q).biUnion (fun a => lineFirst a \ Q)
def changeFirstNbrs (Q : Finset V72) : Finset V72 :=
  (secondVals Q).biUnion (fun b => lineSecond b \ Q)

lemma card_firstLines_inter (Q : Finset V72) :
    (∑ a ∈ firstVals Q, (lineFirst a ∩ Q).card) = Q.card := by
  have hdisj : Set.PairwiseDisjoint (firstVals Q : Set (Fin 7))
      (fun a => lineFirst a ∩ Q) := by
    intro a _ b _ hab
    change Disjoint (lineFirst a ∩ Q) (lineFirst b ∩ Q)
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_inter] at hx hy
    have hxa := (Finset.mem_filter.mp hx.1).2
    have hxb := (Finset.mem_filter.mp hy.1).2
    exact hab (hxa.symm.trans hxb)
  have hunion : (firstVals Q).biUnion (fun a => lineFirst a ∩ Q) = Q := by
    ext v; constructor
    · intro hv
      rw [Finset.mem_biUnion] at hv
      obtain ⟨a, _, hva⟩ := hv
      exact (Finset.mem_inter.mp hva).2
    · intro hv
      rw [Finset.mem_biUnion]
      refine ⟨v.val i0, ?_, ?_⟩
      · rw [firstVals, Finset.mem_filter]; exact ⟨Finset.mem_univ _, v, hv, rfl⟩
      · rw [Finset.mem_inter, lineFirst, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, rfl⟩, hv⟩
  have hcardu := Finset.card_biUnion hdisj
  rw [hunion] at hcardu
  exact hcardu.symm

lemma card_secondLines_inter (Q : Finset V72) :
    (∑ b ∈ secondVals Q, (lineSecond b ∩ Q).card) = Q.card := by
  have hdisj : Set.PairwiseDisjoint (secondVals Q : Set (Fin 7))
      (fun b => lineSecond b ∩ Q) := by
    intro a _ b _ hab
    change Disjoint (lineSecond a ∩ Q) (lineSecond b ∩ Q)
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_inter] at hx hy
    have hxa := (Finset.mem_filter.mp hx.1).2
    have hxb := (Finset.mem_filter.mp hy.1).2
    exact hab (hxa.symm.trans hxb)
  have hunion : (secondVals Q).biUnion (fun b => lineSecond b ∩ Q) = Q := by
    ext v; constructor
    · intro hv
      rw [Finset.mem_biUnion] at hv
      obtain ⟨b, _, hvb⟩ := hv
      exact (Finset.mem_inter.mp hvb).2
    · intro hv
      rw [Finset.mem_biUnion]
      refine ⟨v.val i1, ?_, ?_⟩
      · rw [secondVals, Finset.mem_filter]; exact ⟨Finset.mem_univ _, v, hv, rfl⟩
      · rw [Finset.mem_inter, lineSecond, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, rfl⟩, hv⟩
  have hcardu := Finset.card_biUnion hdisj
  rw [hunion] at hcardu
  exact hcardu.symm

lemma card_changeSecondNbrs_ge (Q : Finset V72) :
    6 * (firstVals Q).card - Q.card ≤ (changeSecondNbrs Q).card := by
  unfold changeSecondNbrs
  rw [Finset.card_biUnion]
  · have hsum : (∑ a ∈ firstVals Q, (lineFirst a \ Q).card) +
        (∑ a ∈ firstVals Q, (lineFirst a ∩ Q).card) =
        6 * (firstVals Q).card := by
      rw [← Finset.sum_add_distrib]
      calc
        (∑ a ∈ firstVals Q,
            ((lineFirst a \ Q).card + (lineFirst a ∩ Q).card)) =
            ∑ _a ∈ firstVals Q, 6 := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.card_sdiff, Finset.inter_comm Q (lineFirst a), lineFirst_card]
          have hle : (lineFirst a ∩ Q).card ≤ 6 := by
            rw [← lineFirst_card a]
            exact Finset.card_le_card Finset.inter_subset_left
          omega
        _ = 6 * (firstVals Q).card := by simp [Finset.sum_const, mul_comm]
    rw [card_firstLines_inter] at hsum
    omega
  · intro a _ b _ hab
    change Disjoint (lineFirst a \ Q) (lineFirst b \ Q)
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_sdiff] at hx hy
    have hxa := (Finset.mem_filter.mp hx.1).2
    have hxb := (Finset.mem_filter.mp hy.1).2
    exact hab (hxa.symm.trans hxb)

lemma card_changeFirstNbrs_ge (Q : Finset V72) :
    6 * (secondVals Q).card - Q.card ≤ (changeFirstNbrs Q).card := by
  unfold changeFirstNbrs
  rw [Finset.card_biUnion]
  · have hsum : (∑ b ∈ secondVals Q, (lineSecond b \ Q).card) +
        (∑ b ∈ secondVals Q, (lineSecond b ∩ Q).card) =
        6 * (secondVals Q).card := by
      rw [← Finset.sum_add_distrib]
      calc
        (∑ b ∈ secondVals Q,
            ((lineSecond b \ Q).card + (lineSecond b ∩ Q).card)) =
            ∑ _b ∈ secondVals Q, 6 := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.card_sdiff, Finset.inter_comm Q (lineSecond b), lineSecond_card]
          have hle : (lineSecond b ∩ Q).card ≤ 6 := by
            rw [← lineSecond_card b]
            exact Finset.card_le_card Finset.inter_subset_left
          omega
        _ = 6 * (secondVals Q).card := by simp [Finset.sum_const, mul_comm]
    rw [card_secondLines_inter] at hsum
    omega
  · intro a _ b _ hab
    change Disjoint (lineSecond a \ Q) (lineSecond b \ Q)
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_sdiff] at hx hy
    have hxa := (Finset.mem_filter.mp hx.1).2
    have hxb := (Finset.mem_filter.mp hy.1).2
    exact hab (hxa.symm.trans hxb)


end
end Arrangement
