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



def extSet72 (Q : Finset V72) : Finset V72 :=
  Finset.univ.filter (fun w => w ∉ Q ∧ ∃ v ∈ Q, arr_adjacent v w)

lemma external_neighbors_eq_extSet72 (Q : Finset V72) :
    external_neighbors Q = (extSet72 Q).card := rfl

lemma arr_adjacent_of_i0_eq {u v : V72}
    (h0 : u.val i0 = v.val i0) (h1 : u.val i1 ≠ v.val i1) :
    arr_adjacent u v := by
  unfold arr_adjacent
  have hfilter : Finset.univ.filter (fun p : Fin 2 => u.val p ≠ v.val p) = {i1} := by
    ext p
    fin_cases p
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hne
        exact False.elim (hne (by simpa [i0] using h0))
      · intro hp
        exact False.elim ((by decide : i0 ≠ i1) hp)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        rfl
      · intro _
        simpa [i1] using h1
  rw [hfilter]
  simp

lemma arr_adjacent_of_i1_eq {u v : V72}
    (h0 : u.val i0 ≠ v.val i0) (h1 : u.val i1 = v.val i1) :
    arr_adjacent u v := by
  unfold arr_adjacent
  have hfilter : Finset.univ.filter (fun p : Fin 2 => u.val p ≠ v.val p) = {i0} := by
    ext p
    fin_cases p
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        rfl
      · intro _
        simpa [i0] using h0
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hne
        exact False.elim (hne (by simpa [i1] using h1))
      · intro hp
        exact False.elim ((by decide : i1 ≠ i0) hp)
  rw [hfilter]
  simp

lemma changeSecondNbrs_subset_extSet72 (Q : Finset V72) :
    changeSecondNbrs Q ⊆ extSet72 Q := by
  intro w hw
  unfold changeSecondNbrs at hw
  rw [Finset.mem_biUnion] at hw
  obtain ⟨a, ha, hwa⟩ := hw
  rw [Finset.mem_sdiff] at hwa
  have hline : w.val i0 = a := (Finset.mem_filter.mp hwa.1).2
  rw [firstVals, Finset.mem_filter] at ha
  obtain ⟨v, hvQ, hv0⟩ := ha.2
  rw [extSet72, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, hwa.2, v, hvQ, ?_⟩
  apply arr_adjacent_of_i0_eq
  · rw [hline, hv0]
  · intro h1
    apply hwa.2
    have hvw : v = w := by
      apply Subtype.ext
      funext ii
      fin_cases ii
      · simpa [i0] using hv0.trans hline.symm
      · simpa [i1] using h1
    rw [← hvw]
    exact hvQ

lemma changeFirstNbrs_subset_extSet72 (Q : Finset V72) :
    changeFirstNbrs Q ⊆ extSet72 Q := by
  intro w hw
  unfold changeFirstNbrs at hw
  rw [Finset.mem_biUnion] at hw
  obtain ⟨a, ha, hwa⟩ := hw
  rw [Finset.mem_sdiff] at hwa
  have hline : w.val i1 = a := (Finset.mem_filter.mp hwa.1).2
  rw [secondVals, Finset.mem_filter] at ha
  obtain ⟨v, hvQ, hv1⟩ := ha.2
  rw [extSet72, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, hwa.2, v, hvQ, ?_⟩
  apply arr_adjacent_of_i1_eq
  · intro h0
    apply hwa.2
    have hvw : v = w := by
      apply Subtype.ext
      funext ii
      fin_cases ii
      · simpa [i0] using h0
      · simpa [i1] using hv1.trans hline.symm
    rw [← hvw]
    exact hvQ
  · rw [hline, hv1]

lemma inter_card_le_grid (Q : Finset V72) :
    ((changeSecondNbrs Q) ∩ (changeFirstNbrs Q)).card + Q.card ≤
      (firstVals Q).card * (secondVals Q).card := by
  let A := ((changeSecondNbrs Q) ∩ (changeFirstNbrs Q)) ∪ Q
  have hdisj : Disjoint ((changeSecondNbrs Q) ∩ (changeFirstNbrs Q)) Q := by
    rw [Finset.disjoint_left]
    intro x hx hxQ
    have hx1 : x ∈ changeSecondNbrs Q := (Finset.mem_inter.mp hx).1
    unfold changeSecondNbrs at hx1
    rw [Finset.mem_biUnion] at hx1
    obtain ⟨a, _, hxa⟩ := hx1
    exact (Finset.mem_sdiff.mp hxa).2 hxQ
  have hAcard : A.card =
      ((changeSecondNbrs Q) ∩ (changeFirstNbrs Q)).card + Q.card := by
    dsimp only [A]
    rw [Finset.card_union_of_disjoint hdisj]
  rw [← hAcard]
  have hsub : A ⊆ Finset.univ.filter (fun v : V72 =>
      v.val i0 ∈ firstVals Q ∧ v.val i1 ∈ secondVals Q) := by
    intro v hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hvQ : v ∈ Q
    · constructor
      · rw [firstVals, Finset.mem_filter]; exact ⟨Finset.mem_univ _, v, hvQ, rfl⟩
      · rw [secondVals, Finset.mem_filter]; exact ⟨Finset.mem_univ _, v, hvQ, rfl⟩
    · have hvInter : v ∈ (changeSecondNbrs Q) ∩ (changeFirstNbrs Q) := by
        rw [Finset.mem_union] at hv
        rcases hv with h | h
        · exact h
        · exact False.elim (hvQ h)
      have hv1 : v ∈ changeSecondNbrs Q := (Finset.mem_inter.mp hvInter).1
      have hv2 : v ∈ changeFirstNbrs Q := (Finset.mem_inter.mp hvInter).2
      constructor
      · unfold changeSecondNbrs at hv1
        rw [Finset.mem_biUnion] at hv1
        obtain ⟨a, ha, hva⟩ := hv1
        rw [Finset.mem_sdiff] at hva
        have hline := (Finset.mem_filter.mp hva.1).2
        rw [hline]; exact ha
      · unfold changeFirstNbrs at hv2
        rw [Finset.mem_biUnion] at hv2
        obtain ⟨a, ha, hva⟩ := hv2
        rw [Finset.mem_sdiff] at hva
        have hline := (Finset.mem_filter.mp hva.1).2
        rw [hline]; exact ha
  have hcard_le : (Finset.univ.filter (fun v : V72 =>
      v.val i0 ∈ firstVals Q ∧ v.val i1 ∈ secondVals Q)).card ≤
      (firstVals Q).card * (secondVals Q).card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun v : V72 => (v.val i0, v.val i1))
    · intro v hv
      change v ∈ Finset.univ.filter (fun v : V72 =>
        v.val i0 ∈ firstVals Q ∧ v.val i1 ∈ secondVals Q) at hv
      rw [Finset.mem_filter] at hv
      change (v.val i0, v.val i1) ∈ (firstVals Q).product (secondVals Q)
      exact Finset.mem_product.mpr hv.2
    · intro u hu v hv heq
      apply Subtype.ext; funext i; fin_cases i
      · simpa [i0] using congrArg Prod.fst heq
      · simpa [i1] using congrArg Prod.snd heq
  exact (Finset.card_le_card hsub).trans hcard_le

lemma external_neighbors_ge_of_vals (Q : Finset V72) :
    6 * (firstVals Q).card + 6 * (secondVals Q).card -
      (firstVals Q).card * (secondVals Q).card - Q.card ≤
      external_neighbors Q := by
  rw [external_neighbors_eq_extSet72]
  have hsub : changeSecondNbrs Q ∪ changeFirstNbrs Q ⊆ extSet72 Q :=
    Finset.union_subset (changeSecondNbrs_subset_extSet72 Q)
      (changeFirstNbrs_subset_extSet72 Q)
  have hcard : (changeSecondNbrs Q ∪ changeFirstNbrs Q).card ≤
      (extSet72 Q).card := Finset.card_le_card hsub
  have h1 := card_changeSecondNbrs_ge Q
  have h2 := card_changeFirstNbrs_ge Q
  have h3 := inter_card_le_grid Q
  have hunion := Finset.card_union_add_card_inter
    (changeSecondNbrs Q) (changeFirstNbrs Q)
  omega



lemma arr_adjacent_iff_coord {u v : V72} :
    arr_adjacent u v ↔
      (u.val i0 = v.val i0 ∧ u.val i1 ≠ v.val i1) ∨
      (u.val i0 ≠ v.val i0 ∧ u.val i1 = v.val i1) := by
  constructor
  · intro hadj
    by_cases h0 : u.val i0 = v.val i0
    · by_cases h1 : u.val i1 = v.val i1
      · exfalso
        have hval0 : u.val (0 : Fin 2) = v.val 0 := by simpa [i0] using h0
        have hval1 : u.val (1 : Fin 2) = v.val 1 := by simpa [i1] using h1
        have hf : Finset.univ.filter (fun p : Fin 2 => u.val p ≠ v.val p) = ∅ := by
          ext p; fin_cases p <;> simp [hval0, hval1]
        have hadjcard : (Finset.univ.filter
            (fun p : Fin 2 => u.val p ≠ v.val p)).card = 1 := hadj
        rw [hf] at hadjcard
        simp at hadjcard
      · left; exact ⟨h0, h1⟩
    · by_cases h1 : u.val i1 = v.val i1
      · right; exact ⟨h0, h1⟩
      · exfalso
        have hval0 : u.val (0 : Fin 2) ≠ v.val 0 := by simpa [i0] using h0
        have hval1 : u.val (1 : Fin 2) ≠ v.val 1 := by simpa [i1] using h1
        have hf : Finset.univ.filter (fun p : Fin 2 => u.val p ≠ v.val p) = Finset.univ := by
          ext p; fin_cases p <;> simp [hval0, hval1]
        have hadjcard : (Finset.univ.filter
            (fun p : Fin 2 => u.val p ≠ v.val p)).card = 1 := hadj
        rw [hf] at hadjcard
        simp at hadjcard
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact arr_adjacent_of_i0_eq h0 h1
    · exact arr_adjacent_of_i1_eq h0 h1

lemma card_firstVals_le (Q : Finset V72) : (firstVals Q).card ≤ Q.card := by
  have h : firstVals Q = Q.image (fun v => v.val i0) := by
    ext a
    constructor
    · intro ha
      rw [firstVals, Finset.mem_filter] at ha
      obtain ⟨v, hv, rfl⟩ := ha.2
      rw [Finset.mem_image]
      exact ⟨v, hv, rfl⟩
    · intro ha
      rw [Finset.mem_image] at ha
      obtain ⟨v, hv, rfl⟩ := ha
      rw [firstVals, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, v, hv, rfl⟩
  rw [h]
  exact Finset.card_image_le

lemma card_secondVals_le (Q : Finset V72) : (secondVals Q).card ≤ Q.card := by
  have h : secondVals Q = Q.image (fun v => v.val i1) := by
    ext a
    constructor
    · intro ha
      rw [secondVals, Finset.mem_filter] at ha
      obtain ⟨v, hv, rfl⟩ := ha.2
      rw [Finset.mem_image]
      exact ⟨v, hv, rfl⟩
    · intro ha
      rw [Finset.mem_image] at ha
      obtain ⟨v, hv, rfl⟩ := ha
      rw [secondVals, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, v, hv, rfl⟩
  rw [h]
  exact Finset.card_image_le

lemma card_lineSecond_le_firstVals (Q : Finset V72) (b : Fin 7) :
    (lineSecond b ∩ Q).card ≤ (firstVals Q).card := by
  apply Finset.card_le_card_of_injOn (fun w : V72 => w.val i0)
  · intro w hw
    have hwQ : w ∈ Q := (Finset.mem_inter.mp hw).2
    change w.val i0 ∈ firstVals Q
    rw [firstVals, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, w, hwQ, rfl⟩
  · intro u hu v hv heq
    have huLine : u ∈ lineSecond b := (Finset.mem_inter.mp hu).1
    have hvLine : v ∈ lineSecond b := (Finset.mem_inter.mp hv).1
    have hu1 : u.val i1 = b := (Finset.mem_filter.mp huLine).2
    have hv1 : v.val i1 = b := (Finset.mem_filter.mp hvLine).2
    apply Subtype.ext
    funext ii
    fin_cases ii
    · exact heq
    · simpa [i1] using hu1.trans hv1.symm

lemma card_lineFirst_le_secondVals (Q : Finset V72) (a : Fin 7) :
    (lineFirst a ∩ Q).card ≤ (secondVals Q).card := by
  apply Finset.card_le_card_of_injOn (fun w : V72 => w.val i1)
  · intro w hw
    have hwQ : w ∈ Q := (Finset.mem_inter.mp hw).2
    change w.val i1 ∈ secondVals Q
    rw [secondVals, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, w, hwQ, rfl⟩
  · intro u hu v hv heq
    have huLine : u ∈ lineFirst a := (Finset.mem_inter.mp hu).1
    have hvLine : v ∈ lineFirst a := (Finset.mem_inter.mp hv).1
    have hu0 : u.val i0 = a := (Finset.mem_filter.mp huLine).2
    have hv0 : v.val i0 = a := (Finset.mem_filter.mp hvLine).2
    apply Subtype.ext
    funext ii
    fin_cases ii
    · simpa [i0] using hu0.trans hv0.symm
    · exact heq

lemma arr_adjacent_self_false (v : V72) : ¬ arr_adjacent v v := by
  unfold arr_adjacent
  simp

lemma filter_adj_eq_erase_union (Q : Finset V72) (v : V72) :
    Q.filter (fun w => arr_adjacent v w) =
      ((lineFirst (v.val i0) ∩ Q).erase v) ∪
        ((lineSecond (v.val i1) ∩ Q).erase v) := by
  ext w
  constructor
  · intro hw
    rw [Finset.mem_filter] at hw
    obtain ⟨hwQ, hadj⟩ := hw
    have hwne : w ≠ v := by
      intro hwv
      rw [hwv] at hadj
      exact arr_adjacent_self_false v hadj
    rw [arr_adjacent_iff_coord] at hadj
    rcases hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · apply Finset.mem_union_left
      rw [Finset.mem_erase]
      refine ⟨hwne, ?_⟩
      rw [Finset.mem_inter, lineFirst, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, h0.symm⟩, hwQ⟩
    · apply Finset.mem_union_right
      rw [Finset.mem_erase]
      refine ⟨hwne, ?_⟩
      rw [Finset.mem_inter, lineSecond, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, h1.symm⟩, hwQ⟩
  · intro hw
    rw [Finset.mem_union] at hw
    rcases hw with hw | hw
    · rw [Finset.mem_erase] at hw
      obtain ⟨hwne, hwmem⟩ := hw
      rw [Finset.mem_inter] at hwmem
      have hline : w.val i0 = v.val i0 := (Finset.mem_filter.mp hwmem.1).2
      rw [Finset.mem_filter]
      refine ⟨hwmem.2, ?_⟩
      apply arr_adjacent_of_i0_eq
      · exact hline.symm
      · intro h1
        apply hwne
        apply Subtype.ext
        funext ii
        fin_cases ii
        · simpa [i0] using hline
        · simpa [i1] using h1.symm
    · rw [Finset.mem_erase] at hw
      obtain ⟨hwne, hwmem⟩ := hw
      rw [Finset.mem_inter] at hwmem
      have hline : w.val i1 = v.val i1 := (Finset.mem_filter.mp hwmem.1).2
      rw [Finset.mem_filter]
      refine ⟨hwmem.2, ?_⟩
      apply arr_adjacent_of_i1_eq
      · intro h0
        apply hwne
        apply Subtype.ext
        funext ii
        fin_cases ii
        · simpa [i0] using h0.symm
        · simpa [i1] using hline
      · exact hline.symm

lemma erase_union_card_deg (Q : Finset V72) (v : V72) (hvQ : v ∈ Q) :
    (Q.filter (fun w => arr_adjacent v w)).card =
      (lineFirst (v.val i0) ∩ Q).card + (lineSecond (v.val i1) ∩ Q).card - 2 := by
  rw [filter_adj_eq_erase_union]
  let A := (lineFirst (v.val i0) ∩ Q).erase v
  let B := (lineSecond (v.val i1) ∩ Q).erase v
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    rw [Finset.mem_erase] at hwA hwB
    rw [Finset.mem_inter] at hwA hwB
    have h0 : w.val i0 = v.val i0 := (Finset.mem_filter.mp hwA.2.1).2
    have h1 : w.val i1 = v.val i1 := (Finset.mem_filter.mp hwB.2.1).2
    apply hwA.1
    apply Subtype.ext
    funext ii
    fin_cases ii
    · simpa [i0] using h0
    · simpa [i1] using h1
  rw [Finset.card_union_of_disjoint hdisj]
  have hvFirst : v ∈ lineFirst (v.val i0) ∩ Q := by
    rw [Finset.mem_inter, lineFirst, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, rfl⟩, hvQ⟩
  have hvSecond : v ∈ lineSecond (v.val i1) ∩ Q := by
    rw [Finset.mem_inter, lineSecond, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, rfl⟩, hvQ⟩
  have hcA : A.card = (lineFirst (v.val i0) ∩ Q).card - 1 := by
    dsimp only [A]
    rw [Finset.card_erase_of_mem hvFirst]
  have hcB : B.card = (lineSecond (v.val i1) ∩ Q).card - 1 := by
    dsimp only [B]
    rw [Finset.card_erase_of_mem hvSecond]
  have hL1 : 1 ≤ (lineFirst (v.val i0) ∩ Q).card :=
    Finset.card_pos.mpr ⟨v, hvFirst⟩
  have hL2 : 1 ≤ (lineSecond (v.val i1) ∩ Q).card :=
    Finset.card_pos.mpr ⟨v, hvSecond⟩
  omega

lemma vals_bound_ge_20 (p s : ℕ) (hp1 : 1 ≤ p) (hs1 : 1 ≤ s)
    (hp4 : p ≤ 4) (hs4 : s ≤ 4)
    (hcase : (p = 1 ∧ s = 4) ∨ (p = 4 ∧ s = 1) ∨
      (2 ≤ p ∧ 2 ≤ s ∧ 6 ≤ p * s)) :
    20 ≤ 6 * p + 6 * s - p * s - 4 := by
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hp2, hs2, hprod⟩
  · norm_num
  · norm_num
  · interval_cases p <;> interval_cases s <;> omega

lemma lineFull_vals (Q : Finset V72) (v : V72) (hvQ : v ∈ Q)
    (hQcard : Q.card = 4)
    (hL1 : (lineFirst (v.val i0) ∩ Q).card = 4) :
    (firstVals Q).card = 1 ∧ (secondVals Q).card = 4 := by
  have hsub : lineFirst (v.val i0) ∩ Q ⊆ Q := Finset.inter_subset_right
  have heq : lineFirst (v.val i0) ∩ Q = Q :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hQsub : Q ⊆ lineFirst (v.val i0) := by
    intro w hw
    have : w ∈ lineFirst (v.val i0) ∩ Q := by rw [heq]; exact hw
    exact (Finset.mem_inter.mp this).1
  have hfirst : firstVals Q = {v.val i0} := by
    ext a
    constructor
    · intro ha
      rw [firstVals, Finset.mem_filter] at ha
      obtain ⟨w, hwQ, rfl⟩ := ha.2
      have hwline := Finset.mem_filter.mp (hQsub hwQ)
      rw [Finset.mem_singleton]
      exact hwline.2
    · intro ha
      rw [Finset.mem_singleton] at ha
      subst a
      rw [firstVals, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, v, hvQ, rfl⟩
  have hsecond : (secondVals Q).card = 4 := by
    have himg : secondVals Q = Q.image (fun w => w.val i1) := by
      ext a
      constructor
      · intro ha
        rw [secondVals, Finset.mem_filter] at ha
        obtain ⟨w, hwQ, rfl⟩ := ha.2
        rw [Finset.mem_image]; exact ⟨w, hwQ, rfl⟩
      · intro ha
        rw [Finset.mem_image] at ha
        obtain ⟨w, hwQ, rfl⟩ := ha
        rw [secondVals, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, w, hwQ, rfl⟩
    rw [himg]
    have hinj : Set.InjOn (fun w : V72 => w.val i1) (Q : Set V72) := by
      intro u hu w hw heq
      have huLine := hQsub hu
      have hwLine := hQsub hw
      have hu0 : u.val i0 = v.val i0 := (Finset.mem_filter.mp huLine).2
      have hw0 : w.val i0 = v.val i0 := (Finset.mem_filter.mp hwLine).2
      apply Subtype.ext; funext ii; fin_cases ii
      · simpa [i0] using hu0.trans hw0.symm
      · exact heq
    rw [Finset.card_image_of_injOn hinj, hQcard]
  exact ⟨by rw [hfirst]; simp, hsecond⟩

lemma lineFull_vals_second (Q : Finset V72) (v : V72) (hvQ : v ∈ Q)
    (hQcard : Q.card = 4)
    (hL2 : (lineSecond (v.val i1) ∩ Q).card = 4) :
    (firstVals Q).card = 4 ∧ (secondVals Q).card = 1 := by
  -- symmetric to lineFull_vals
  have hsub : lineSecond (v.val i1) ∩ Q ⊆ Q := Finset.inter_subset_right
  have heq : lineSecond (v.val i1) ∩ Q = Q :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hQsub : Q ⊆ lineSecond (v.val i1) := by
    intro w hw
    have : w ∈ lineSecond (v.val i1) ∩ Q := by rw [heq]; exact hw
    exact (Finset.mem_inter.mp this).1
  have hsecond : secondVals Q = {v.val i1} := by
    ext a
    constructor
    · intro ha
      rw [secondVals, Finset.mem_filter] at ha
      obtain ⟨w, hwQ, rfl⟩ := ha.2
      rw [Finset.mem_singleton]
      exact (Finset.mem_filter.mp (hQsub hwQ)).2
    · intro ha
      rw [Finset.mem_singleton] at ha
      subst a
      rw [secondVals, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, v, hvQ, rfl⟩
  have hfirst : (firstVals Q).card = 4 := by
    have himg : firstVals Q = Q.image (fun w => w.val i0) := by
      ext a
      constructor
      · intro ha
        rw [firstVals, Finset.mem_filter] at ha
        obtain ⟨w, hwQ, rfl⟩ := ha.2
        rw [Finset.mem_image]; exact ⟨w, hwQ, rfl⟩
      · intro ha
        rw [Finset.mem_image] at ha
        obtain ⟨w, hwQ, rfl⟩ := ha
        rw [firstVals, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, w, hwQ, rfl⟩
    rw [himg]
    have hinj : Set.InjOn (fun w : V72 => w.val i0) (Q : Set V72) := by
      intro u hu w hw heq
      have huLine := hQsub hu
      have hwLine := hQsub hw
      have hu1 : u.val i1 = v.val i1 := (Finset.mem_filter.mp huLine).2
      have hw1 : w.val i1 = v.val i1 := (Finset.mem_filter.mp hwLine).2
      apply Subtype.ext; funext ii; fin_cases ii
      · exact heq
      · simpa [i1] using hu1.trans hw1.symm
    rw [Finset.card_image_of_injOn hinj, hQcard]
  exact ⟨hfirst, by rw [hsecond]; simp⟩

theorem A72_four_set_degree_ge3_boundary_ge_20
    (Q : Finset V72) (hQcard : Q.card = 4) (v : V72) (hvQ : v ∈ Q)
    (hdeg : 3 ≤ (Q.filter (fun w => arr_adjacent v w)).card) :
    20 ≤ external_neighbors Q := by
  have hdegEq := erase_union_card_deg Q v hvQ
  -- note erase_union_card_deg needs hvQ? Actually proof used by assumption; pass hvQ explicit
  -- fix later if needed
  let L1 := (lineFirst (v.val i0) ∩ Q).card
  let L2 := (lineSecond (v.val i1) ∩ Q).card
  have hL1le : L1 ≤ 4 := by
    dsimp only [L1]
    exact (Finset.card_le_card Finset.inter_subset_right).trans_eq hQcard
  have hL2le : L2 ≤ 4 := by
    dsimp only [L2]
    exact (Finset.card_le_card Finset.inter_subset_right).trans_eq hQcard
  have hL1pos : 1 ≤ L1 := by
    dsimp only [L1]
    apply Finset.card_pos.mpr
    refine ⟨v, ?_⟩
    rw [Finset.mem_inter, lineFirst, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, rfl⟩, hvQ⟩
  have hL2pos : 1 ≤ L2 := by
    dsimp only [L2]
    apply Finset.card_pos.mpr
    refine ⟨v, ?_⟩
    rw [Finset.mem_inter, lineSecond, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, rfl⟩, hvQ⟩
  have hsum5 : 5 ≤ L1 + L2 := by
    dsimp only [L1, L2] at hdegEq hdeg ⊢
    omega
  have hple : (firstVals Q).card ≤ 4 :=
    (card_firstVals_le Q).trans_eq hQcard
  have hsle : (secondVals Q).card ≤ 4 :=
    (card_secondVals_le Q).trans_eq hQcard
  have hp1 : 1 ≤ (firstVals Q).card := by
    apply Finset.card_pos.mpr
    refine ⟨v.val i0, ?_⟩
    change v.val i0 ∈ firstVals Q
    rw [firstVals, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, v, hvQ, rfl⟩
  have hs1 : 1 ≤ (secondVals Q).card := by
    apply Finset.card_pos.mpr
    refine ⟨v.val i1, ?_⟩
    change v.val i1 ∈ secondVals Q
    rw [secondVals, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, v, hvQ, rfl⟩
  -- need hvQ in erase_union_card_deg; adjust lemma signature? We'll patch by passing hvQ after
  have hcase : ((firstVals Q).card = 1 ∧ (secondVals Q).card = 4) ∨
      ((firstVals Q).card = 4 ∧ (secondVals Q).card = 1) ∨
      (2 ≤ (firstVals Q).card ∧ 2 ≤ (secondVals Q).card ∧
        6 ≤ (firstVals Q).card * (secondVals Q).card) := by
    by_cases hL1full : L1 = 4
    · left
      exact lineFull_vals Q v hvQ hQcard (by simpa [L1] using hL1full)
    · by_cases hL2full : L2 = 4
      · right; left
        exact lineFull_vals_second Q v hvQ hQcard (by simpa [L2] using hL2full)
      · right; right
        have hL1le3 : L1 ≤ 3 := by omega
        have hL2le3 : L2 ≤ 3 := by omega
        have hpge : L2 ≤ (firstVals Q).card := card_lineSecond_le_firstVals Q (v.val i1)
        have hsge : L1 ≤ (secondVals Q).card := card_lineFirst_le_secondVals Q (v.val i0)
        have hp2 : 2 ≤ (firstVals Q).card := by omega
        have hs2 : 2 ≤ (secondVals Q).card := by omega
        have hp3or : 3 ≤ (firstVals Q).card ∨ 3 ≤ (secondVals Q).card := by omega
        refine ⟨hp2, hs2, ?_⟩
        rcases hp3or with hp3 | hs3
        · have hprod : 3 * 2 ≤ (firstVals Q).card * (secondVals Q).card :=
            Nat.mul_le_mul hp3 hs2
          simpa [mul_comm] using hprod
        · have hprod : 2 * 3 ≤ (firstVals Q).card * (secondVals Q).card :=
            Nat.mul_le_mul hp2 hs3
          simpa [mul_comm] using hprod
  have hext := external_neighbors_ge_of_vals Q
  rw [hQcard] at hext
  exact (vals_bound_ge_20 (firstVals Q).card (secondVals Q).card hp1 hs1 hple hsle hcase).trans hext


/-- A fixed vertex of `A(7,2)`, used as a harmless default when removing an
avoided symbol. -/
def dummy72 : V72 :=
  ⟨fun i => if i = i0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp [i0, i1] at hpq ⊢⟩

end
end Arrangement
