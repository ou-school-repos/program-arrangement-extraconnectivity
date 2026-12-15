import Arrangement.BinaryBoxResearch
import Arrangement.CubeEdgeIsoperimetryResearch
import Mathlib.Tactic

/-!
# Outside shadow of an arbitrary pairwise-disjoint binary 4-box

For any pairwise-disjoint two-symbol sets `S p ⊂ Fin 9` and any 10-point
subset of the resulting 16-point product box, the number of external
neighbours outside the box is `4 * (32 - e)`, where `e` is the number of
induced cube edges of the 6-point cube complement.  In particular it is at
least `100` when the cube edge-isoperimetric bound `e ≤ 7` is used.
-/

namespace Arrangement
open Finset

noncomputable section
open Classical

namespace BoxShadow

/-- First chosen symbol of a two-element finset. -/
noncomputable def pair0 (T : Finset (Fin 9)) (hT : T.card = 2) : Fin 9 :=
  Classical.choose (Finset.card_eq_two.mp hT)

/-- Second chosen symbol of a two-element finset. -/
noncomputable def pair1 (T : Finset (Fin 9)) (hT : T.card = 2) : Fin 9 :=
  Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp hT))

lemma pair0_ne_pair1 (T : Finset (Fin 9)) (hT : T.card = 2) :
    pair0 T hT ≠ pair1 T hT :=
  (Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp hT))).1

lemma pair_eq (T : Finset (Fin 9)) (hT : T.card = 2) :
    T = {pair0 T hT, pair1 T hT} :=
  (Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp hT))).2

lemma pair0_mem (T : Finset (Fin 9)) (hT : T.card = 2) : pair0 T hT ∈ T := by
  have hEq := pair_eq T hT
  have hmem : pair0 T hT ∈ ({pair0 T hT, pair1 T hT} : Finset (Fin 9)) := by simp
  rw [← hEq] at hmem
  exact hmem

lemma pair1_mem (T : Finset (Fin 9)) (hT : T.card = 2) : pair1 T hT ∈ T := by
  have hEq := pair_eq T hT
  have hmem : pair1 T hT ∈ ({pair0 T hT, pair1 T hT} : Finset (Fin 9)) := by simp
  rw [← hEq] at hmem
  exact hmem

/-- The symbol selected by bit `b` in coordinate `p`. -/
noncomputable def symAt (S : Fin 4 → Finset (Fin 9)) (hS : ∀ p : Fin 4, (S p).card = 2)
    (p : Fin 4) (b : Bool) : Fin 9 :=
  if b then pair1 (S p) (hS p) else pair0 (S p) (hS p)

lemma symAt_mem (S : Fin 4 → Finset (Fin 9)) (hS : ∀ p : Fin 4, (S p).card = 2)
    (p : Fin 4) (b : Bool) : symAt S hS p b ∈ S p := by
  unfold symAt
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    exact pair0_mem (S p) (hS p)
  · simp only [ite_true]
    exact pair1_mem (S p) (hS p)

lemma symAt_inj (S : Fin 4 → Finset (Fin 9)) (hS : ∀ p : Fin 4, (S p).card = 2)
    (p : Fin 4) {b1 b2 : Bool}
    (h : symAt S hS p b1 = symAt S hS p b2) : b1 = b2 := by
  cases b1 <;> cases b2
  · rfl
  · simp [symAt] at h
    exact False.elim (pair0_ne_pair1 (S p) (hS p) h)
  · simp [symAt] at h
    exact False.elim (pair0_ne_pair1 (S p) (hS p) h.symm)
  · rfl

lemma mem_S_eq_symAt (S : Fin 4 → Finset (Fin 9)) (hS : ∀ p : Fin 4, (S p).card = 2)
    (p : Fin 4) {s : Fin 9} (hs : s ∈ S p) :
    s = symAt S hS p false ∨ s = symAt S hS p true := by
  rw [pair_eq (S p) (hS p)] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with h | h
  · left; simp [symAt, h]
  · right; simp [symAt, h]

/-- Embed `Q_4` into `A(9,4)` using the symbol pairs `S p`. -/
noncomputable def boxWord (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q)) (v : Cube4) : ArrVertex 9 4 :=
  ⟨fun p => symAt S hS p (v p), by
    intro p q hpq
    by_contra hne
    have hp_mem : symAt S hS p (v p) ∈ S p := symAt_mem S hS p (v p)
    have hq_mem : symAt S hS p (v p) ∈ S q := by
      have hq' : symAt S hS q (v q) ∈ S q := symAt_mem S hS q (v q)
      have hpq' : symAt S hS p (v p) = symAt S hS q (v q) := hpq
      rw [hpq']
      exact hq'
    exact (Finset.disjoint_left.mp (hdisj p q hne)) hp_mem hq_mem⟩

lemma boxWord_injective (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q)) :
    Function.Injective (boxWord S hS hdisj) := by
  intro v w h
  funext p
  have hp : symAt S hS p (v p) = symAt S hS p (w p) :=
    congrArg (fun x : ArrVertex 9 4 => x.val p) h
  exact symAt_inj S hS p hp

/-- The 16-point box associated with `S`. -/
noncomputable def boxOf (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q)) :
    Finset (ArrVertex 9 4) :=
  Finset.univ.image (boxWord S hS hdisj)

lemma card_boxOf (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q)) :
    (boxOf S hS hdisj).card = 16 := by
  unfold boxOf
  rw [Finset.card_image_of_injective]
  · simp
  · exact boxWord_injective S hS hdisj

lemma boxWord_mem_boxOf (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q))
    (v : Cube4) : boxWord S hS hdisj v ∈ boxOf S hS hdisj := by
  unfold boxOf
  exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩

lemma boxOf_subset_symbolBox (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q)) :
    boxOf S hS hdisj ⊆ symbolBox S := by
  intro x hx
  unfold boxOf at hx
  rw [Finset.mem_image] at hx
  obtain ⟨v, _, rfl⟩ := hx
  simp only [symbolBox, Finset.mem_filter, Finset.mem_univ, true_and]
  intro p
  exact symAt_mem S hS p (v p)

def flipAt (p : Fin 4) (v : Cube4) : Cube4 :=
  fun q => if q = p then !v q else v q

lemma cubeAdj_flipAt (p : Fin 4) (v : Cube4) : cubeAdj v (flipAt p v) := by
  unfold cubeAdj cubeDiff
  have hf : Finset.univ.filter (fun q : Fin 4 => v q ≠ flipAt p v q) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hne
      by_contra hqp
      exact hne (by simp [flipAt, hqp])
    · intro hq
      subst hq
      simp only [flipAt, ite_true]
      cases v q <;> simp
  rw [hf]
  simp

lemma cubeAdj_symm {d : ℕ} {u v : Cube d} (h : cubeAdj u v) : cubeAdj v u := by
  unfold cubeAdj cubeDiff at *
  have hf : Finset.univ.filter (fun p : Fin d => v p ≠ u p) =
      Finset.univ.filter (fun p : Fin d => u p ≠ v p) := by
    ext p
    simp [ne_comm]
  rwa [hf]

def edgeKeys : Finset (Fin 4 × Cube4) :=
  (Finset.univ.product Finset.univ).filter (fun ku => ku.2 ku.1 = false)

set_option maxRecDepth 100000 in
lemma card_edgeKeys : edgeKeys.card = 32 := by
  decide

def internalKeys (C : Finset Cube4) : Finset (Fin 4 × Cube4) :=
  edgeKeys.filter (fun ku => ku.2 ∈ C ∧ flipAt ku.1 ku.2 ∈ C)

def goodEdgeKeys (C : Finset Cube4) : Finset (Fin 4 × Cube4) :=
  edgeKeys.filter (fun ku => ¬ (ku.2 ∈ C ∧ flipAt ku.1 ku.2 ∈ C))

def allowedSym (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2) (p : Fin 4) (u : Cube4) :
    Finset (Fin 9) :=
  Finset.univ.filter (fun s =>
    s ∉ S p ∧ ∀ q : Fin 4, q ≠ p → s ≠ symAt S hS q (u q))

def badSym (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2) (p : Fin 4) (u : Cube4) :
    Finset (Fin 9) :=
  S p ∪ ((Finset.univ.erase p).image (fun q => symAt S hS q (u q)))

lemma allowedSym_eq_sdiff (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2) (p : Fin 4) (u : Cube4) :
    allowedSym S hS p u = Finset.univ \ badSym S hS p u := by
  ext s
  simp only [allowedSym, badSym, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_erase, and_true]
  constructor
  · rintro ⟨hnot, hforall⟩ h
    rcases h with hin | ⟨q, hqp, heq⟩
    · exact hnot hin
    · exact hforall q hqp heq.symm
  · intro h
    constructor
    · intro hin
      exact h (Or.inl hin)
    · intro q hqp heq
      exact h (Or.inr ⟨q, hqp, heq.symm⟩)

lemma card_badSym (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q))
    (p : Fin 4) (u : Cube4) :
    (badSym S hS p u).card = 5 := by
  unfold badSym
  have himg : (((Finset.univ : Finset (Fin 4)).erase p).image
      (fun q => symAt S hS q (u q))).card = 3 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro q hq r hr hqr
      exact (boxWord S hS hdisj u).property hqr
  have hdisjset : Disjoint (S p)
      (((Finset.univ : Finset (Fin 4)).erase p).image
        (fun q => symAt S hS q (u q))) := by
    rw [Finset.disjoint_left]
    intro s hsP hsImg
    rw [Finset.mem_image] at hsImg
    obtain ⟨q, hq, rfl⟩ := hsImg
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    exact (Finset.disjoint_left.mp (hdisj p q hqp.symm)) hsP
      (symAt_mem S hS q (u q))
  rw [Finset.card_union_of_disjoint hdisjset, hS p, himg]

lemma card_allowedSym (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q))
    (p : Fin 4) (u : Cube4) :
    (allowedSym S hS p u).card = 4 := by
  rw [allowedSym_eq_sdiff, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin, card_badSym S hS hdisj p u]

def candidateCond (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2) (p : Fin 4) (u : Cube4) (s : Fin 9) : Prop :=
  s ∉ S p ∧ ∀ q : Fin 4, q ≠ p → s ≠ symAt S hS q (u q)

lemma candidateCond_of_mem_allowedSym (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2) {p : Fin 4} {u : Cube4} {s : Fin 9}
    (hs : s ∈ allowedSym S hS p u) : candidateCond S hS p u s := by
  unfold allowedSym at hs
  exact (Finset.mem_filter.mp hs).2

noncomputable def candidateWord (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q))
    (p : Fin 4) (u : Cube4) (s : Fin 9) : ArrVertex 9 4 :=
  if h : candidateCond S hS p u s then
    ⟨Function.update (boxWord S hS hdisj u).val p s, by
      intro a b hab
      by_cases ha : a = p <;> by_cases hb : b = p
      · rw [ha, hb]
      · subst ha
        rw [Function.update_self, Function.update_of_ne hb] at hab
        exact absurd hab (h.2 b hb)
      · subst hb
        rw [Function.update_self, Function.update_of_ne ha] at hab
        exact absurd hab.symm (h.2 a ha)
      · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact (boxWord S hS hdisj u).property hab⟩
  else boxWord S hS hdisj u

lemma candidateWord_self (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q))
    {p : Fin 4} {u : Cube4} {s : Fin 9}
    (h : candidateCond S hS p u s) :
    (candidateWord S hS hdisj p u s).val p = s := by
  simp [candidateWord, h, Function.update_self]

lemma candidateWord_other (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q))
    {p : Fin 4} {u : Cube4} {s : Fin 9}
    (h : candidateCond S hS p u s) {q : Fin 4} (hq : q ≠ p) :
    (candidateWord S hS hdisj p u s).val q = (boxWord S hS hdisj u).val q := by
  simp [candidateWord, h, Function.update_of_ne hq]



lemma arr_adjacent_candidate_lower (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q))
    {p : Fin 4} {u : Cube4} {s : Fin 9}
    (hcond : candidateCond S hS p u s) :
    arr_adjacent (boxWord S hS hdisj u)
      (candidateWord S hS hdisj p u s) := by
  unfold arr_adjacent
  have hfilter : Finset.univ.filter (fun q : Fin 4 =>
      (boxWord S hS hdisj u).val q ≠
        (candidateWord S hS hdisj p u s).val q) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hne
      by_contra hqp
      apply hne
      rw [candidateWord_other S hS hdisj hcond hqp]
    · intro hq
      subst q
      rw [candidateWord_self S hS hdisj hcond]
      intro heq
      have hmem : (boxWord S hS hdisj u).val p ∈ S p :=
        symAt_mem S hS p (u p)
      rw [heq] at hmem
      exact hcond.1 hmem
  rw [hfilter]
  simp

lemma arr_adjacent_candidate_upper (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q))
    {p : Fin 4} {u : Cube4} {s : Fin 9}
    (hcond : candidateCond S hS p u s) :
    arr_adjacent (boxWord S hS hdisj (flipAt p u))
      (candidateWord S hS hdisj p u s) := by
  unfold arr_adjacent
  have hfilter : Finset.univ.filter (fun q : Fin 4 =>
      (boxWord S hS hdisj (flipAt p u)).val q ≠
        (candidateWord S hS hdisj p u s).val q) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hne
      by_contra hqp
      apply hne
      rw [candidateWord_other S hS hdisj hcond hqp]
      change symAt S hS q ((flipAt p u) q) = symAt S hS q (u q)
      rw [show (flipAt p u) q = u q by simp [flipAt, hqp]]
    · intro hq
      subst q
      rw [candidateWord_self S hS hdisj hcond]
      intro heq
      have hmem : (boxWord S hS hdisj (flipAt p u)).val p ∈ S p :=
        symAt_mem S hS p ((flipAt p u) p)
      rw [heq] at hmem
      exact hcond.1 hmem
  rw [hfilter]
  simp

lemma candidateWord_notMem_boxOf (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q))
    {p : Fin 4} {u : Cube4} {s : Fin 9}
    (hcond : candidateCond S hS p u s) :
    candidateWord S hS hdisj p u s ∉ boxOf S hS hdisj := by
  intro hmem
  unfold boxOf at hmem
  rw [Finset.mem_image] at hmem
  obtain ⟨v, _, hv⟩ := hmem
  have hv_p : (boxWord S hS hdisj v).val p = s := by
    have hcong := congrArg (fun x : ArrVertex 9 4 => x.val p) hv
    rw [candidateWord_self S hS hdisj hcond] at hcong
    exact hcong
  have hmemS : (boxWord S hS hdisj v).val p ∈ S p :=
    symAt_mem S hS p (v p)
  rw [hv_p] at hmemS
  exact hcond.1 hmemS

lemma mem_edgeKeys_iff {ku : Fin 4 × Cube4} :
    ku ∈ edgeKeys ↔ ku.2 ku.1 = false := by
  unfold edgeKeys
  simp

lemma mem_goodEdgeKeys_iff {C : Finset Cube4} {ku : Fin 4 × Cube4} :
    ku ∈ goodEdgeKeys C ↔
      ku.2 ku.1 = false ∧ ¬ (ku.2 ∈ C ∧ flipAt ku.1 ku.2 ∈ C) := by
  unfold goodEdgeKeys
  rw [Finset.mem_filter, mem_edgeKeys_iff]

def outsideBoundary (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q))
    (C : Finset Cube4) : Finset (ArrVertex 9 4) :=
  Finset.univ.filter (fun w =>
    w ∉ boxOf S hS hdisj ∧
    w ∉ (Finset.univ \ C).image (boxWord S hS hdisj) ∧
    ∃ b ∈ (Finset.univ \ C).image (boxWord S hS hdisj), arr_adjacent b w)


lemma mem_outsideBoundary_iff (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q))
    {C : Finset Cube4} {w : ArrVertex 9 4} :
    w ∈ outsideBoundary S hS hdisj C ↔
      w ∉ boxOf S hS hdisj ∧
      w ∉ (Finset.univ \ C).image (boxWord S hS hdisj) ∧
      ∃ b ∈ (Finset.univ \ C).image (boxWord S hS hdisj), arr_adjacent b w := by
  unfold outsideBoundary
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

def candidateFinset (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2) (C : Finset Cube4) :
    Finset (Σ _ : Fin 4 × Cube4, Fin 9) :=
  (goodEdgeKeys C).sigma (fun ku => allowedSym S hS ku.1 ku.2)

lemma card_candidateFinset (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q))
    (C : Finset Cube4) :
    (candidateFinset S hS C).card = 4 * (goodEdgeKeys C).card := by
  unfold candidateFinset
  rw [Finset.card_sigma]
  calc
    (∑ x ∈ goodEdgeKeys C, (allowedSym S hS x.1 x.2).card) =
        ∑ _x ∈ goodEdgeKeys C, 4 := by
      apply Finset.sum_congr rfl
      intro x _
      exact card_allowedSym S hS hdisj x.1 x.2
    _ = (goodEdgeKeys C).card * 4 := by simp
    _ = 4 * (goodEdgeKeys C).card := by ring

lemma candidateFinset_card_le_outsideBoundary (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q))
    (C : Finset Cube4) :
    (candidateFinset S hS C).card ≤ (outsideBoundary S hS hdisj C).card := by
  apply Finset.card_le_card_of_injOn
    (fun x : (Σ _ : Fin 4 × Cube4, Fin 9) =>
      candidateWord S hS hdisj x.1.1 x.1.2 x.2)
  · intro x hx
    have hxF : x ∈ candidateFinset S hS C := by simpa using hx
    unfold candidateFinset at hxF
    rw [Finset.mem_sigma] at hxF
    obtain ⟨hxkey, hxsym⟩ := hxF
    rw [mem_goodEdgeKeys_iff] at hxkey
    obtain ⟨hup, hnotint⟩ := hxkey
    have hcond : candidateCond S hS x.1.1 x.1.2 x.2 :=
      candidateCond_of_mem_allowedSym S hS hxsym
    change candidateWord S hS hdisj x.1.1 x.1.2 x.2 ∈
      outsideBoundary S hS hdisj C
    rw [mem_outsideBoundary_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact candidateWord_notMem_boxOf S hS hdisj hcond
    · intro hmem
      have hbox := Finset.mem_image.mp hmem
      obtain ⟨v, _, hv⟩ := hbox
      have hwbox : candidateWord S hS hdisj x.1.1 x.1.2 x.2 ∈
          boxOf S hS hdisj := by
        unfold boxOf
        rw [Finset.mem_image]
        exact ⟨v, Finset.mem_univ _, hv⟩
      exact (candidateWord_notMem_boxOf S hS hdisj hcond) hwbox
    · let p := x.1.1
      let u := x.1.2
      by_cases huC : u ∈ C
      · have hflipNot : flipAt p u ∉ C := by
          intro hf
          exact hnotint ⟨huC, hf⟩
        refine ⟨boxWord S hS hdisj (flipAt p u), ?_, ?_⟩
        · rw [Finset.mem_image]
          refine ⟨flipAt p u, ?_, rfl⟩
          rw [Finset.mem_sdiff]
          exact ⟨Finset.mem_univ _, hflipNot⟩
        · exact arr_adjacent_candidate_upper S hS hdisj hcond
      · refine ⟨boxWord S hS hdisj u, ?_, ?_⟩
        · rw [Finset.mem_image]
          refine ⟨u, ?_, rfl⟩
          rw [Finset.mem_sdiff]
          exact ⟨Finset.mem_univ _, huC⟩
        · exact arr_adjacent_candidate_lower S hS hdisj hcond
  · intro x hx y hy heq
    have hxF : x ∈ candidateFinset S hS C := by simpa using hx
    have hyF : y ∈ candidateFinset S hS C := by simpa using hy
    unfold candidateFinset at hxF hyF
    rw [Finset.mem_sigma] at hxF hyF
    obtain ⟨hxkey, hxsym⟩ := hxF
    obtain ⟨hykey, hysym⟩ := hyF
    rw [mem_goodEdgeKeys_iff] at hxkey hykey
    have hxcond : candidateCond S hS x.1.1 x.1.2 x.2 :=
      candidateCond_of_mem_allowedSym S hS hxsym
    have hycond : candidateCond S hS y.1.1 y.1.2 y.2 :=
      candidateCond_of_mem_allowedSym S hS hysym
    rcases x with ⟨⟨p1, u1⟩, s1⟩
    rcases y with ⟨⟨p2, u2⟩, s2⟩
    dsimp only at hxcond hycond heq
    have hp_eq : p1 = p2 := by
      by_contra hne
      have hne' : p2 ≠ p1 := Ne.symm hne
      have h1 : (candidateWord S hS hdisj p1 u1 s1).val p2 ∈ S p2 := by
        rw [candidateWord_other S hS hdisj hxcond hne']
        exact symAt_mem S hS p2 (u1 p2)
      have h2 : (candidateWord S hS hdisj p1 u1 s1).val p2 =
          (candidateWord S hS hdisj p2 u2 s2).val p2 := by rw [heq]
      rw [h2, candidateWord_self S hS hdisj hycond] at h1
      exact hycond.1 h1
    subst hp_eq
    have hs_eq : s1 = s2 := by
      have hval := congrArg (fun w : ArrVertex 9 4 => w.val p1) heq
      rw [candidateWord_self S hS hdisj hxcond,
        candidateWord_self S hS hdisj hycond] at hval
      exact hval
    have hu_eq : u1 = u2 := by
      funext q
      by_cases hq : q = p1
      · subst q
        have h1 : u1 p1 = false := by simpa using hxkey.1
        have h2 : u2 p1 = false := by simpa using hykey.1
        rw [h1, h2]
      · have h1 : (candidateWord S hS hdisj p1 u1 s1).val q =
            symAt S hS q (u1 q) := by
          rw [candidateWord_other S hS hdisj hxcond hq]
          rfl
        have h2 : (candidateWord S hS hdisj p1 u2 s2).val q =
            symAt S hS q (u2 q) := by
          rw [candidateWord_other S hS hdisj hycond hq]
          rfl
        have hqeq : (candidateWord S hS hdisj p1 u1 s1).val q =
            (candidateWord S hS hdisj p1 u2 s2).val q := by rw [heq]
        rw [h1, h2] at hqeq
        exact symAt_inj S hS q hqeq
    subst hs_eq
    subst hu_eq
    rfl



lemma mem_internalKeys_iff {C : Finset Cube4} {ku : Fin 4 × Cube4} :
    ku ∈ internalKeys C ↔
      ku.2 ku.1 = false ∧ ku.2 ∈ C ∧ flipAt ku.1 ku.2 ∈ C := by
  unfold internalKeys
  rw [Finset.mem_filter, mem_edgeKeys_iff]

def pairFst (p : Fin 4) (u : Cube4) (b : Bool) : Cube4 :=
  if b then u else flipAt p u

def pairSnd (p : Fin 4) (u : Cube4) (b : Bool) : Cube4 :=
  if b then flipAt p u else u

lemma map_pair_eq_of_ne (p : Fin 4) (u : Cube4) (b : Bool) {q : Fin 4}
    (hq : q ≠ p) : (pairFst p u b) q = (pairSnd p u b) q := by
  cases b <;> simp [pairFst, pairSnd, flipAt, hq]

lemma map_pair_ne_apply (p : Fin 4) (u : Cube4) (b : Bool) :
    pairFst p u b p ≠ pairSnd p u b p := by
  intro h
  cases b
  · simp only [pairFst, pairSnd, Bool.false_eq_true, ite_false] at h
    cases u p <;> simp [flipAt] at h
  · simp only [pairFst, pairSnd, ite_true] at h
    cases u p <;> simp [flipAt] at h

lemma map_pair_ne (p : Fin 4) (u : Cube4) (b : Bool) :
    pairFst p u b ≠ pairSnd p u b := by
  intro h
  exact map_pair_ne_apply p u b (congrFun h p)

lemma internalKeys_double_le_ordered (C : Finset Cube4) :
    2 * (internalKeys C).card ≤ orderedCubeEdges C := by
  rw [orderedCubeEdges_eq_card_edgePairs]
  let dom := (internalKeys C).product (Finset.univ : Finset Bool)
  have hdomcard : dom.card = 2 * (internalKeys C).card := by
    dsimp only [dom]
    simp [Finset.card_product, Nat.mul_comm]
  let f : (Fin 4 × Cube4) × Bool → Cube4 × Cube4 := fun x =>
    (pairFst x.1.1 x.1.2 x.2, pairSnd x.1.1 x.1.2 x.2)
  have hle : dom.card ≤ (edgePairs C).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      have hxF : x ∈ dom := by simpa using hx
      dsimp only [dom] at hxF
      have hxprod := Finset.mem_product.mp hxF
      have hxint : x.1 ∈ internalKeys C := hxprod.1
      rw [mem_internalKeys_iff] at hxint
      obtain ⟨hup, huC, hflipC⟩ := hxint
      rcases x with ⟨⟨p, u⟩, b⟩
      dsimp only at huC hflipC
      change f (⟨⟨p, u⟩, b⟩) ∈ edgePairs C
      dsimp only [f]
      cases b
      · simp only [pairFst, pairSnd, Bool.false_eq_true, ite_false]
        rw [mem_edgePairs_iff]
        exact ⟨hflipC, huC, cubeAdj_symm (cubeAdj_flipAt p u)⟩
      · simp only [pairFst, pairSnd, ite_true]
        rw [mem_edgePairs_iff]
        exact ⟨huC, hflipC, cubeAdj_flipAt p u⟩
    · intro x hx y hy heq
      have hxF : x ∈ dom := by simpa using hx
      have hyF : y ∈ dom := by simpa using hy
      dsimp only [dom] at hxF hyF
      have hxprod := Finset.mem_product.mp hxF
      have hyprod := Finset.mem_product.mp hyF
      have hxint : x.1 ∈ internalKeys C := hxprod.1
      have hyint : y.1 ∈ internalKeys C := hyprod.1
      rw [mem_internalKeys_iff] at hxint hyint
      obtain ⟨hup1, _, _⟩ := hxint
      obtain ⟨hup2, _, _⟩ := hyint
      rcases x with ⟨⟨p1, u1⟩, b1⟩
      rcases y with ⟨⟨p2, u2⟩, b2⟩
      change (pairFst p1 u1 b1, pairSnd p1 u1 b1) =
        (pairFst p2 u2 b2, pairSnd p2 u2 b2) at heq
      dsimp only at hup1 hup2
      have hp : p1 = p2 := by
        by_contra hne
        have hfun1 : pairFst p1 u1 b1 = pairFst p2 u2 b2 :=
          congrArg Prod.fst heq
        have hfun2 : pairSnd p1 u1 b1 = pairSnd p2 u2 b2 :=
          congrArg Prod.snd heq
        have h1 : pairFst p1 u1 b1 p1 = pairFst p2 u2 b2 p1 :=
          congrFun hfun1 p1
        have h2 : pairSnd p1 u1 b1 p1 = pairSnd p2 u2 b2 p1 :=
          congrFun hfun2 p1
        have hyeq : pairFst p2 u2 b2 p1 = pairSnd p2 u2 b2 p1 :=
          map_pair_eq_of_ne p2 u2 b2 (q := p1) hne
        exact map_pair_ne_apply p1 u1 b1 (h1.trans (hyeq.trans h2.symm))
      subst hp
      cases b1 <;> cases b2
      · simp only [pairFst, pairSnd, Bool.false_eq_true, ite_false, Prod.mk.injEq] at heq
        have hu : u1 = u2 := heq.2
        subst hu
        rfl
      · simp only [pairFst, pairSnd, Bool.false_eq_true, ite_false, ite_true,
          Prod.mk.injEq] at heq
        have hbit := congrFun heq.1 p1
        simp only [flipAt, ite_true, hup1, hup2, Bool.not_false] at hbit
        exact Bool.noConfusion hbit
      · simp only [pairFst, pairSnd, Bool.false_eq_true, ite_false, ite_true,
          Prod.mk.injEq] at heq
        have hbit := congrFun heq.2 p1
        simp only [flipAt, ite_true, hup1, hup2, Bool.not_false] at hbit
        exact Bool.noConfusion hbit
      · simp only [pairFst, pairSnd, ite_true, Prod.mk.injEq] at heq
        have hu : u1 = u2 := heq.1
        subst hu
        rfl
  rw [← hdomcard]
  exact hle

lemma good_card_add_internal_card (C : Finset Cube4) :
    (goodEdgeKeys C).card + (internalKeys C).card = edgeKeys.card := by
  have hdisj : Disjoint (goodEdgeKeys C) (internalKeys C) := by
    rw [Finset.disjoint_left]
    intro ku hg hi
    rw [mem_goodEdgeKeys_iff] at hg
    rw [mem_internalKeys_iff] at hi
    exact hg.2 ⟨hi.2.1, hi.2.2⟩
  have hunion : goodEdgeKeys C ∪ internalKeys C = edgeKeys := by
    ext ku
    rw [Finset.mem_union]
    constructor
    · intro h
      rcases h with h | h
      · rw [mem_goodEdgeKeys_iff] at h
        rw [mem_edgeKeys_iff]
        exact h.1
      · rw [mem_internalKeys_iff] at h
        rw [mem_edgeKeys_iff]
        exact h.1
    · intro hku
      rw [mem_edgeKeys_iff] at hku
      by_cases hint : ku.2 ∈ C ∧ flipAt ku.1 ku.2 ∈ C
      · right
        rw [mem_internalKeys_iff]
        exact ⟨hku, hint.1, hint.2⟩
      · left
        rw [mem_goodEdgeKeys_iff]
        exact ⟨hku, hint⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

theorem outsideBoundary_ge_100 (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q))
    {C : Finset Cube4} (hC : C.card = 6) :
    100 ≤ (outsideBoundary S hS hdisj C).card := by
  have hle := candidateFinset_card_le_outsideBoundary S hS hdisj C
  have hcard := card_candidateFinset S hS hdisj C
  have hord14 : orderedCubeEdges C ≤ 14 := by
    have h := orderedCubeEdges_le_edgeBound C
    have hb : edgeBound 4 6 = 14 := by decide
    rw [hC, hb] at h
    exact h
  have hintdouble := internalKeys_double_le_ordered C
  have hint7 : (internalKeys C).card ≤ 7 := by omega
  have hgood25 : 25 ≤ (goodEdgeKeys C).card := by
    have hpart := good_card_add_internal_card C
    have h32 := card_edgeKeys
    omega
  omega



/-- Outside-box boundary of a 10-point subset of the 16-point box. -/
def boxOutsideBoundary (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q))
    (B : Finset (ArrVertex 9 4)) : Finset (ArrVertex 9 4) :=
  Finset.univ.filter (fun w =>
    w ∉ boxOf S hS hdisj ∧ w ∉ B ∧ ∃ b ∈ B, arr_adjacent b w)

/-- Any 10-point subset of an arbitrary pairwise-disjoint binary 4-box has at
least 100 outside-box neighbours. -/
theorem boxOutsideBoundary_ge_100 (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q))
    (B : Finset (ArrVertex 9 4))
    (hBsub : B ⊆ boxOf S hS hdisj) (hBcard : B.card = 10) :
    100 ≤ (boxOutsideBoundary S hS hdisj B).card := by
  let H : Finset Cube4 :=
    Finset.univ.filter (fun v => boxWord S hS hdisj v ∈ B)
  have hHimg : H.image (boxWord S hS hdisj) = B := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_image] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact (Finset.mem_filter.mp hv).2
    · intro hx
      have hxbox : x ∈ boxOf S hS hdisj := hBsub hx
      unfold boxOf at hxbox
      rw [Finset.mem_image] at hxbox
      obtain ⟨v, _, rfl⟩ := hxbox
      rw [Finset.mem_image]
      refine ⟨v, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  have hHcard : H.card = 10 := by
    have hc := congrArg Finset.card hHimg
    rw [Finset.card_image_of_injective _ (boxWord_injective S hS hdisj)] at hc
    omega
  let C : Finset Cube4 := Finset.univ \ H
  have hHsub : H ⊆ (Finset.univ : Finset Cube4) := Finset.subset_univ _
  have hCcard : C.card = 6 := by
    change (Finset.univ \ H).card = 6
    have hcard := Finset.card_sdiff_add_card_eq_card hHsub
    have huniv : (Finset.univ : Finset Cube4).card = 16 := by
      simp [Cube4, Cube]
    omega
  have hHC : Finset.univ \ C = H := by
    ext v
    simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  have hCimg : (Finset.univ \ C).image (boxWord S hS hdisj) = B := by
    rw [hHC]
    exact hHimg
  have hEq : outsideBoundary S hS hdisj C =
      boxOutsideBoundary S hS hdisj B := by
    ext w
    rw [mem_outsideBoundary_iff]
    simp only [boxOutsideBoundary, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hCimg]
  rw [← hEq]
  exact outsideBoundary_ge_100 S hS hdisj hCcard



lemma goodEdgeKeys_empty : goodEdgeKeys (∅ : Finset Cube4) = edgeKeys := by
  ext ku
  rw [mem_goodEdgeKeys_iff, mem_edgeKeys_iff]
  simp

theorem outsideBoundary_empty_ge_128 (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q)) :
    128 ≤ (outsideBoundary S hS hdisj ∅).card := by
  have hle := candidateFinset_card_le_outsideBoundary S hS hdisj (∅ : Finset Cube4)
  have hcard := card_candidateFinset S hS hdisj (∅ : Finset Cube4)
  have hgood : (goodEdgeKeys (∅ : Finset Cube4)).card = 32 := by
    rw [goodEdgeKeys_empty, card_edgeKeys]
  omega



lemma boxOf_eq_symbolBox (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q)) :
    boxOf S hS hdisj = symbolBox S := by
  apply Finset.eq_of_subset_of_card_le (boxOf_subset_symbolBox S hS hdisj)
  rw [card_boxOf]
  calc (symbolBox S).card ≤ ∏ p : Fin 4, (S p).card := card_symbolBox_le S
    _ = ∏ _p : Fin 4, 2 := Finset.prod_congr rfl (fun p _ => hS p)
    _ = 16 := by norm_num

lemma card_cube_fixed_bit (p : Fin 4) (b : Bool) :
    (Finset.univ.filter (fun v : Cube4 => v p = b)).card = 8 := by
  fin_cases p <;> cases b <;> decide

/-- A 10-point subset of the box cannot avoid a symbol that belongs to one of
the coordinate pairs. -/
lemma box_avoids_symbol_of_ten_subset (S : Fin 4 → Finset (Fin 9))
    (hS : ∀ p : Fin 4, (S p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q))
    (B : Finset (ArrVertex 9 4)) (a : Fin 9)
    (hBsub : B ⊆ boxOf S hS hdisj) (hBcard : B.card = 10)
    (havoid : ∀ b ∈ B, ∀ p : Fin 4, b.val p ≠ a) :
    ∀ p : Fin 4, a ∉ S p := by
  intro p hp
  let H : Finset Cube4 :=
    Finset.univ.filter (fun v => boxWord S hS hdisj v ∈ B)
  have hHimg : H.image (boxWord S hS hdisj) = B := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_image] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact (Finset.mem_filter.mp hv).2
    · intro hx
      have hxbox : x ∈ boxOf S hS hdisj := hBsub hx
      unfold boxOf at hxbox
      rw [Finset.mem_image] at hxbox
      obtain ⟨v, _, rfl⟩ := hxbox
      rw [Finset.mem_image]
      refine ⟨v, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  have hHcard : H.card = 10 := by
    have hc := congrArg Finset.card hHimg
    rw [Finset.card_image_of_injective _ (boxWord_injective S hS hdisj)] at hc
    omega
  have hmem_pair := mem_S_eq_symAt S hS p hp
  have hHle8 : H.card ≤ 8 := by
    rcases hmem_pair with ha0 | ha1
    · have hsub : H ⊆ Finset.univ.filter (fun v : Cube4 => v p = true) := by
        intro v hv
        rw [Finset.mem_filter] at hv
        have hb : boxWord S hS hdisj v ∈ B := hv.2
        have hne : (boxWord S hS hdisj v).val p ≠ a := havoid _ hb p
        have hvbit : (boxWord S hS hdisj v).val p = symAt S hS p (v p) := rfl
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        cases hvp : v p
        · exfalso
          apply hne
          rw [hvbit, hvp]
          exact ha0.symm
        · rfl
      calc H.card ≤ (Finset.univ.filter (fun v : Cube4 => v p = true)).card :=
            Finset.card_le_card hsub
        _ = 8 := card_cube_fixed_bit p true
    · have hsub : H ⊆ Finset.univ.filter (fun v : Cube4 => v p = false) := by
        intro v hv
        rw [Finset.mem_filter] at hv
        have hb : boxWord S hS hdisj v ∈ B := hv.2
        have hne : (boxWord S hS hdisj v).val p ≠ a := havoid _ hb p
        have hvbit : (boxWord S hS hdisj v).val p = symAt S hS p (v p) := rfl
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        cases hvp : v p
        · rfl
        · exfalso
          apply hne
          rw [hvbit, hvp]
          exact ha1.symm
      calc H.card ≤ (Finset.univ.filter (fun v : Cube4 => v p = false)).card :=
            Finset.card_le_card hsub
        _ = 8 := card_cube_fixed_bit p false
  omega


end BoxShadow

end

end Arrangement
