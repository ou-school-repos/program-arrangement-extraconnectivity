/-
  A105HammingCut.lean
  ===================
  The `A(10,5)` Hamming-ball set of size 26 gives a valid `25`-extra cut with
  boundary `298`, improving the full-star bound `300` to
  `kappa_25(A(10,5)) <= 298`.

  The proof classifies vertices by how many coordinates use their designated
  binary pair `{p, 5+p}`.  The 26-set itself is an embedded Hamming ball; every
  vertex with at most three matched coordinates is far from the ball, and those
  vertices are connected to the zero-match stratum.  The zero-match stratum is
  connected by a greedy coordinate-fixing argument.  Finally, the only far
  vertices with four matched coordinates can move in one step to the low
  stratum; five matched coordinates are always in the ball or its boundary.
-/

import Arrangement.FullStarBasic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

set_option autoImplicit false

namespace Arrangement.A105

open Arrangement Arrangement.StarCut Arrangement.ExtraConnectivity

abbrev V105 := ArrVertex 10 5

def lowSym (p : Fin 5) : Fin 10 := ⟨p.val, by have := p.isLt; omega⟩

def highSym (p : Fin 5) : Fin 10 :=
  ⟨5 + p.val, by have := p.isLt; omega⟩

/-- The designated binary pair of coordinate `p`. -/
def IsPair (p : Fin 5) (s : Fin 10) : Prop :=
  s = lowSym p ∨ s = highSym p

instance (p : Fin 5) (s : Fin 10) : Decidable (IsPair p s) := by
  unfold IsPair
  infer_instance

lemma low_ne_high (p : Fin 5) : lowSym p ≠ highSym p := by
  intro h
  have hv := congrArg Fin.val h
  simp [lowSym, highSym] at hv

def matchSet (x : V105) : Finset (Fin 5) :=
  Finset.univ.filter (fun p => IsPair p (x.val p))

def matchCount (x : V105) : ℕ := (matchSet x).card

def Low (x : V105) : Prop := matchCount x ≤ 3

def Zero (x : V105) : Prop := ∀ p : Fin 5, ¬ IsPair p (x.val p)

instance (x : V105) : Decidable (Low x) := by
  unfold Low
  infer_instance

instance (x : V105) : Decidable (Zero x) := by
  unfold Zero
  infer_instance

def lowSet : Finset V105 := Finset.univ.filter (fun x => Low x)

def zeroSet : Finset V105 := Finset.univ.filter (fun x => Zero x)

lemma mem_lowSet {x : V105} : x ∈ lowSet ↔ Low x := by
  simp [lowSet]

lemma mem_zeroSet {x : V105} : x ∈ zeroSet ↔ Zero x := by
  simp [zeroSet]

lemma zero_imp_low {x : V105} (hx : Zero x) : Low x := by
  have h0 : matchCount x = 0 := by
    unfold matchCount matchSet
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _
    exact hx p
  unfold Low
  omega

lemma zeroSet_subset_lowSet : zeroSet ⊆ lowSet := by
  intro x hx
  exact mem_lowSet.mpr (zero_imp_low (mem_zeroSet.mp hx))

lemma matchCount_eq_five_of_all_pair {x : V105}
    (h : ∀ p : Fin 5, IsPair p (x.val p)) : matchCount x = 5 := by
  have hfilter : matchSet x = Finset.univ := by
    ext p
    simp [matchSet, h p]
  unfold matchCount
  rw [hfilter, Finset.card_univ, Fintype.card_fin]

lemma matchCount_le_succ_of_adj {x y : V105} (h : arr_adjacent x y) :
    matchCount y ≤ matchCount x + 1 := by
  obtain ⟨p, _hpne, hsame⟩ := FullStar.exists_unique_diff_of_adj h
  have hsub : matchSet y ⊆ insert p (matchSet x) := by
    intro q hq
    rw [matchSet, Finset.mem_filter] at hq
    rw [Finset.mem_insert]
    by_cases hqp : q = p
    · exact Or.inl hqp
    · right
      rw [matchSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hxy : x.val q = y.val q := hsame q hqp
      have hqpair : IsPair q (y.val q) := hq.2
      rw [← hxy] at hqpair
      exact hqpair
  calc
    matchCount y = (matchSet y).card := rfl
    _ ≤ (insert p (matchSet x)).card := Finset.card_le_card hsub
    _ ≤ (matchSet x).card + 1 := Finset.card_insert_le _ _
    _ = matchCount x + 1 := rfl

/-! ## The Hamming-ball set and its basic boundary separation -/

def wOf (i : Nat) : V105 :=
  embed_vertex 10 5 5 (nat_to_cube 5 i) (by decide) (by decide)

def W : Finset V105 := hamming_ball_subset 26 10 5 5 (by decide) (by decide)

lemma mem_W_iff {v : V105} : v ∈ W ↔ ∃ i, i < 26 ∧ wOf i = v := by
  unfold W hamming_ball_subset wOf
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [Finset.mem_range] at hi
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, Finset.mem_range.mpr hi, h⟩

lemma mem_W_imp_all_pair {v : V105} (hv : v ∈ W) :
    ∀ p : Fin 5, IsPair p (v.val p) := by
  rw [mem_W_iff] at hv
  obtain ⟨i, _hi, rfl⟩ := hv
  intro p
  unfold wOf embed_vertex embed_cube
  have hp : p.val < 5 := p.isLt
  simp only [hp, ↓reduceDIte]
  split_ifs with hb
  · right
    apply Fin.ext
    simp [highSym]
  · left
    apply Fin.ext
    simp [lowSym]

lemma low_mem_far {x : V105} (hx : Low x) : x ∈ far W := by
  rw [mem_far]
  constructor
  · intro hW
    have h5 := matchCount_eq_five_of_all_pair (mem_W_imp_all_pair hW)
    unfold Low at hx
    omega
  · intro w hw hadj
    have h5w := matchCount_eq_five_of_all_pair (mem_W_imp_all_pair hw)
    have hle := matchCount_le_succ_of_adj (adj_symm hadj)
    unfold Low at hx
    omega

/-! ## Finding an unused non-pair symbol -/

lemma exists_unused_nonpair (x : V105) (p : Fin 5) :
    ∃ s : Fin 10, (∀ q : Fin 5, x.val q ≠ s) ∧ ¬ IsPair p s := by
  classical
  let used : Finset (Fin 10) := (Finset.univ : Finset (Fin 5)).image x.val
  let forb : Finset (Fin 10) := {lowSym p, highSym p}
  have hused_card : used.card = 5 := by
    unfold used
    rw [Finset.card_image_of_injective _ x.property]
    simp
  have hforb_card : forb.card = 2 := by
    unfold forb
    rw [Finset.card_pair (low_ne_high p)]
  have hex : ∃ s : Fin 10, s ∉ used ∪ forb := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (Fin 10)) ⊆ used ∪ forb :=
      fun s _ => h s
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hle
    have hle2 := Finset.card_union_le used forb
    omega
  obtain ⟨s, hsnot⟩ := hex
  rw [Finset.mem_union, not_or] at hsnot
  obtain ⟨hs_used, hs_forb⟩ := hsnot
  refine ⟨s, ?_, ?_⟩
  · intro q hq
    apply hs_used
    unfold used
    rw [Finset.mem_image]
    exact ⟨q, Finset.mem_univ _, hq⟩
  · intro hp
    apply hs_forb
    unfold forb
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact hp

/-! ## Moving a matched coordinate to a non-pair symbol -/

lemma matchSet_setPos_nonpair (x : V105) (p : Fin 5) (s : Fin 10)
    (hs : ∀ q : Fin 5, x.val q ≠ s) (hsp : ¬ IsPair p s) :
    matchSet (setPos x p s hs) = (matchSet x).erase p := by
  ext q
  by_cases hqp : q = p
  · subst hqp
    have hleft : q ∉ matchSet (setPos x q s hs) := by
      rw [matchSet, Finset.mem_filter]
      rintro ⟨_, hpair⟩
      rw [setPos_same] at hpair
      exact hsp hpair
    have hright : q ∉ (matchSet x).erase q := by
      rw [Finset.mem_erase]
      tauto
    simp [hleft, hright]
  · have hzq : (setPos x p s hs).val q = x.val q :=
      setPos_other x p s hs hqp
    simp only [matchSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    rw [hzq]
    exact ⟨fun h => ⟨hqp, h⟩, fun h => h.2⟩

lemma matchCount_setPos_nonpair (x : V105) (p : Fin 5) (s : Fin 10)
    (hs : ∀ q : Fin 5, x.val q ≠ s) (hsp : ¬ IsPair p s)
    (hp : IsPair p (x.val p)) :
    matchCount (setPos x p s hs) = matchCount x - 1 := by
  have hpMem : p ∈ matchSet x := by
    rw [matchSet, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hp⟩
  unfold matchCount
  rw [matchSet_setPos_nonpair x p s hs hsp, Finset.card_erase_of_mem hpMem]

lemma zero_setPos (x : V105) (hx : Zero x) (p : Fin 5) (s : Fin 10)
    (hs : ∀ q : Fin 5, x.val q ≠ s) (hsp : ¬ IsPair p s) :
    Zero (setPos x p s hs) := by
  intro q
  by_cases hqp : q = p
  · subst hqp
    rw [setPos_same]
    exact hsp
  · rw [setPos_other x p s hs hqp]
    exact hx q

lemma exists_reduce_low {x : V105} (hx : Low x) (hpos : 0 < matchCount x) :
    ∃ y : V105, Low y ∧ arr_adjacent x y ∧ matchCount y < matchCount x := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rw [matchSet, Finset.mem_filter] at hp
  obtain ⟨_, hpPair⟩ := hp
  obtain ⟨s, hs_unused, hs_np⟩ := exists_unused_nonpair x p
  let y := setPos x p s hs_unused
  have hadj : arr_adjacent x y := adj_setPos x p s hs_unused
  have hyCard : matchCount y = matchCount x - 1 :=
    matchCount_setPos_nonpair x p s hs_unused hs_np hpPair
  have hyLow : Low y := by
    unfold Low at hx ⊢
    omega
  refine ⟨y, hyLow, hadj, ?_⟩
  omega

lemma low_reaches_zero {x : V105} (hx : Low x) :
    ∃ z : V105, Zero z ∧ ReachIn lowSet x z := by
  let P : Nat → Prop := fun n =>
    ∀ x : V105, Low x → matchCount x = n →
      ∃ z : V105, Zero z ∧ ReachIn lowSet x z
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx hnx
      by_cases h0 : matchCount x = 0
      · have hz : Zero x := by
          intro p hpair
          have hmem : p ∈ matchSet x := by
            rw [matchSet, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hpair⟩
          have hpos : 0 < matchCount x := Finset.card_pos.mpr ⟨p, hmem⟩
          omega
        exact ⟨x, hz, Relation.ReflTransGen.refl⟩
      · have hpos : 0 < matchCount x := Nat.pos_of_ne_zero h0
        obtain ⟨y, hyLow, hadj, hylt⟩ := exists_reduce_low hx hpos
        obtain ⟨z, hz, hreach⟩ :=
          ih (matchCount y) (by omega) y hyLow rfl
        have hxmem : x ∈ lowSet := mem_lowSet.mpr hx
        have hymem : y ∈ lowSet := mem_lowSet.mpr hyLow
        exact ⟨z, hz, (ReachIn.single hxmem hymem hadj).trans hreach⟩
  exact hP (matchCount x) x hx rfl

/-! ## The zero-match stratum is connected -/

lemma zero_fix_one (x y : V105) (hx : Zero x) (hy : Zero y) (p : Fin 5)
    (hprefix : ∀ q : Fin 5, q.val < p.val → x.val q = y.val q) :
    ∃ x' : V105, Zero x' ∧
      (∀ q : Fin 5, q.val ≤ p.val → x'.val q = y.val q) ∧
      ReachIn zeroSet x x' := by
  by_cases heq : x.val p = y.val p
  · refine ⟨x, hx, ?_, Relation.ReflTransGen.refl⟩
    intro q hq
    by_cases hqp : q = p
    · subst hqp
      exact heq
    · exact hprefix q (by
        have hne : q.val ≠ p.val := fun h => hqp (Fin.ext h)
        omega)
  · by_cases hused : ∃ q : Fin 5, x.val q = y.val p
    · obtain ⟨q, hxq⟩ := hused
      have hqp : q ≠ p := by
        intro hpq
        subst hpq
        exact heq hxq
      have hqgt : p.val < q.val := by
        by_contra hle
        have hqlt : q.val < p.val := by
          have hne : q.val ≠ p.val := fun h => hqp (Fin.ext h)
          omega
        have hxyq := hprefix q hqlt
        have hyqp : y.val q = y.val p := by
          rw [← hxyq, hxq]
        exact hqp (y.property hyqp)
      obtain ⟨s, hs_unused, hs_np⟩ := exists_unused_nonpair x q
      let z := setPos x q s hs_unused
      have hzZero : Zero z := zero_setPos x hx q s hs_unused hs_np
      have hz_not_used_y : ∀ r : Fin 5, z.val r ≠ y.val p := by
        intro r
        by_cases hrq : r = q
        · rw [hrq, setPos_same]
          intro hsy
          exact hs_unused q (hxq.trans hsy.symm)
        · rw [setPos_other x q s hs_unused hrq]
          intro hxr
          have hrq' : r = q := x.property (hxr.trans hxq.symm)
          exact hrq hrq'
      let e := setPos z p (y.val p) hz_not_used_y
      have heZero : Zero e := zero_setPos z hzZero p (y.val p) hz_not_used_y (hy p)
      have he_p : e.val p = y.val p :=
        setPos_same z p (y.val p) hz_not_used_y
      have hePrev : ∀ r : Fin 5, r.val < p.val → e.val r = y.val r := by
        intro r hr
        have hrp : r ≠ p := by intro h; subst h; omega
        have hrq : r ≠ q := by intro h; subst h; omega
        rw [setPos_other z p (y.val p) hz_not_used_y hrp]
        dsimp only [z]
        rw [setPos_other x q s hs_unused hrq]
        exact hprefix r hr
      have hxmem : x ∈ zeroSet := mem_zeroSet.mpr hx
      have hzmem : z ∈ zeroSet := mem_zeroSet.mpr hzZero
      have hemem : e ∈ zeroSet := mem_zeroSet.mpr heZero
      have hreach1 : ReachIn zeroSet x z :=
        ReachIn.single hxmem hzmem (adj_setPos x q s hs_unused)
      have hreach2 : ReachIn zeroSet z e :=
        ReachIn.single hzmem hemem (adj_setPos z p (y.val p) hz_not_used_y)
      refine ⟨e, heZero, ?_, hreach1.trans hreach2⟩
      intro r hrle
      by_cases hrp : r = p
      · subst hrp
        exact he_p
      · have hlt : r.val < p.val := by
          have hne : r.val ≠ p.val := fun h => hrp (Fin.ext h)
          omega
        exact hePrev r hlt
    · have hall_ne : ∀ q : Fin 5, x.val q ≠ y.val p := by
        intro q hq
        exact hused ⟨q, hq⟩
      let z := setPos x p (y.val p) hall_ne
      have hzZero : Zero z := zero_setPos x hx p (y.val p) hall_ne (hy p)
      have hz_p : z.val p = y.val p := setPos_same x p (y.val p) hall_ne
      have hzPrev : ∀ q : Fin 5, q.val < p.val → z.val q = y.val q := by
        intro q hqlt
        have hne : q ≠ p := by
          intro h; subst h; omega
        rw [setPos_other x p (y.val p) hall_ne hne]
        exact hprefix q hqlt
      have hxmem : x ∈ zeroSet := mem_zeroSet.mpr hx
      have hzmem : z ∈ zeroSet := mem_zeroSet.mpr hzZero
      have hreach : ReachIn zeroSet x z :=
        ReachIn.single hxmem hzmem (adj_setPos x p (y.val p) hall_ne)
      refine ⟨z, hzZero, ?_, hreach⟩
      intro q hqle
      by_cases hqp : q = p
      · subst hqp
        exact hz_p
      · exact hzPrev q (by
          have hne : q.val ≠ p.val := fun h => hqp (Fin.ext h)
          omega)

lemma zero_fix_prefix (y : V105) (hy : Zero y) :
    ∀ r : Nat, r ≤ 5 → ∀ x : V105, Zero x →
      ∃ z : V105, Zero z ∧
        (∀ q : Fin 5, q.val < r → z.val q = y.val q) ∧
        ReachIn zeroSet x z := by
  intro r
  induction r with
  | zero =>
      intro _ x hx
      exact ⟨x, hx, by intro q hq; omega, Relation.ReflTransGen.refl⟩
  | succ r ih =>
      intro hr5 x hx
      have hrle : r ≤ 5 := by omega
      obtain ⟨z0, hz0, hpref0, hreach0⟩ := ih hrle x hx
      let p : Fin 5 := ⟨r, by omega⟩
      obtain ⟨z1, hz1, hle1, hreach1⟩ :=
        zero_fix_one z0 y hz0 hy p (by
          intro q hq
          exact hpref0 q (by simpa [p] using hq))
      refine ⟨z1, hz1, ?_, hreach0.trans hreach1⟩
      intro q hq
      apply hle1 q
      simpa [p] using Nat.le_of_lt_succ hq

lemma zero_connected {x y : V105} (hx : Zero x) (hy : Zero y) :
    ReachIn zeroSet x y := by
  obtain ⟨z, hz, hpref, hreach⟩ :=
    zero_fix_prefix y hy 5 (by omega) x hx
  have hzy : z = y := by
    apply Subtype.ext
    funext q
    exact hpref q q.isLt
  subst hzy
  exact hreach

lemma low_connected {x y : V105} (hx : Low x) (hy : Low y) :
    ReachIn lowSet x y := by
  obtain ⟨x0, hx0Zero, hx0Reach⟩ := low_reaches_zero hx
  obtain ⟨y0, hy0Zero, hy0Reach⟩ := low_reaches_zero hy
  have hmidZero : ReachIn zeroSet x0 y0 := zero_connected hx0Zero hy0Zero
  have hmidLow : ReachIn lowSet x0 y0 := ReachIn.mono zeroSet_subset_lowSet hmidZero
  exact hx0Reach.trans (hmidLow.trans (ReachIn.symm hy0Reach))

end Arrangement.A105
