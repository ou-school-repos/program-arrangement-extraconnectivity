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

@[irreducible] def W : Finset V105 := hamming_ball_subset 26 10 5 5 (by decide) (by decide)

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


/-! ## Cardinality and boundary value of the Hamming-ball set -/

def arrEquiv105 : V105 ≃ (Fin 5 ↪ Fin 10) where
  toFun x := ⟨x.val, x.property⟩
  invFun e := ⟨e, e.injective⟩
  left_inv x := by rfl
  right_inv e := by rfl

lemma card_arr105 : Fintype.card V105 = 30240 := by
  rw [Fintype.card_congr arrEquiv105, Fintype.card_embedding_eq]
  norm_num [Nat.descFactorial]

lemma mem_W_of_lt {i : Nat} (hi : i < 26) : wOf i ∈ W := by
  rw [mem_W_iff]
  exact ⟨i, hi, rfl⟩

lemma W_card : W.card = 26 := by
  unfold W
  exact hamming_ball_card (R := 26) (n := 10) (k := 5) (d := 5)
    (by decide) (by decide) (by decide)

lemma sum_bit_length_26 : sum_bit_length 26 = 99 := by decide

lemma hamming_value_26 :
    (26 * 5 - E_seq 26) * (10 - 5) - C_constant 26 = 298 := by
  have hE : E_seq 26 = 57 := by norm_num [E_seq, popcount]
  have hS : sum_bit_length 26 = 99 := sum_bit_length_26
  unfold C_constant
  rw [hE, hS]

lemma W_eval : external_neighbors W = 298 := by
  unfold W
  have h := hamming_ball_eval (R := 26) (n := 10) (k := 5) (d := 5)
    (by decide) (by decide) (by decide)
    (hb_cross_collisions_closed (n := 10) (k := 5) 26 (by decide) 5 (by decide)
      (by decide) (by decide))
  rw [h]
  exact hamming_value_26


/-! ## Connectedness of the 26-set and of the far set -/

lemma exists_cube_five (b : Fin 5 → Bool) :
    ∃ i : Fin 32, nat_to_cube 5 i.val = b := by
  revert b
  decide

set_option maxRecDepth 100000 in
lemma parent_ok : ∀ i : Fin 26,
    i.val = 0 ∨ (i.val &&& (i.val - 1) < i.val ∧
      arr_adjacent (wOf (i.val &&& (i.val - 1))) (wOf i.val)) := by
  decide

set_option maxRecDepth 100000 in
lemma six_adj :
    ∀ k : Fin 6, arr_adjacent (wOf (10 + k.val)) (wOf (26 + k.val)) := by
  decide

lemma wOf_reach_zero (i : Nat) (hi : i < 26) :
    ReachIn W (wOf i) (wOf 0) := by
  revert hi
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases h0 : i = 0
    · subst h0
      exact Relation.ReflTransGen.refl
    · have hok := parent_ok ⟨i, hi⟩
      rcases hok with hz | ⟨hlt, hadj⟩
      · exact absurd hz h0
      · have hp_lt26 : i &&& (i - 1) < 26 := lt_trans hlt hi
        have hreachp := ih (i &&& (i - 1)) hlt hp_lt26
        have hmem1 : wOf (i &&& (i - 1)) ∈ W := mem_W_of_lt hp_lt26
        have hmem2 : wOf i ∈ W := mem_W_of_lt hi
        exact (ReachIn.single hmem2 hmem1 (adj_symm hadj)).trans hreachp

lemma W_connected {x y : V105} (hx : x ∈ W) (hy : y ∈ W) :
    ReachIn W x y := by
  rw [mem_W_iff] at hx hy
  obtain ⟨i, hi, rfl⟩ := hx
  obtain ⟨j, hj, rfl⟩ := hy
  exact (wOf_reach_zero i hi).trans (ReachIn.symm (wOf_reach_zero j hj))

lemma all_pair_of_matchCount_five {x : V105} (h5 : matchCount x = 5) :
    ∀ p : Fin 5, IsPair p (x.val p) := by
  intro p
  by_contra hp
  have hsub : matchSet x ⊆ (Finset.univ : Finset (Fin 5)).erase p := by
    intro q hq
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro hqp
    subst hqp
    rw [matchSet, Finset.mem_filter] at hq
    exact hp hq.2
  have hle := Finset.card_le_card hsub
  have hcard : ((Finset.univ : Finset (Fin 5)).erase p).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p)]
    simp
  unfold matchCount at h5
  omega

lemma wOf_eq_of_all_pair {x : V105}
    (hall : ∀ p : Fin 5, IsPair p (x.val p)) :
    ∃ i : Fin 32, wOf i.val = x := by
  let b : Fin 5 → Bool := fun p => decide (x.val p = highSym p)
  obtain ⟨i, hcube⟩ := exists_cube_five b
  refine ⟨i, ?_⟩
  apply Subtype.ext
  funext p
  have hp : p.val < 5 := p.isLt
  have hbit : (nat_to_cube 5 i.val) ⟨p.val, hp⟩ = b p :=
    congrFun hcube ⟨p.val, hp⟩
  unfold wOf embed_vertex embed_cube
  simp only [hp, ↓reduceDIte]
  rw [hbit]
  dsimp only [b]
  by_cases hh : x.val p = highSym p
  · have hbtrue : decide (x.val p = highSym p) = true := decide_eq_true hh
    simp only [hbtrue, ite_true]
    simpa [highSym] using hh.symm
  · have hlow : x.val p = lowSym p := (hall p).resolve_right hh
    have hbfalse : decide (x.val p = highSym p) = false := decide_eq_false hh
    simp only [hbfalse, Bool.false_eq_true, ite_false]
    simpa [lowSym] using hlow.symm

lemma mem_W_or_boundary_of_five {x : V105}
    (hall : ∀ p : Fin 5, IsPair p (x.val p)) :
    x ∈ W ∨ ∃ w ∈ W, arr_adjacent w x := by
  obtain ⟨i, hwi⟩ := wOf_eq_of_all_pair hall
  by_cases hi : i.val < 26
  · left
    rw [← hwi]
    exact mem_W_of_lt hi
  · right
    have hi_ge : 26 ≤ i.val := by omega
    have hi_lt : i.val < 32 := i.isLt
    let k : Fin 6 := ⟨i.val - 26, by omega⟩
    have hk := six_adj k
    have h1 : 10 + k.val = i.val - 16 := by dsimp [k]; omega
    have h2 : 26 + k.val = i.val := by dsimp [k]; omega
    have hadj : arr_adjacent (wOf (i.val - 16)) (wOf i.val) := by
      simpa only [h1, h2] using hk
    refine ⟨wOf (i.val - 16), mem_W_of_lt (by omega), ?_⟩
    rw [← hwi]
    exact hadj

lemma not_far_of_matchCount_five {x : V105} (h5 : matchCount x = 5) :
    x ∉ far W := by
  intro hfar
  rw [mem_far] at hfar
  obtain ⟨hnotW, hnoAdj⟩ := hfar
  rcases mem_W_or_boundary_of_five (all_pair_of_matchCount_five h5) with hxW | ⟨w, hwW, hadj⟩
  · exact hnotW hxW
  · exact hnoAdj w hwW hadj

lemma far_match_le_four {x : V105} (hx : x ∈ far W) : matchCount x ≤ 4 := by
  have hle5 : matchCount x ≤ 5 := by
    unfold matchCount matchSet
    calc
      (Finset.univ.filter (fun p : Fin 5 => IsPair p (x.val p))).card
          ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_filter_le _ _
      _ = 5 := by simp
  by_contra h
  have h5 : matchCount x = 5 := by omega
  exact not_far_of_matchCount_five h5 hx

set_option maxHeartbeats 1000000 in
lemma far_reaches_low {x : V105} (hx : x ∈ far W) :
    ∃ z : V105, Low z ∧ ReachIn (far W) x z := by
  by_cases hlow : Low x
  · exact ⟨x, hlow, Relation.ReflTransGen.refl⟩
  · have hmle := far_match_le_four hx
    have hm4 : matchCount x = 4 := by
      unfold Low at hlow
      omega
    have hpos : 0 < matchCount x := by omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    rw [matchSet, Finset.mem_filter] at hp
    obtain ⟨_, hpPair⟩ := hp
    obtain ⟨s, hs_unused, hs_np⟩ := exists_unused_nonpair x p
    let y := setPos x p s hs_unused
    have hyCard : matchCount y = matchCount x - 1 :=
      matchCount_setPos_nonpair x p s hs_unused hs_np hpPair
    have hyLow : Low y := by
      unfold Low
      rw [hyCard]
      omega
    have hyFar : y ∈ far W := by
      rw [mem_far]
      refine ⟨?_, ?_⟩
      · intro hyW
        have h5 := matchCount_eq_five_of_all_pair (mem_W_imp_all_pair hyW)
        unfold Low at hyLow
        omega
      · intro w hw hadj
        have h5w := matchCount_eq_five_of_all_pair (mem_W_imp_all_pair hw)
        have hle := matchCount_le_succ_of_adj (adj_symm hadj)
        unfold Low at hyLow
        omega
    have hadj : arr_adjacent x y := adj_setPos x p s hs_unused
    exact ⟨y, hyLow, ReachIn.single hx hyFar hadj⟩

lemma far_connected {x y : V105} (hx : x ∈ far W) (hy : y ∈ far W) :
    ReachIn (far W) x y := by
  obtain ⟨zx, hzxLow, hxr⟩ := far_reaches_low hx
  obtain ⟨zy, hzyLow, hyr⟩ := far_reaches_low hy
  have hlow : ReachIn lowSet zx zy := low_connected hzxLow hzyLow
  have hlowFar : ReachIn (far W) zx zy :=
    ReachIn.mono (fun z hz => low_mem_far (mem_lowSet.mp hz)) hlow
  exact hxr.trans (hlowFar.trans (ReachIn.symm hyr))

/-! ## The Hamming ball gives a valid extra cut -/

lemma W_disjoint_boundary : Disjoint W (boundary W) := by
  rw [Finset.disjoint_left]
  intro x hxW hxB
  have hxB' : x ∉ W ∧ ∃ u ∈ W, arr_adjacent u x := by
    simpa only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] using hxB
  have hxnot := hxB'.1
  exact hxnot hxW

lemma complement_boundary_eq_W_union_far :
    Finset.univ \ boundary W = W ∪ far W := by
  ext x
  rw [Finset.mem_sdiff, Finset.mem_union, mem_far]
  simp only [Finset.mem_univ, true_and, boundary, Finset.mem_filter]
  constructor
  · intro h
    by_cases hxW : x ∈ W
    · exact Or.inl hxW
    · right
      refine ⟨hxW, ?_⟩
      intro u hu hadj
      exact h ⟨hxW, u, hu, hadj⟩
  · rintro (hxW | ⟨hxnotW, hno⟩)
    · intro hB
      exact hB.1 hxW
    · rintro ⟨_, u, hu, hadj⟩
      exact hno u hu hadj

def shiftSym (s : Fin 10) : Fin 10 :=
  if h : s.val < 5 then
    ⟨(s.val + 1) % 5, by
      have hmod := Nat.mod_lt (s.val + 1) (by decide : 0 < 5)
      omega⟩
  else
    ⟨5 + (((s.val - 5) + 1) % 5), by
      have hmod := Nat.mod_lt ((s.val - 5) + 1) (by decide : 0 < 5)
      omega⟩

lemma shiftSym_injective : Function.Injective shiftSym := by
  decide

lemma shiftSym_not_pair (p : Fin 5) (b : Bool) :
    ¬ IsPair p (shiftSym (if b then highSym p else lowSym p)) := by
  cases b <;> fin_cases p <;> decide

def zOf (i : Nat) : V105 :=
  ⟨fun p => shiftSym ((wOf i).val p), by
    intro p q hpq
    exact (wOf i).property (shiftSym_injective hpq)⟩

lemma zOf_zero {i : Nat} (hi : i < 26) : Zero (zOf i) := by
  intro p hp
  have hp' : IsPair p (shiftSym ((wOf i).val p)) := hp
  rcases mem_W_imp_all_pair (mem_W_of_lt hi) p with h | h
  · have hnp : ¬ IsPair p (shiftSym (lowSym p)) := by
      simpa using shiftSym_not_pair p false
    rw [h] at hp'
    exact hnp hp'
  · have hnp : ¬ IsPair p (shiftSym (highSym p)) := by
      simpa using shiftSym_not_pair p true
    rw [h] at hp'
    exact hnp hp'

lemma zOf_injective {i j : Nat} (hi : i < 26) (hj : j < 26)
    (h : zOf i = zOf j) : i = j := by
  have hw : wOf i = wOf j := by
    apply Subtype.ext
    funext p
    apply shiftSym_injective
    exact congrFun (congrArg Subtype.val h) p
  have hcube : nat_to_cube 5 i = nat_to_cube 5 j :=
    embed_vertex_injective_cube 10 5 5 (by decide) (by decide) hw
  have h32 : (2 : ℕ) ^ 5 = 32 := by norm_num
  exact nat_to_cube_injective 5 i j (by omega) (by omega) hcube

lemma zOf_mem_far {i : Nat} (hi : i < 26) : zOf i ∈ far W :=
  low_mem_far (zero_imp_low (zOf_zero hi))

lemma far_card_ge_26 : 26 ≤ (far W).card := by
  let S := (Finset.range 26).image zOf
  have hcardS : S.card = 26 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj h
      change i ∈ Finset.range 26 at hi
      change j ∈ Finset.range 26 at hj
      rw [Finset.mem_range] at hi hj
      exact zOf_injective hi hj h
  have hsub : S ⊆ far W := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    change i ∈ Finset.range 26 at hi
    rw [Finset.mem_range] at hi
    exact zOf_mem_far hi
  rw [← hcardS]
  exact Finset.card_le_card hsub

theorem hamming_boundary_isGExtraCut (g : ℕ) (hg : g ≤ 25) :
    IsGExtraCut (boundary W) g := by
  have hT : Finset.univ \ boundary W = W ∪ far W :=
    complement_boundary_eq_W_union_far
  have hno : ∀ x ∈ W, ∀ y ∈ far W, ¬ arr_adjacent x y := by
    intro x hx y hy hadj
    exact (mem_far.mp hy).2 x hx hadj
  have hWconn : ∀ x ∈ W, ∀ y ∈ W, ReachIn W x y := by
    intro x hx y hy
    exact W_connected hx hy
  have hfarconn : ∀ x ∈ far W, ∀ y ∈ far W, ReachIn (far W) x y := by
    intro x hx y hy
    exact far_connected hx hy
  have hWcard : g + 1 ≤ W.card := by rw [W_card]; omega
  have hfarcard : g + 1 ≤ (far W).card := by
    have := far_card_ge_26
    omega
  have hfarne : (far W).Nonempty := Finset.card_pos.mp (by
    have := far_card_ge_26
    omega)
  obtain ⟨z, hzfar⟩ := hfarne
  have hznotB : z ∉ boundary W := by
    intro hzB
    have hzB' : z ∉ W ∧ ∃ u ∈ W, arr_adjacent u z := by
      simpa only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] using hzB
    obtain ⟨u, hu, hadj⟩ := hzB'.2
    exact (mem_far.mp hzfar).2 u hu hadj
  have hzT : z ∈ Finset.univ \ boundary W := by
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, hznotB⟩
  have hxW : wOf 0 ∈ W := mem_W_of_lt (by omega)
  have hxnotB : wOf 0 ∉ boundary W :=
    fun hB => Finset.disjoint_left.mp W_disjoint_boundary hxW hB
  have hxT : wOf 0 ∈ Finset.univ \ boundary W := by
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, hxnotB⟩
  constructor
  · refine ⟨wOf 0, hxT, z, hzT, ?_⟩
    intro hreach
    have hzW : z ∈ W := ReachIn.stays_left hT hno hxW hreach
    exact (mem_far.mp hzfar).1 hzW
  · intro x hxT
    have hxU : x ∈ W ∪ far W := by
      rw [← hT]
      exact hxT
    rcases Finset.mem_union.mp hxU with hxW | hxfar
    · have heq := componentIn_eq_left hT hno hWconn hxW
      rw [heq]
      exact hWcard
    · have heq := componentIn_eq_right hT hno hfarconn hxfar
      rw [heq]
      exact hfarcard
/-- For every `g ≤ 25`, the size-26 Hamming-ball set supplies a valid cut of
size 298 in `A(10,5)`. -/
theorem kappa_le_hamming_cut (g : ℕ) (hg : g ≤ 25) :
    ExtraConnectivity.kappa g 10 5 ≤ (298 : ℕ∞) := by
  have hcut := hamming_boundary_isGExtraCut g hg
  have hle := ExtraConnectivity.kappa_le_of_isGExtraCut hcut
  have hcard : ((boundary W).card : ℕ∞) = (298 : ℕ∞) :=
    congrArg (fun n : ℕ => (n : ℕ∞)) ((card_boundary W).trans W_eval)
  exact hcard ▸ hle

/-- Conditional exactness at 298: the Hamming-ball cut supplies the upper
bound, and the profile hypothesis supplies the matching lower bound. -/
theorem kappa_eq_298_A10_5_of_profile_lower (g : ℕ) (hg : g ≤ 25)
    (hprof : ∀ r : ℕ, g + 1 ≤ r →
      2 * r ≤ Fintype.card (ArrVertex 10 5) →
      298 ≤ boundary_profile r 10 5) :
    ExtraConnectivity.kappa g 10 5 = (298 : ℕ∞) := by
  have h := ExtraConnectivity.kappa_eq_of_cut_of_profile_lower
    (hamming_boundary_isGExtraCut g hg)
    (by
      intro r hr1 hr2
      have hcard : (boundary W).card = 298 := by
        rw [card_boundary, W_eval]
      rw [hcard]
      exact hprof r hr1 hr2)
  simpa only [card_boundary, W_eval, Nat.cast_ofNat] using h

end Arrangement.A105
