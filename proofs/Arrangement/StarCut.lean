import Arrangement.ArrDefs
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Residual connectivity of star cuts

For `3 ≤ k < n` and any set `S` of vertices of `A(n,k)` made of a centre `v` and
some of its neighbours, deleting the external boundary of `S` leaves exactly two
connected pieces: `S` and the far set, and the far set is at least as large as
`S`.  The main statement is `star_cut_two_components`.

This file does not define `g`-extra connectivity; see
`docs/star-residual-connectivity.md` for that corollary.

The proof that the vertices differing from `v` everywhere are connected uses a
greedy argument: fix one disagreeing position at a time, with at most three
moves, each touching only disagreeing positions.
-/

set_option autoImplicit false

namespace Arrangement.StarCut

variable {n k : ℕ}

/-! ## Single moves -/

/-- Change position `i` of `x` to a symbol `s` that `x` does not use. -/
def setPos (x : ArrVertex n k) (i : Fin k) (s : Fin n) (hs : ∀ p, x.val p ≠ s) :
    ArrVertex n k :=
  ⟨Function.update x.val i s, by
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · subst ha
      rw [Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab.symm (hs b)
    · subst hb
      rw [Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab (hs a)
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact x.property hab⟩

lemma setPos_same (x : ArrVertex n k) (i : Fin k) (s : Fin n)
    (hs : ∀ p, x.val p ≠ s) : (setPos x i s hs).val i = s := by
  change Function.update x.val i s i = s
  rw [Function.update_self]

lemma setPos_other (x : ArrVertex n k) (i : Fin k) (s : Fin n)
    (hs : ∀ p, x.val p ≠ s) {p : Fin k} (hp : p ≠ i) :
    (setPos x i s hs).val p = x.val p := by
  change Function.update x.val i s p = x.val p
  rw [Function.update_of_ne hp]

lemma adj_setPos (x : ArrVertex n k) (i : Fin k) (s : Fin n)
    (hs : ∀ p, x.val p ≠ s) : arr_adjacent x (setPos x i s hs) := by
  unfold arr_adjacent
  have h : (Finset.univ.filter
      (fun p : Fin k => x.val p ≠ (setPos x i s hs).val p)) = {i} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hne
      by_contra hp
      exact hne (setPos_other x i s hs hp).symm
    · rintro rfl
      rw [setPos_same]
      exact hs p
  rw [h, Finset.card_singleton]

lemma adj_symm {x y : ArrVertex n k} (h : arr_adjacent x y) :
    arr_adjacent y x := by
  unfold arr_adjacent at h ⊢
  simpa only [ne_comm] using h

/-- Some symbol is unused by `x` when `k < n`. -/
lemma exists_spare (hkn : k < n) (x : ArrVertex n k) :
    ∃ s : Fin n, ∀ p, x.val p ≠ s := by
  by_contra h
  push Not at h
  have hsurj : Function.Surjective x.val := h
  have := Fintype.card_le_of_surjective _ hsurj
  simp at this
  omega

/-! ## Distance from the centre in positions -/

/-- The positions at which `x` differs from `v`. -/
def diff (v x : ArrVertex n k) : Finset (Fin k) :=
  Finset.univ.filter (fun p => x.val p ≠ v.val p)

lemma mem_diff {v x : ArrVertex n k} {p : Fin k} :
    p ∈ diff v x ↔ x.val p ≠ v.val p := by
  simp [diff]

/-- One move changes the number of differing positions by at most one. -/
lemma card_diff_le_of_adj (v : ArrVertex n k) {u w : ArrVertex n k}
    (h : arr_adjacent u w) : (diff v w).card ≤ (diff v u).card + 1 := by
  have hsub : diff v w ⊆
      diff v u ∪ Finset.univ.filter (fun p => u.val p ≠ w.val p) := by
    intro p hp
    rw [Finset.mem_union]
    by_cases huw : u.val p = w.val p
    · left
      rw [mem_diff] at hp ⊢
      rwa [huw]
    · right
      simpa using huw
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (diff v u)
    (Finset.univ.filter (fun p => u.val p ≠ w.val p))
  unfold arr_adjacent at h
  omega

lemma card_diff_self (v : ArrVertex n k) : (diff v v).card = 0 := by
  simp [diff]

lemma eq_of_card_diff_zero {v x : ArrVertex n k} (h : (diff v x).card = 0) :
    x = v := by
  apply Subtype.ext
  funext p
  by_contra hp
  have : p ∈ diff v x := mem_diff.mpr hp
  rw [Finset.card_eq_zero] at h
  simp [h] at this

lemma adj_of_card_diff_one {v x : ArrVertex n k} (h : (diff v x).card = 1) :
    arr_adjacent v x := by
  unfold arr_adjacent
  unfold diff at h
  simpa only [ne_comm] using h

/-! ## Reachability inside a vertex set -/

/-- One edge with both ends in `T`. -/
def Step (T : Finset (ArrVertex n k)) (a b : ArrVertex n k) : Prop :=
  a ∈ T ∧ b ∈ T ∧ arr_adjacent a b

/-- `y` is reachable from `x` by edges with both ends in `T`. -/
def ReachIn (T : Finset (ArrVertex n k)) : ArrVertex n k → ArrVertex n k → Prop :=
  Relation.ReflTransGen (Step T)

lemma ReachIn.single {T : Finset (ArrVertex n k)} {a b : ArrVertex n k}
    (ha : a ∈ T) (hb : b ∈ T) (h : arr_adjacent a b) : ReachIn T a b :=
  Relation.ReflTransGen.single ⟨ha, hb, h⟩

lemma ReachIn.symm {T : Finset (ArrVertex n k)} {a b : ArrVertex n k}
    (h : ReachIn T a b) : ReachIn T b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨hb, hc, hadj⟩ := hbc
    exact Relation.ReflTransGen.head ⟨hc, hb, adj_symm hadj⟩ ih

/-! ## The fully differing vertices are connected -/

/-- `x` differs from `v` at every position. -/
def Full (v x : ArrVertex n k) : Prop := ∀ p, x.val p ≠ v.val p

lemma full_setPos {v x : ArrVertex n k} (hx : Full v x) {i : Fin k} {s : Fin n}
    (hs : ∀ p, x.val p ≠ s) (hsv : s ≠ v.val i) : Full v (setPos x i s hs) := by
  intro p
  by_cases hp : p = i
  · subst hp
    rw [setPos_same]
    exact hsv
  · rw [setPos_other _ _ _ _ hp]
    exact hx p

/-- Any two fully differing vertices are joined inside any set containing all
    fully differing vertices. -/
theorem full_reach (hkn : k < n) (v : ArrVertex n k)
    (T : Finset (ArrVertex n k)) (hT : ∀ z, Full v z → z ∈ T)
    (x y : ArrVertex n k) (hx : Full v x) (hy : Full v y) :
    ReachIn T x y := by
  -- induction on the number of positions where `x` and `y` disagree
  induction hd : (diff y x).card using Nat.strong_induction_on
    generalizing x with
  | _ d ih =>
    by_cases h0 : d = 0
    · have : x = y := eq_of_card_diff_zero (by omega)
      subst this
      exact Relation.ReflTransGen.refl
    obtain ⟨i, hi⟩ : (diff y x).Nonempty := Finset.card_pos.mp (by omega)
    rw [mem_diff] at hi
    -- It suffices to reach a full vertex that agrees at `i` and changes only
    -- disagreeing positions.
    suffices H : ∃ x' : ArrVertex n k, Full v x' ∧ ReachIn T x x' ∧
        x'.val i = y.val i ∧
        (∀ p, x.val p = y.val p → x'.val p = y.val p) by
      obtain ⟨x', hx', hr, hxi, hkeep⟩ := H
      have hlt : (diff y x').card < d := by
        rw [← hd]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨i, mem_diff.mpr hi, by simp [mem_diff, hxi]⟩
        · intro p hp
          rw [mem_diff] at hp ⊢
          exact fun hxp => hp (hkeep p hxp)
      exact hr.trans (ih _ hlt x' hx' rfl)
    by_cases hc : ∀ p, x.val p ≠ y.val i
    · -- the wanted symbol is free: one move
      have hf : Full v (setPos x i (y.val i) hc) := full_setPos hx hc (hy i)
      refine ⟨_, hf, ?_, setPos_same _ _ _ _, ?_⟩
      · exact ReachIn.single (hT _ hx) (hT _ hf) (adj_setPos _ _ _ _)
      · intro p hp
        have hpi : p ≠ i := fun h => hi (h ▸ hp)
        rw [setPos_other _ _ _ _ hpi]
        exact hp
    · -- the wanted symbol is held by another position `j`
      push Not at hc
      obtain ⟨j, hj⟩ := hc
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      have hij : i ≠ j := Ne.symm hji
      have hjy : x.val j ≠ y.val j := by
        rw [hj]
        exact fun h => hij (y.property h)
      have hkeep_ne : ∀ p, x.val p = y.val p → p ≠ i ∧ p ≠ j := fun p hp =>
        ⟨fun h => hi (h ▸ hp), fun h => hjy (h ▸ hp)⟩
      obtain ⟨s, hs⟩ := exists_spare hkn x
      by_cases hsv : s ≠ v.val j
      · -- move `j` to the spare, then `i` to the wanted symbol
        have hf1 : Full v (setPos x j s hs) := full_setPos hx hs hsv
        have hfree : ∀ p, (setPos x j s hs).val p ≠ y.val i := by
          intro p
          by_cases hp : p = j
          · subst hp
            rw [setPos_same, ← hj]
            exact (hs p).symm
          · rw [setPos_other _ _ _ _ hp, ← hj]
            exact fun h => hp (x.property h)
        have hf2 : Full v (setPos (setPos x j s hs) i (y.val i) hfree) :=
          full_setPos hf1 hfree (hy i)
        refine ⟨_, hf2, ?_, setPos_same _ _ _ _, ?_⟩
        · exact (ReachIn.single (hT _ hx) (hT _ hf1) (adj_setPos _ _ _ _)).trans
            (ReachIn.single (hT _ hf1) (hT _ hf2) (adj_setPos _ _ _ _))
        · intro p hp
          obtain ⟨hpi, hpj⟩ := hkeep_ne p hp
          rw [setPos_other _ _ _ _ hpi, setPos_other _ _ _ _ hpj]
          exact hp
      · -- the only spare found is `v j`: park `i` there first
        push Not at hsv
        have hsvi : s ≠ v.val i := by
          rw [hsv]
          exact fun h => hji (v.property h)
        have hf1 : Full v (setPos x i s hs) := full_setPos hx hs hsvi
        -- now `x i` is free
        have hfree1 : ∀ p, (setPos x i s hs).val p ≠ x.val i := by
          intro p
          by_cases hp : p = i
          · subst hp
            rw [setPos_same]
            exact (hs p).symm
          · rw [setPos_other _ _ _ _ hp]
            exact fun h => hp (x.property h)
        have hxiv : x.val i ≠ v.val j := by
          rw [← hsv]
          exact hs i
        have hf2 : Full v (setPos (setPos x i s hs) j (x.val i) hfree1) :=
          full_setPos hf1 hfree1 hxiv
        -- now the wanted symbol is free
        have hfree2 : ∀ p,
            (setPos (setPos x i s hs) j (x.val i) hfree1).val p ≠ y.val i := by
          intro p
          by_cases hpj : p = j
          · subst hpj
            rw [setPos_same]
            exact hi
          rw [setPos_other _ _ _ _ hpj]
          by_cases hpi : p = i
          · subst hpi
            rw [setPos_same, ← hj]
            exact (hs j).symm
          · rw [setPos_other _ _ _ _ hpi, ← hj]
            exact fun h => hpj (x.property h)
        have hf3 : Full v
            (setPos (setPos (setPos x i s hs) j (x.val i) hfree1) i
              (y.val i) hfree2) :=
          full_setPos hf2 hfree2 (hy i)
        refine ⟨_, hf3, ?_, setPos_same _ _ _ _, ?_⟩
        · exact ((ReachIn.single (hT _ hx) (hT _ hf1) (adj_setPos _ _ _ _)).trans
            (ReachIn.single (hT _ hf1) (hT _ hf2) (adj_setPos _ _ _ _))).trans
            (ReachIn.single (hT _ hf2) (hT _ hf3) (adj_setPos _ _ _ _))
        · intro p hp
          obtain ⟨hpi, hpj⟩ := hkeep_ne p hp
          rw [setPos_other _ _ _ _ hpi, setPos_other _ _ _ _ hpj,
            setPos_other _ _ _ _ hpi]
          exact hp

/-! ## The star cut -/

/-- The external boundary of `S`; its cardinality is `external_neighbors S`. -/
def boundary (S : Finset (ArrVertex n k)) : Finset (ArrVertex n k) :=
  Finset.univ.filter (fun w => w ∉ S ∧ ∃ u ∈ S, arr_adjacent u w)

lemma card_boundary (S : Finset (ArrVertex n k)) :
    (boundary S).card = external_neighbors S := rfl

/-- Everything outside `S` and its boundary. -/
def far (S : Finset (ArrVertex n k)) : Finset (ArrVertex n k) :=
  Finset.univ \ (S ∪ boundary S)

lemma mem_far {S : Finset (ArrVertex n k)} {x : ArrVertex n k} :
    x ∈ far S ↔ x ∉ S ∧ ∀ u ∈ S, ¬ arr_adjacent u x := by
  simp only [far, boundary, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_filter, not_or, not_and, not_exists]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2 h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun _ => h2⟩

/-- `S` is a centre `v` together with some of its neighbours. -/
structure PartialStar (v : ArrVertex n k) (S : Finset (ArrVertex n k)) : Prop where
  center_mem : v ∈ S
  radius_one : ∀ u ∈ S, u = v ∨ arr_adjacent v u

variable {v : ArrVertex n k} {S : Finset (ArrVertex n k)}

lemma card_diff_le_one_of_mem (hS : PartialStar v S) {u : ArrVertex n k}
    (hu : u ∈ S) : (diff v u).card ≤ 1 := by
  rcases hS.radius_one u hu with rfl | h
  · rw [card_diff_self]
    omega
  · have := card_diff_le_of_adj v h
    rwa [card_diff_self] at this

/-- Every vertex differing from `v` in at least three positions is far. -/
lemma mem_far_of_three_le (hS : PartialStar v S) {x : ArrVertex n k}
    (hx : 3 ≤ (diff v x).card) : x ∈ far S := by
  rw [mem_far]
  constructor
  · intro hxS
    have := card_diff_le_one_of_mem hS hxS
    omega
  · intro u hu hadj
    have h1 := card_diff_le_one_of_mem hS hu
    have h2 := card_diff_le_of_adj v hadj
    omega

lemma card_diff_full {x : ArrVertex n k} (hx : Full v x) :
    (diff v x).card = k := by
  have : diff v x = Finset.univ := by
    ext p
    simpa [mem_diff] using hx p
  rw [this, Finset.card_univ, Fintype.card_fin]

lemma full_mem_far (hk : 3 ≤ k) (hS : PartialStar v S) {x : ArrVertex n k}
    (hx : Full v x) : x ∈ far S :=
  mem_far_of_three_le hS (by rw [card_diff_full hx]; exact hk)

/-- A far vertex differs from `v` in at least two positions. -/
lemma two_le_of_mem_far (hS : PartialStar v S) {x : ArrVertex n k}
    (hx : x ∈ far S) : 2 ≤ (diff v x).card := by
  rw [mem_far] at hx
  by_contra h
  have h01 : (diff v x).card = 0 ∨ (diff v x).card = 1 := by omega
  rcases h01 with h0 | h1
  · have := eq_of_card_diff_zero h0
    exact hx.1 (this ▸ hS.center_mem)
  · exact hx.2 v hS.center_mem (adj_of_card_diff_one h1)

/-- Every far vertex reaches a fully differing vertex without leaving the far
    set. -/
lemma reach_full (hkn : k < n) (hS : PartialStar v S)
    (x : ArrVertex n k) (hx : x ∈ far S) :
    ∃ z, Full v z ∧ ReachIn (far S) x z := by
  induction hd : k - (diff v x).card using Nat.strong_induction_on
    generalizing x with
  | _ d ih =>
    by_cases hfull : Full v x
    · exact ⟨x, hfull, Relation.ReflTransGen.refl⟩
    unfold Full at hfull
    push Not at hfull
    obtain ⟨l, hl⟩ := hfull
    obtain ⟨s, hs⟩ := exists_spare hkn x
    have hsv : s ≠ v.val l := by
      rw [← hl]
      exact (hs l).symm
    have hgrow : diff v (setPos x l s hs) = insert l (diff v x) := by
      ext p
      rw [Finset.mem_insert, mem_diff, mem_diff]
      by_cases hp : p = l
      · subst hp
        rw [setPos_same]
        simp [hsv]
      · rw [setPos_other _ _ _ _ hp]
        simp [hp]
    have hlnot : l ∉ diff v x := by simp [mem_diff, hl]
    have hcard : (diff v (setPos x l s hs)).card = (diff v x).card + 1 := by
      rw [hgrow, Finset.card_insert_of_notMem hlnot]
    have h2 := two_le_of_mem_far hS hx
    have hmem : setPos x l s hs ∈ far S := mem_far_of_three_le hS (by omega)
    have hle : (diff v (setPos x l s hs)).card ≤ k := by
      have := Finset.card_le_univ (diff v (setPos x l s hs))
      simpa using this
    obtain ⟨z, hz, hr⟩ :=
      ih (k - (diff v (setPos x l s hs)).card) (by omega) _ hmem rfl
    exact ⟨z, hz, (ReachIn.single hx hmem (adj_setPos _ _ _ _)).trans hr⟩

/-- The far set is connected. -/
theorem far_connected (hk : 3 ≤ k) (hkn : k < n) (hS : PartialStar v S) :
    ∀ x ∈ far S, ∀ y ∈ far S, ReachIn (far S) x y := by
  intro x hx y hy
  obtain ⟨a, ha, hxa⟩ := reach_full hkn hS x hx
  obtain ⟨b, hb, hyb⟩ := reach_full hkn hS y hy
  have hab := full_reach hkn v (far S)
    (fun _ hz => full_mem_far hk hS hz) a b ha hb
  exact (hxa.trans hab).trans hyb.symm

/-- The star is connected through its centre. -/
theorem star_connected (hS : PartialStar v S) :
    ∀ x ∈ S, ∀ y ∈ S, ReachIn S x y := by
  have hub : ∀ x ∈ S, ReachIn S v x := by
    intro x hx
    rcases hS.radius_one x hx with rfl | h
    · exact Relation.ReflTransGen.refl
    · exact ReachIn.single hS.center_mem hx h
  intro x hx y hy
  exact (hub x hx).symm.trans (hub y hy)

/-- The far set is at least as large as the star. -/
theorem card_star_le_card_far (hk : 3 ≤ k) (hS : PartialStar v S) :
    S.card ≤ (far S).card := by
  -- `z` is `v` with its positions cyclically shifted
  let z : Fin k → Fin n := fun p => v.val (finRotate k p)
  have hzv : ∀ p, z p ≠ v.val p := by
    intro p h
    have hfix : finRotate k p = p := v.property h
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [finRotate_apply] at hfix
    have : (1 : Fin (m + 2)) = 0 := by
      exact add_left_cancel (hfix.trans (add_zero p).symm)
    exact one_ne_zero this
  have hzinj : Function.Injective z := fun a b h =>
    (finRotate k).injective (v.property h)
  -- send `u` to the vertex using `z` wherever `u` agrees with `v`
  let g : Fin k → ArrVertex n k → Fin n := fun p u =>
    if u.val p = v.val p then z p else u.val p
  -- in a star vertex, a position that differs from `v` holds a spare symbol
  have hspare : ∀ u ∈ S, ∀ p, u.val p ≠ v.val p → ∀ q, u.val p ≠ v.val q := by
    intro u hu p hp q hq
    by_cases hqp : q = p
    · exact hp (hqp ▸ hq)
    have huq : u.val q = v.val q := by
      by_contra huq
      have hsub : ({p, q} : Finset (Fin k)) ⊆ diff v u := by
        intro r hr
        rw [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact mem_diff.mpr hp
        · exact mem_diff.mpr huq
      have h1 := Finset.card_le_card hsub
      have h2 := card_diff_le_one_of_mem hS hu
      rw [Finset.card_pair (Ne.symm hqp)] at h1
      omega
    exact hqp (u.property (huq.trans hq.symm))
  have hginj : ∀ u ∈ S, Function.Injective (fun p => g p u) := by
    intro u hu a b hab
    simp only [g] at hab
    split_ifs at hab with ha hb hb
    · exact hzinj hab
    · exact absurd hab.symm (hspare u hu b hb _)
    · exact absurd hab (hspare u hu a ha _)
    · exact u.property hab
  let f : ArrVertex n k → ArrVertex n k := fun u =>
    if h : Function.Injective (fun p => g p u) then (⟨fun p => g p u, h⟩ : ArrVertex n k) else v
  have hfval : ∀ u ∈ S, ∀ p, (f u).val p = g p u := by
    intro u hu p
    exact congrArg (fun x : ArrVertex n k => x.val p) (dite_eq_left (hginj u hu))
  apply Finset.card_le_card_of_injOn f
  · intro u hu
    apply full_mem_far hk hS
    intro p
    rw [hfval u hu]
    simp only [g]
    split_ifs with h
    · exact hzv p
    · exact h
  · intro a ha b hb hab
    have ha' : a ∈ S := ha
    have hb' : b ∈ S := hb
    apply Subtype.ext
    funext p
    have hp : g p a = g p b := by
      rw [← hfval a ha', ← hfval b hb', hab]
    simp only [g] at hp
    split_ifs at hp with h1 h2 h2
    · rw [h1, h2]
    · exact absurd hp.symm (hspare b hb' p h2 _)
    · exact absurd hp (hspare a ha' p h1 _)
    · exact hp

/-- **Star cut.** For `3 ≤ k < n` and a partial star `S`, removing the boundary
    of `S` leaves `S` and the far set: each is internally connected, no edge
    joins them, together with the boundary they cover every vertex, and the far
    set is at least as large as `S`. -/
theorem star_cut_two_components (hk : 3 ≤ k) (hkn : k < n)
    (hS : PartialStar v S) :
    (∀ x ∈ S, ∀ y ∈ S, ReachIn S x y) ∧
    (∀ x ∈ far S, ∀ y ∈ far S, ReachIn (far S) x y) ∧
    (∀ x ∈ S, ∀ y ∈ far S, ¬ arr_adjacent x y) ∧
    Disjoint S (far S) ∧
    S ∪ far S = Finset.univ \ boundary S ∧
    S.Nonempty ∧
    S.card ≤ (far S).card := by
  refine ⟨star_connected hS, far_connected hk hkn hS, ?_, ?_, ?_,
    ⟨v, hS.center_mem⟩, card_star_le_card_far hk hS⟩
  · intro x hx y hy
    exact (mem_far.mp hy).2 x hx
  · rw [Finset.disjoint_left]
    intro x hx hf
    exact (mem_far.mp hf).1 hx
  · ext x
    have hdis : x ∈ S → x ∉ boundary S := by
      intro h hb
      exact (Finset.mem_filter.mp hb).2.1 h
    simp only [far, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
      true_and, not_or]
    constructor
    · rintro (h | h)
      · exact hdis h
      · exact h.2
    · intro h
      by_cases hx : x ∈ S
      · exact Or.inl hx
      · exact Or.inr ⟨hx, h⟩

end Arrangement.StarCut
