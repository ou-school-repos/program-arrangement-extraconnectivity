import Arrangement.EdgeVertexStability
import Mathlib.Combinatorics.Hall.Basic

/-!
# Equality in the edge–vertex edit bound on `A(n,2)`

For `n ≥ 4` the edit bound `edit_bound_psi` is attained exactly by the sets in
one line, the opposite pairs `{(a,b), (b,a)}`, and the whole graph.
-/

set_option autoImplicit false

namespace Arrangement.Incidence

open Arrangement Arrangement.ExtraConnectivity Finset

variable {n : ℕ}

/-- The words of `A(n,2)` with symbol `a` in position `i`. -/
private def row (i : Fin 2) (a : Fin n) : Finset (ArrVertex n 2) :=
  univ.filter (fun w => w.val i = a)

private lemma mem_row {i : Fin 2} {a : Fin n} {w : ArrVertex n 2} :
    w ∈ row i a ↔ w.val i = a := by
  simp [row]

/-- The cost `min (f - 1) (N - f)` of a line holding `f` words. -/
private def lineCost (n f : ℕ) : ℕ := min (f - 1) (n - 1 - f)

private lemma eq_of_two {i j : Fin 2} (hij : i ≠ j) {x y : ArrVertex n 2}
    (hi : x.val i = y.val i) (hj : x.val j = y.val j) : x = y := by
  apply Subtype.ext
  funext s
  have : s = i ∨ s = j := by omega
  rcases this with h | h <;> rw [h] <;> assumption

private lemma ne_coord {i j : Fin 2} (hij : i ≠ j) (x : ArrVertex n 2) :
    x.val i ≠ x.val j := fun h => hij (x.property h)

private lemma exists_word {i j : Fin 2} (hij : i ≠ j) {a b : Fin n} (hab : a ≠ b) :
    ∃ w : ArrVertex n 2, w.val i = a ∧ w.val j = b := by
  refine ⟨⟨fun s => if s = i then a else b, ?_⟩, by simp, by simp [Ne.symm hij]⟩
  intro s t h
  dsimp only at h
  split_ifs at h with hs ht ht
  · rw [hs, ht]
  · exact absurd h hab
  · exact absurd h.symm hab
  · omega

private lemma adjacent_iff (x y : ArrVertex n 2) :
    arr_adjacent x y ↔ x ≠ y ∧ ∃ i : Fin 2, x.val i = y.val i := by
  unfold arr_adjacent
  have hne : x = y ↔ x.val 0 = y.val 0 ∧ x.val 1 = y.val 1 :=
    ⟨fun h => by simp [h], fun h => eq_of_two (by decide) h.1 h.2⟩
  rw [Ne, hne, Fin.exists_fin_two, Finset.card_filter, Fin.sum_univ_two]
  by_cases h0 : x.val 0 = y.val 0 <;> by_cases h1 : x.val 1 = y.val 1 <;> simp [h0, h1]

private lemma root_fiber_eq_row {p q : Fin 2} (hpq : p ≠ q) (x : ArrVertex n 2) :
    root_fiber p (drop_pos x p) = row q (x.val q) := by
  ext w
  simp only [root_fiber, mem_filter, mem_univ, true_and, mem_row]
  constructor
  · intro h
    exact congrFun h ⟨q, Ne.symm hpq⟩
  · intro h
    funext ⟨s, hs⟩
    have : s = q := by omega
    simpa [drop_pos, this] using h

private lemma card_row (hn : 2 ≤ n) (i : Fin 2) (a : Fin n) : (row i a).card = n - 1 := by
  obtain ⟨p, hp⟩ : ∃ p : Fin 2, p ≠ i := exists_ne i
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨x, hx, -⟩ := exists_word (Ne.symm hp) (Ne.symm hb)
  have hinj : Function.Injective (drop_pos x p) := by
    intro s t _
    apply Subtype.ext
    have := s.property
    have := t.property
    omega
  rw [← hx, ← root_fiber_eq_row hp x, root_fiber_card_eq' p _ hinj hn]
  omega

/-- Sums over the lines of one direction, indexed by the symbol they fix. -/
private lemma sum_lines {p q : Fin 2} (hpq : p ≠ q) (S : Finset (ArrVertex n 2))
    (F : ℕ → ℕ) :
    ∑ r ∈ rootsAt S p, F (lineSize S p r) =
      ∑ a ∈ S.image (fun v => v.val q), F (S.filter (fun v => v.val q = a)).card := by
  have hroots : rootsAt S p =
      (S.image (fun v => v.val q)).image (fun a _ => a) := by
    rw [image_image]
    refine image_congr (fun v _ => ?_)
    funext ⟨s, hs⟩
    have : s = q := by omega
    simp [drop_pos, this]
  rw [hroots, sum_image]
  · refine sum_congr rfl (fun a ha => ?_)
    obtain ⟨v, -, rfl⟩ := mem_image.mp ha
    unfold lineSize
    refine congrArg (fun t => F (card t)) (filter_congr (fun w _ => ?_))
    constructor
    · intro h
      exact congrFun h ⟨q, Ne.symm hpq⟩
    · intro h
      funext ⟨s, hs⟩
      have : s = q := by omega
      simpa [drop_pos, this] using h
  · intro a _ b _ h
    exact congrFun h ⟨q, Ne.symm hpq⟩

/-- The sum of the line minima, split into the two directions. -/
private lemma sum_cost {i j : Fin 2} (hij : i ≠ j) (hn : 2 ≤ n)
    (S : Finset (ArrVertex n 2)) (F : ℕ → ℕ → ℕ) :
    ∑ p : Fin 2, ∑ r ∈ rootsAt S p, F (lineSize S p r) (n - 2 + 1 - lineSize S p r) =
      (∑ a ∈ S.image (fun v => v.val i),
        F (S.filter (fun v => v.val i = a)).card
          (n - 1 - (S.filter (fun v => v.val i = a)).card)) +
      ∑ b ∈ S.image (fun v => v.val j),
        F (S.filter (fun v => v.val j = b)).card
          (n - 1 - (S.filter (fun v => v.val j = b)).card) := by
  have hN : n - 2 + 1 = n - 1 := by omega
  have huniv : (univ : Finset (Fin 2)) = {j, i} := by
    ext s
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    omega
  rw [hN, huniv, sum_pair (Ne.symm hij),
    sum_lines (Ne.symm hij) S (fun f => F f (n - 1 - f)),
    sum_lines hij S (fun f => F f (n - 1 - f))]

/-- No exterior word is reached along both coordinates. -/
private def Closed (S : Finset (ArrVertex n 2)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ w : ArrVertex n 2, w.val 0 = u.val 0 → w.val 1 = v.val 1 → w ∈ S

private lemma mem_coord_boundary_two {S : Finset (ArrVertex n 2)} {p q : Fin 2}
    (hpq : p ≠ q) (w : ArrVertex n 2) :
    w ∈ coord_boundary S p ↔ w ∉ S ∧ ∃ v ∈ S, w.val q = v.val q := by
  simp only [coord_boundary, mem_filter, mem_univ, true_and]
  refine and_congr_right (fun _ => exists_congr (fun v => and_congr_right (fun _ => ?_)))
  constructor
  · intro h
    exact congrFun h ⟨q, Ne.symm hpq⟩
  · intro h
    funext ⟨s, hs⟩
    have : s = q := by omega
    simpa [drop_pos, this] using h

private lemma cross_collisions_eq_zero_iff (S : Finset (ArrVertex n 2)) :
    cross_collisions S = 0 ↔ Closed S := by
  have hmult : ∀ w, mult S w - 1 = 0 ↔
      ¬ (w ∈ coord_boundary S 0 ∧ w ∈ coord_boundary S 1) := by
    intro w
    unfold mult
    rw [card_filter, Fin.sum_univ_two]
    by_cases h0 : w ∈ coord_boundary S 0 <;> by_cases h1 : w ∈ coord_boundary S 1 <;>
      simp [h0, h1]
  rw [cross_collisions_eq_sum, sum_eq_zero_iff]
  simp only [mem_univ, true_implies, hmult,
    mem_coord_boundary_two (show (0 : Fin 2) ≠ 1 by decide),
    mem_coord_boundary_two (show (1 : Fin 2) ≠ 0 by decide)]
  constructor
  · intro h u hu v hv w h0 h1
    by_contra hw
    exact h w ⟨⟨hw, v, hv, h1⟩, hw, u, hu, h0⟩
  · rintro h w ⟨⟨hw, v, hv, h1⟩, -, u, hu, h0⟩
    exact hw (h u hu v hv w h0 h1)

private lemma Closed.mem {S : Finset (ArrVertex n 2)} (hS : Closed S) {i j : Fin 2}
    (hij : i ≠ j) {u v w : ArrVertex n 2} (hu : u ∈ S) (hv : v ∈ S)
    (hi : w.val i = u.val i) (hj : w.val j = v.val j) : w ∈ S := by
  have : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hS u hu v hv w hi hj
  · exact hS v hv u hu w hj hi

/-- A line of a closed set holds one word for each other symbol. -/
private lemma Closed.card_line {S : Finset (ArrVertex n 2)} (hS : Closed S) {i j : Fin 2}
    (hij : i ≠ j) {b : Fin n} (hb : b ∈ S.image (fun v => v.val j)) :
    (S.filter (fun v => v.val j = b)).card =
      ((S.image (fun v => v.val i)).erase b).card := by
  obtain ⟨v, hv, hvb⟩ := mem_image.mp hb
  refine card_bij (fun w _ => w.val i) (fun w hw => ?_) (fun x hx y hy h => ?_)
    (fun a ha => ?_)
  · obtain ⟨hwS, hwb⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨hwb ▸ ne_coord hij w, mem_image_of_mem _ hwS⟩
  · exact eq_of_two hij h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  · obtain ⟨hab, ha⟩ := mem_erase.mp ha
    obtain ⟨u, hu, hua⟩ := mem_image.mp ha
    obtain ⟨w, hwa, hwb⟩ := exists_word hij hab
    exact ⟨w, mem_filter.mpr ⟨hS.mem hij hu hv (hwa.trans hua.symm) (hwb.trans hvb.symm),
      hwb⟩, hwa⟩

/-- With at least two rows and no more rows than columns, the row costs alone
pay for an admissible approximation. -/
private lemma exists_row_edit {S : Finset (ArrVertex n 2)} (hn : 2 ≤ n) (hS : Closed S)
    {i j : Fin 2} (hij : i ≠ j) (h2 : 2 ≤ (S.image (fun v => v.val i)).card)
    (hle : (S.image (fun v => v.val i)).card ≤ (S.image (fun v => v.val j)).card) :
    ∃ T I : Finset (ArrVertex n 2),
      (∀ x ∈ T, ∃ p : Fin 2, root_fiber p (drop_pos x p) ⊆ T) ∧
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ arr_adjacent x y) ∧
      (symmDiff S (T ∪ I)).card ≤ ∑ a ∈ S.image (fun v => v.val i),
        lineCost n (S.filter (fun v => v.val i = a)).card := by
  classical
  set R := S.image (fun v => v.val i) with hR
  set C := S.image (fun v => v.val j) with hC
  set f : Fin n → ℕ := fun a => (S.filter (fun v => v.val i = a)).card with hf
  set H := R.filter (fun a => n < 2 * f a) with hH
  set l := R.filter (fun a => ¬ n < 2 * f a) with hl
  -- Distinct columns for the light rows.
  obtain ⟨φ, hφinj, hφ⟩ : ∃ φ : l → Fin n, Function.Injective φ ∧
      ∀ a : l, φ a ∈ C.erase a.1 := by
    refine (all_card_le_biUnion_card_iff_exists_injective
      (fun a : l => C.erase a.1)).mp (fun s => ?_)
    rcases lt_trichotomy s.card 1 with h | h | h
    · omega
    · obtain ⟨a, rfl⟩ := card_eq_one.mp h
      rw [singleton_biUnion, card_singleton]
      have := pred_card_le_card_erase (a := a.1) (s := C)
      omega
    · have hC' : C ⊆ s.biUnion (fun a : l => C.erase a.1) := by
        intro c hc
        obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h
        rw [mem_biUnion]
        by_cases hca : c = a.1
        · exact ⟨b, hb, mem_erase.mpr ⟨fun hcb => hab (Subtype.ext (hca.symm.trans hcb)), hc⟩⟩
        · exact ⟨a, ha, mem_erase.mpr ⟨hca, hc⟩⟩
      have hs : s.card ≤ l.card := (card_le_univ s).trans_eq (Fintype.card_coe l)
      have hlR : l.card ≤ R.card := card_filter_le _ _
      exact hs.trans (hlR.trans (hle.trans (card_le_card hC')))
  have hword : ∀ a : l, ∃ w ∈ S, w.val i = a.1 ∧ w.val j = φ a := by
    intro a
    obtain ⟨hne, hc⟩ := mem_erase.mp (hφ a)
    obtain ⟨u, hu, hua⟩ := mem_image.mp (mem_filter.mp a.2).1
    obtain ⟨v, hv, hvc⟩ := mem_image.mp hc
    obtain ⟨w, hwa, hwc⟩ := exists_word hij (Ne.symm hne)
    exact ⟨w, hS.mem hij hu hv (hwa.trans hua.symm) (hwc.trans hvc.symm), hwa, hwc⟩
  choose rep hrepS hrepi hrepj using hword
  set T := H.biUnion (row i) with hT
  set I := univ.image rep with hI
  refine ⟨T, I, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
    obtain ⟨p, hp⟩ : ∃ p : Fin 2, p ≠ i := exists_ne i
    refine ⟨p, ?_⟩
    rw [root_fiber_eq_row hp x, mem_row.mp hxa]
    exact subset_biUnion_of_mem (row i) ha
  · intro x hx y hy hxy hadj
    obtain ⟨a, -, rfl⟩ := mem_image.mp hx
    obtain ⟨b, -, rfl⟩ := mem_image.mp hy
    have hab : a ≠ b := fun h => hxy (h ▸ rfl)
    obtain ⟨-, s, hs⟩ := (adjacent_iff _ _).mp hadj
    have : s = i ∨ s = j := by omega
    rcases this with h | h <;> rw [h] at hs
    · rw [hrepi, hrepi] at hs
      exact hab (Subtype.ext hs)
    · rw [hrepj, hrepj] at hs
      exact hab (hφinj hs)
  · let E : Fin n → Finset (ArrVertex n 2) := fun a =>
      if h : a ∈ l then S.filter (fun v => v.val i = a) \ {rep ⟨a, h⟩}
      else row i a \ S
    have hcover : symmDiff S (T ∪ I) ⊆ R.biUnion E := by
      intro x hx
      rw [mem_biUnion]
      rcases mem_symmDiff.mp hx with ⟨hxS, hxout⟩ | ⟨hxin, hxS⟩
      · rw [mem_union, not_or] at hxout
        have hxR : x.val i ∈ R := mem_image_of_mem _ hxS
        have hxl : x.val i ∈ l := by
          refine mem_filter.mpr ⟨hxR, fun h => hxout.1 ?_⟩
          exact mem_biUnion.mpr ⟨_, mem_filter.mpr ⟨hxR, h⟩, mem_row.mpr rfl⟩
        refine ⟨_, hxR, ?_⟩
        simp only [E, dite_eq_left hxl, mem_sdiff, mem_filter, mem_singleton]
        exact ⟨⟨hxS, trivial⟩, fun h => hxout.2 (h ▸ mem_image_of_mem _ (mem_univ _))⟩
      · rcases mem_union.mp hxin with hxT | hxI
        · obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hxT
          have hal : a ∉ l := fun h => (mem_filter.mp h).2 (mem_filter.mp ha).2
          refine ⟨a, (mem_filter.mp ha).1, ?_⟩
          simp only [E, dite_eq_right hal, mem_sdiff]
          exact ⟨hxa, hxS⟩
        · obtain ⟨a, -, rfl⟩ := mem_image.mp hxI
          exact absurd (hrepS a) hxS
    refine (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum (fun a ha => ?_)))
    have hsub : S.filter (fun v => v.val i = a) ⊆ row i a :=
      fun v hv => mem_row.mpr (mem_filter.mp hv).2
    have hfN : f a ≤ n - 1 := (card_le_card hsub).trans_eq (card_row hn i a)
    change (E a).card ≤ lineCost n (f a)
    unfold lineCost
    by_cases h : a ∈ l
    · have hlight : ¬ n < 2 * f a := (mem_filter.mp h).2
      have hmem : rep ⟨a, h⟩ ∈ S.filter (fun v => v.val i = a) :=
        mem_filter.mpr ⟨hrepS _, hrepi _⟩
      simp only [E, dite_eq_left h]
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hmem), card_singleton]
      change f a - 1 ≤ _
      omega
    · have hheavy : n < 2 * f a := by
        by_contra hc
        exact h (mem_filter.mpr ⟨ha, hc⟩)
      simp only [E, dite_eq_right h]
      have hrow : row i a \ S = row i a \ S.filter (fun v => v.val i = a) := by
        ext w
        simp only [mem_sdiff, mem_row, mem_filter]
        tauto
      rw [hrow, card_sdiff_of_subset hsub, card_row hn]
      change n - 1 - f a ≤ _
      omega

/-- A set inside one line cannot be approximated with fewer than
`min (f - 1) (N - f)` edits. -/
private lemma line_edit_lower {S T I : Finset (ArrVertex n 2)} (hn : 2 ≤ n)
    {i : Fin 2} {a : Fin n} (hS : S ⊆ row i a)
    (hT : ∀ x ∈ T, ∃ p : Fin 2, root_fiber p (drop_pos x p) ⊆ T)
    (hI : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ arr_adjacent x y) :
    lineCost n S.card ≤ (symmDiff S (T ∪ I)).card := by
  classical
  unfold lineCost
  have hf : S.card ≤ n - 1 := (card_le_card hS).trans_eq (card_row hn i a)
  by_cases hfull : row i a ⊆ T
  · have : row i a \ S ⊆ symmDiff S (T ∪ I) := by
      intro x hx
      obtain ⟨hxr, hxS⟩ := mem_sdiff.mp hx
      exact mem_symmDiff.mpr (Or.inr ⟨mem_union_left _ (hfull hxr), hxS⟩)
    have h := card_le_card this
    rw [card_sdiff_of_subset hS, card_row hn] at h
    omega
  rcases T.eq_empty_or_nonempty with hTe | ⟨x, hx⟩
  · have h1 : (S ∩ I).card ≤ 1 := by
      refine card_le_one.mpr (fun u hu v hv => ?_)
      by_contra huv
      obtain ⟨huS, huI⟩ := mem_inter.mp hu
      obtain ⟨hvS, hvI⟩ := mem_inter.mp hv
      exact hI u huI v hvI huv ((adjacent_iff u v).mpr
        ⟨huv, i, (mem_row.mp (hS huS)).trans (mem_row.mp (hS hvS)).symm⟩)
    have h2 : S \ I ⊆ symmDiff S (T ∪ I) := by
      intro y hy
      obtain ⟨hyS, hyI⟩ := mem_sdiff.mp hy
      exact mem_symmDiff.mpr (Or.inl ⟨hyS, by simpa [hTe] using hyI⟩)
    have h3 := card_le_card h2
    have h4 := card_sdiff_add_card_inter S I
    omega
  · obtain ⟨p, hp⟩ := hT x hx
    obtain ⟨q, hq⟩ : ∃ q : Fin 2, q ≠ p := exists_ne p
    rw [root_fiber_eq_row (Ne.symm hq) x] at hp
    set b := x.val q
    have hmeet : (row q b ∩ row i a).card ≤ 1 := by
      refine card_le_one.mpr (fun u hu v hv => ?_)
      obtain ⟨huq, hui⟩ := mem_inter.mp hu
      obtain ⟨hvq, hvi⟩ := mem_inter.mp hv
      have hqi : q ≠ i := by
        intro h
        rw [h] at huq hp
        rw [mem_row] at huq hui
        rw [show b = a from huq.symm.trans hui] at hp
        exact hfull hp
      exact eq_of_two hqi ((mem_row.mp huq).trans (mem_row.mp hvq).symm)
        ((mem_row.mp hui).trans (mem_row.mp hvi).symm)
    have h2 : row q b \ row i a ⊆ symmDiff S (T ∪ I) := by
      intro y hy
      obtain ⟨hyq, hyi⟩ := mem_sdiff.mp hy
      exact mem_symmDiff.mpr (Or.inr ⟨mem_union_left _ (hp hyq), fun h => hyi (hS h)⟩)
    have h3 := card_le_card h2
    have h4 := card_sdiff_add_card_inter (row q b) (row i a)
    rw [card_row hn] at h4
    omega

/-- The sum of the line minima of a set inside one line. -/
private lemma line_sum {S : Finset (ArrVertex n 2)} {i j : Fin 2} (hij : i ≠ j)
    {a : Fin n} (hS : S ⊆ row i a) (F : ℕ → ℕ) (hF : F 1 = 0) (hF0 : F 0 = 0) :
    (∑ b ∈ S.image (fun v => v.val i), F (S.filter (fun v => v.val i = b)).card) +
      ∑ b ∈ S.image (fun v => v.val j), F (S.filter (fun v => v.val j = b)).card =
      F S.card := by
  have hcross : ∑ b ∈ S.image (fun v => v.val j),
      F (S.filter (fun v => v.val j = b)).card = 0 := by
    refine sum_eq_zero (fun b hb => ?_)
    obtain ⟨v, hv, hvb⟩ := mem_image.mp hb
    have : S.filter (fun w => w.val j = b) = {v} := by
      ext w
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hw, hwb⟩
        exact eq_of_two hij ((mem_row.mp (hS hw)).trans (mem_row.mp (hS hv)).symm)
          (hwb.trans hvb.symm)
      · rintro rfl
        exact ⟨hv, hvb⟩
    rw [this, card_singleton, hF]
  rw [hcross, add_zero]
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h, hF0]
  have himg : S.image (fun v => v.val i) = {a} := by
    rw [image_congr (g := fun _ => a) (fun v hv => mem_row.mp (hS hv)), image_const h]
  rw [himg, sum_singleton, filter_true_of_mem (fun v hv => mem_row.mp (hS hv))]

/-- The sets attaining the edit bound, in terms of `X` and the line minima. -/
private lemma equality_core (hn : 4 ≤ n) (S : Finset (ArrVertex n 2)) :
    (Closed S ∧ ∀ T I : Finset (ArrVertex n 2),
      (∀ x ∈ T, ∃ p : Fin 2, root_fiber p (drop_pos x p) ⊆ T) →
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ arr_adjacent x y) →
      ∑ p : Fin 2, ∑ r ∈ rootsAt S p,
          min (lineSize S p r - 1) (n - 2 + 1 - lineSize S p r) ≤
        (symmDiff S (T ∪ I)).card) ↔
    (∃ i a, S ⊆ row i a) ∨
      (∃ x y : ArrVertex n 2, x.val 0 = y.val 1 ∧ x.val 1 = y.val 0 ∧ S = {x, y}) ∨
      S = univ := by
  classical
  have hn2 : 2 ≤ n := by omega
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  constructor
  · rintro ⟨hS, hmin⟩
    obtain ⟨i, j, hij, hle⟩ : ∃ i j : Fin 2, i ≠ j ∧
        (S.image (fun v => v.val i)).card ≤ (S.image (fun v => v.val j)).card := by
      rcases le_total (S.image (fun v => v.val 0)).card (S.image (fun v => v.val 1)).card
        with h | h
      · exact ⟨0, 1, h01, h⟩
      · exact ⟨1, 0, h01.symm, h⟩
    set R := S.image (fun v => v.val i) with hR
    set C := S.image (fun v => v.val j) with hC
    by_cases h2 : R.card ≤ 1
    · left
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      obtain ⟨a, ha⟩ := card_le_one_iff_subset_singleton.mp h2
      exact ⟨i, a, fun v hv => mem_row.mpr (mem_singleton.mp (ha (mem_image_of_mem _ hv)))⟩
    right
    obtain ⟨T, I, hT, hI, hd⟩ := exists_row_edit hn2 hS hij (by rw [← hR]; omega) hle
    have hL := hmin T I hT hI
    rw [sum_cost hij hn2 S (fun f g => min (f - 1) g)] at hL
    simp only [lineCost] at hd
    have hcol : ∑ b ∈ C, min ((S.filter (fun v => v.val j = b)).card - 1)
        (n - 1 - (S.filter (fun v => v.val j = b)).card) = 0 := by
      simp only [← hR, ← hC] at hL hd
      omega
    have hsize : ∀ b ∈ C, (R.erase b).card = 1 ∨ (R.erase b).card = n - 1 := by
      intro b hb
      have h0 := sum_eq_zero_iff.mp hcol b hb
      rw [hS.card_line hij hb] at h0
      obtain ⟨v, hv, hvb⟩ := mem_image.mp hb
      have hpos : 0 < (R.erase b).card := by
        obtain ⟨x, hx, hxb⟩ := exists_mem_ne (show 1 < R.card by omega) b
        exact card_pos.mpr ⟨x, mem_erase.mpr ⟨hxb, hx⟩⟩
      have hle' : (R.erase b).card ≤ n - 1 := by
        have : R.erase b ⊆ univ.erase b := erase_subset_erase _ (subset_univ _)
        have h := card_le_card this
        rwa [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin] at h
      rw [← hR] at h0
      omega
    have hCne : C.Nonempty := card_pos.mp (by omega)
    by_cases hR2 : R.card = 2
    · left
      have hCR : C ⊆ R := by
        intro b hb
        by_contra hbR
        have h := hsize b hb
        rw [erase_eq_of_notMem hbR] at h
        omega
      have hCeq : C = R := eq_of_subset_of_card_le hCR (by omega)
      obtain ⟨a, b, hab, hRab⟩ := card_eq_two.mp hR2
      obtain ⟨x, hxi, hxj⟩ := exists_word h01 hab
      obtain ⟨y, hyi, hyj⟩ := exists_word h01 (Ne.symm hab)
      refine ⟨x, y, hxi.trans hyj.symm, hxj.trans hyi.symm, ?_⟩
      have hword : ∀ w : ArrVertex n 2, w.val i ∈ R → w.val j ∈ R → w = x ∨ w = y := by
        intro w hwi hwj
        have hwne := ne_coord h01 w
        have hmem : w.val 0 ∈ R ∧ w.val 1 ∈ R := by
          have : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hwi, hwj⟩
          · exact ⟨hwj, hwi⟩
        rw [hRab] at hmem
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with ⟨h0 | h0, h1 | h1⟩
        · exact absurd (h0.trans h1.symm) hwne
        · exact Or.inl (eq_of_two h01 (h0.trans hxi.symm) (h1.trans hxj.symm))
        · exact Or.inr (eq_of_two h01 (h0.trans hyi.symm) (h1.trans hyj.symm))
        · exact absurd (h0.trans h1.symm) hwne
      have hin : ∀ w : ArrVertex n 2, w.val i ∈ R → w.val j ∈ R → w ∈ S := by
        intro w hwi hwj
        obtain ⟨u, hu, hui⟩ := mem_image.mp hwi
        obtain ⟨v, hv, hvj⟩ := mem_image.mp (hCeq ▸ hwj : w.val j ∈ C)
        exact hS.mem hij hu hv hui.symm hvj.symm
      have hsym : ∀ s : Fin 2, x.val s ∈ R ∧ y.val s ∈ R := by
        intro s
        have : s = 0 ∨ s = 1 := by omega
        rcases this with rfl | rfl <;> simp [hxi, hxj, hyi, hyj, hRab]
      ext w
      rw [mem_insert, mem_singleton]
      constructor
      · intro hw
        exact hword w (mem_image_of_mem _ hw) (hCeq ▸ mem_image_of_mem _ hw)
      · rintro (rfl | rfl)
        · exact hin _ (hsym i).1 (hsym j).1
        · exact hin _ (hsym i).2 (hsym j).2
    · right
      have hfull : ∀ b ∈ C, (R.erase b).card = n - 1 := by
        intro b hb
        have := pred_card_le_card_erase (a := b) (s := R)
        rcases hsize b hb with h | h <;> omega
      have hRn : R.card ≤ n := (card_le_univ R).trans_eq (Fintype.card_fin n)
      have hRall : R.card = n := by
        by_contra hne
        have hdisj : Disjoint C R := by
          refine disjoint_left.mpr (fun b hb hbR => ?_)
          have h := hfull b hb
          rw [card_erase_of_mem hbR] at h
          omega
        obtain ⟨b, hb⟩ := hCne
        have h := hfull b hb
        have := card_erase_le (a := b) (s := R)
        have hsum := card_union_of_disjoint hdisj
        have := (card_le_univ (C ∪ R)).trans_eq (Fintype.card_fin n)
        omega
      have hRu : R = univ := eq_univ_of_card R (by rw [hRall, Fintype.card_fin])
      have hCu : C = univ := by
        refine eq_univ_of_card C ?_
        have := (card_le_univ C).trans_eq (Fintype.card_fin n)
        rw [Fintype.card_fin]
        omega
      refine eq_univ_of_forall (fun w => ?_)
      obtain ⟨u, hu, hui⟩ := mem_image.mp (hRu ▸ mem_univ (w.val i) : w.val i ∈ R)
      obtain ⟨v, hv, hvj⟩ := mem_image.mp (hCu ▸ mem_univ (w.val j) : w.val j ∈ C)
      exact hS.mem hij hu hv hui.symm hvj.symm
  · rintro (⟨i, a, hsub⟩ | ⟨x, y, hxy, hyx, rfl⟩ | rfl)
    · obtain ⟨j, hj⟩ : ∃ j : Fin 2, j ≠ i := exists_ne i
      have hij : i ≠ j := Ne.symm hj
      refine ⟨fun u hu v hv w h0 h1 => ?_, fun T I hT hI => ?_⟩
      · have hui := mem_row.mp (hsub hu)
        have hvi := mem_row.mp (hsub hv)
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · have : w = v := eq_of_two h01 (h0.trans (hui.trans hvi.symm)) h1
          exact this ▸ hv
        · have : w = u := eq_of_two h01 h0 (h1.trans (hvi.trans hui.symm))
          exact this ▸ hu
      · have hsum := line_sum hij hsub (lineCost n) (by simp [lineCost]) (by simp [lineCost])
        simp only [lineCost] at hsum
        rw [sum_cost hij hn2 S (fun f g => min (f - 1) g), hsum]
        exact line_edit_lower hn2 hsub hT hI
    · have hne : x ≠ y := fun h => ne_coord h01 x (hxy.trans (h ▸ rfl))
      have hsingle : ∀ s : Fin 2, ∀ u ∈ ({x, y} : Finset (ArrVertex n 2)),
          ∀ v ∈ ({x, y} : Finset (ArrVertex n 2)), u.val s = v.val s → u = v := by
        intro s u hu v hv h
        have hx01 := ne_coord h01 x
        have : s = 0 ∨ s = 1 := by omega
        rw [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · rfl
        · rcases this with rfl | rfl
          · exact absurd (h.trans hyx.symm) hx01
          · exact absurd (h.trans hxy.symm).symm hx01
        · rcases this with rfl | rfl
          · exact absurd (h.symm.trans hyx.symm) hx01
          · exact absurd (h.symm.trans hxy.symm).symm hx01
        · rfl
      refine ⟨fun u hu v hv w h0 h1 => ?_, fun T I _ _ => ?_⟩
      · by_cases huv : u = v
        · have : w = u := eq_of_two h01 h0 (huv ▸ h1)
          exact this ▸ hu
        exfalso
        apply ne_coord h01 w
        rw [h0, h1]
        rw [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · exact hxy
        · exact hyx.symm
        · exact absurd rfl huv
      · rw [sum_cost h01 hn2 _ (fun f g => min (f - 1) g)]
        have hzero : ∀ s : Fin 2,
            ∑ b ∈ ({x, y} : Finset (ArrVertex n 2)).image (fun v => v.val s),
              min ((({x, y} : Finset (ArrVertex n 2)).filter (fun v => v.val s = b)).card - 1)
                (n - 1 - (({x, y} : Finset (ArrVertex n 2)).filter
                  (fun v => v.val s = b)).card) = 0 := by
          intro s
          refine sum_eq_zero (fun b _ => ?_)
          have : (({x, y} : Finset (ArrVertex n 2)).filter (fun v => v.val s = b)).card ≤ 1 := by
            refine card_le_one.mpr (fun u hu v hv => ?_)
            obtain ⟨huS, hub⟩ := mem_filter.mp hu
            obtain ⟨hvS, hvb⟩ := mem_filter.mp hv
            exact hsingle s u huS v hvS (hub.trans hvb.symm)
          omega
        rw [hzero 0, hzero 1]
        exact Nat.zero_le _
    · refine ⟨fun _ _ _ _ w _ _ => mem_univ w, fun T I _ _ => ?_⟩
      rw [sum_cost h01 hn2 _ (fun f g => min (f - 1) g)]
      have hfull : ∀ s : Fin 2, ∀ b : Fin n,
          ((univ : Finset (ArrVertex n 2)).filter (fun v => v.val s = b)).card = n - 1 :=
        fun s b => card_row hn2 s b
      simp [hfull]

/-- **Equality in the edit bound on `A(n,2)`.** For `n ≥ 4`, the edge boundary
is at most `|∂_V S| + ⌊N/2⌋ d + D_mid` for every admissible approximation (so
`edit_bound_psi` is attained) exactly when `S` lies in one line, is an opposite
pair, or is the whole graph. -/
theorem a2_edit_bound_equality (hn : 4 ≤ n) (S : Finset (ArrVertex n 2)) :
    (∀ T I : Finset (ArrVertex n 2),
      (∀ x ∈ T, ∃ p : Fin 2, root_fiber p (drop_pos x p) ⊆ T) →
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ arr_adjacent x y) →
      (edgeBoundary S).card ≤ external_neighbors S +
        (n - 2 + 1) / 2 * (symmDiff S (T ∪ I)).card + midlineDeficit S) ↔
    (∃ p r, S ⊆ root_fiber p r) ∨
      (∃ x y : ArrVertex n 2, x.val 0 = y.val 1 ∧ x.val 1 = y.val 0 ∧ S = {x, y}) ∨
      S = univ := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hline : (∃ p r, S ⊆ root_fiber p r) ↔ ∃ i a, S ⊆ row i a := by
    constructor
    · rintro ⟨p, r, h⟩
      obtain ⟨q, hq⟩ : ∃ q : Fin 2, q ≠ p := exists_ne p
      refine ⟨q, r ⟨q, hq⟩, fun v hv => mem_row.mpr ?_⟩
      exact congrFun (mem_filter.mp (h hv)).2 ⟨q, hq⟩
    · rintro ⟨i, a, h⟩
      obtain ⟨p, hp⟩ : ∃ p : Fin 2, p ≠ i := exists_ne i
      refine ⟨p, fun _ => a, fun v hv => mem_filter.mpr ⟨mem_univ _, funext fun s => ?_⟩⟩
      have : s.1 = i := by
        have := s.2
        omega
      simpa [drop_pos, this] using mem_row.mp (h hv)
  rw [hline, ← equality_core hn, ← cross_collisions_eq_zero_iff]
  have hid := psi_eq_midlineDeficit_add S hn2
  have hgap := card_edgeBoundary_eq S
  set N2 := (n - 2 + 1) / 2 with hN2
  set L := ∑ p : Fin 2, ∑ r ∈ rootsAt S p,
    min (lineSize S p r - 1) (n - 2 + 1 - lineSize S p r) with hL
  have hpos : 0 < N2 := by omega
  constructor
  · intro h
    -- The construction behind the bound uses at most `L` edits.
    obtain ⟨T, I, hT, hI, hd⟩ := edit_bound_psi S hn2
    rw [← hN2] at hd
    have hdL : N2 * (symmDiff S (T ∪ I)).card ≤ N2 * L := by omega
    have hX : cross_collisions S = 0 := by
      have := h T I hT hI
      omega
    refine ⟨hX, fun T' I' hT' hI' => Nat.le_of_mul_le_mul_left ?_ hpos⟩
    have := h T' I' hT' hI'
    omega
  · rintro ⟨hX, h⟩ T I hT hI
    have := Nat.mul_le_mul_left N2 (h T I hT hI)
    omega

/-- **Equality without the midpoint penalty.** The bound
`|∂_E S| ≤ |∂_V S| + ⌊N/2⌋ d` additionally needs `D_mid(S) = 0`. -/
theorem a2_edit_bound_equality_sharp (hn : 4 ≤ n) (S : Finset (ArrVertex n 2)) :
    (∀ T I : Finset (ArrVertex n 2),
      (∀ x ∈ T, ∃ p : Fin 2, root_fiber p (drop_pos x p) ⊆ T) →
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ arr_adjacent x y) →
      (edgeBoundary S).card ≤ external_neighbors S +
        (n - 2 + 1) / 2 * (symmDiff S (T ∪ I)).card) ↔
    ((∃ p r, S ⊆ root_fiber p r) ∨
      (∃ x y : ArrVertex n 2, x.val 0 = y.val 1 ∧ x.val 1 = y.val 0 ∧ S = {x, y}) ∨
      S = univ) ∧ midlineDeficit S = 0 := by
  classical
  have hn2 : 2 ≤ n := by omega
  rw [← a2_edit_bound_equality hn]
  constructor
  · intro h
    refine ⟨fun T I hT hI => (h T I hT hI).trans (Nat.le_add_right _ _), ?_⟩
    obtain ⟨T, I, hT, hI, hd⟩ := edit_bound_psi S hn2
    have := h T I hT hI
    have := card_edgeBoundary_eq S
    omega
  · rintro ⟨h, hD⟩ T I hT hI
    simpa [hD] using h T I hT hI

/-- Within one line, `D_mid` vanishes exactly for the empty set, a single word,
the full line, and the two midpoint sizes. -/
theorem a2_line_midlineDeficit_eq_zero_iff (hn : 4 ≤ n) {S : Finset (ArrVertex n 2)}
    {p : Fin 2} {r : {x : Fin 2 // x ≠ p} → Fin n} (hS : S ⊆ root_fiber p r) :
    midlineDeficit S = 0 ↔
      S.card = 0 ∨ S.card = 1 ∨ S.card = n / 2 ∨ S.card = (n - 1) / 2 + 1 ∨
        S.card = n - 1 := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, i ≠ p := exists_ne p
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, j ≠ i := exists_ne i
  have hsub : S ⊆ row i (r ⟨i, hi⟩) := fun v hv =>
    mem_row.mpr (congrFun (mem_filter.mp (hS hv)).2 ⟨i, hi⟩)
  have hf : S.card ≤ n - 1 := (card_le_card hsub).trans_eq (card_row hn2 i _)
  set F : ℕ → ℕ := fun f =>
    (f - 1) * (n - 2 + 1 - f) - (n - 2 + 1) / 2 * min (f - 1) (n - 2 + 1 - f) with hF
  have hN : n - 2 + 1 = n - 1 := by omega
  have hsum := line_sum (Ne.symm hj) hsub F (by simp [hF]) (by simp [hF])
  have hD : midlineDeficit S = F S.card := by
    unfold midlineDeficit
    rw [sum_cost (Ne.symm hj) hn2 S
      (fun f g => (f - 1) * g - (n - 2 + 1) / 2 * min (f - 1) g), ← hsum]
    simp only [hF, hN]
  rw [hD]
  simp only [hF, hN]
  set f := S.card
  rw [Nat.sub_eq_zero_iff_le]
  rcases le_total (f - 1) (n - 1 - f) with h | h
  · rw [min_eq_left h, Nat.mul_comm ((n - 1) / 2)]
    constructor
    · intro hle
      rcases Nat.eq_zero_or_pos (f - 1) with h0 | h0
      · omega
      · have := Nat.le_of_mul_le_mul_left hle h0
        omega
    · intro hcase
      rcases Nat.eq_zero_or_pos (f - 1) with h0 | h0
      · simp [h0]
      · exact Nat.mul_le_mul_left _ (by omega)
  · rw [min_eq_right h]
    constructor
    · intro hle
      rcases Nat.eq_zero_or_pos (n - 1 - f) with h0 | h0
      · omega
      · have := Nat.le_of_mul_le_mul_right hle h0
        omega
    · intro hcase
      rcases Nat.eq_zero_or_pos (n - 1 - f) with h0 | h0
      · simp [h0]
      · exact Nat.mul_le_mul_right _ (by omega)

end Arrangement.Incidence
