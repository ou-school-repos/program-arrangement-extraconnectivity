/-
  FullStarBoundary.lean
  =====================
  The full-star set and its cardinality.  The boundary count is developed on
  top of these definitions.
-/

import Arrangement.ExtraConnectivity
import Mathlib.Data.Finset.Prod

set_option autoImplicit false

namespace Arrangement.FullStar

open Arrangement.StarCut

variable {n k : ℕ}

/-- The full radius-one star around `v`. -/
def fullStar (v : ArrVertex n k) : Finset (ArrVertex n k) :=
  insert v (Finset.univ.filter (fun x => arr_adjacent v x))

lemma mem_fullStar {v x : ArrVertex n k} :
    x ∈ fullStar v ↔ x = v ∨ arr_adjacent v x := by
  simp [fullStar]

lemma fullStar_partialStar (v : ArrVertex n k) : PartialStar v (fullStar v) := by
  constructor
  · simp [fullStar]
  · intro x hx
    rwa [mem_fullStar] at hx

/-- Symbols not used by the base vertex. -/
def spareSet (v : ArrVertex n k) : Finset (Fin n) :=
  Finset.univ \ Finset.univ.image v.val

lemma card_image (v : ArrVertex n k) :
    (Finset.univ.image v.val).card = k := by
  rw [Finset.card_image_of_injective _ v.property]
  simp

lemma card_spareSet (v : ArrVertex n k) : (spareSet v).card = n - k := by
  rw [spareSet, Finset.card_sdiff_of_subset (by simp), card_image]
  simp

lemma mem_spareSet {v : ArrVertex n k} {s : Fin n} :
    s ∈ spareSet v ↔ ∀ p : Fin k, v.val p ≠ s := by
  simp [spareSet, Finset.mem_image, eq_comm]

/-- The vertex obtained by replacing position `p` of `v` by a spare symbol. -/
def replace (v : ArrVertex n k) (p : Fin k) (s : Fin n)
    (hs : s ∈ spareSet v) : ArrVertex n k :=
  setPos v p s (fun q => (mem_spareSet.mp hs) q)

lemma replace_same (v : ArrVertex n k) (p : Fin k) (s : Fin n)
    (hs : s ∈ spareSet v) : (replace v p s hs).val p = s :=
  setPos_same v p s _

lemma replace_other (v : ArrVertex n k) (p : Fin k) (s : Fin n)
    (hs : s ∈ spareSet v) {q : Fin k} (hp : q ≠ p) :
    (replace v p s hs).val q = v.val q :=
  setPos_other v p s _ hp

lemma adj_replace (v : ArrVertex n k) (p : Fin k) (s : Fin n)
    (hs : s ∈ spareSet v) : arr_adjacent v (replace v p s hs) :=
  adj_setPos v p s _

lemma not_adj_self (v : ArrVertex n k) : ¬ arr_adjacent v v := by
  unfold arr_adjacent
  simp

lemma exists_unique_diff_of_adj {v x : ArrVertex n k} (h : arr_adjacent v x) :
    ∃ p : Fin k, v.val p ≠ x.val p ∧ ∀ q : Fin k, q ≠ p → v.val q = x.val q := by
  classical
  unfold arr_adjacent at h
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  have hp_mem : p ∈ Finset.univ.filter (fun q : Fin k => v.val q ≠ x.val q) := by
    rw [hp]
    simp
  refine ⟨p, by simpa using hp_mem, ?_⟩
  intro q hq
  by_contra hne
  have hq_mem : q ∈ Finset.univ.filter (fun q : Fin k => v.val q ≠ x.val q) := by
    simp [hne]
  rw [hp] at hq_mem
  simp only [Finset.mem_singleton] at hq_mem
  exact hq hq_mem

/-- The coordinate-spare pairs used to build the neighbours of `v`. -/
def neighborPairs (v : ArrVertex n k) : Finset (Fin k × Fin n) :=
  (Finset.univ : Finset (Fin k)) ×ˢ spareSet v

/-- The vertex builder on the attached neighbour-pair finset. -/
def neighborOf (v : ArrVertex n k) (ps : {ps : Fin k × Fin n // ps ∈ neighborPairs v}) :
    ArrVertex n k :=
  replace v ps.1.1 ps.1.2 (Finset.mem_product.mp ps.2).2

/-- Neighbours of `v` are exactly the vertices obtained by replacing one
coordinate by a spare symbol. -/
lemma neighborSet_eq_image (v : ArrVertex n k) :
    Finset.univ.filter (fun x => arr_adjacent v x) =
      (neighborPairs v).attach.image (neighborOf v) := by
  classical
  ext x
  constructor
  · intro hx
    have hadj : arr_adjacent v x := by simpa using hx
    obtain ⟨p, hpx, hsame⟩ := exists_unique_diff_of_adj hadj
    have hspare : x.val p ∈ spareSet v := by
      rw [mem_spareSet]
      intro q hq
      by_cases hqp : q = p
      · exact hpx (hqp ▸ hq)
      · have hxv : x.val q = v.val q := (hsame q hqp).symm
        exact hqp (x.property (hxv.trans hq))
    have hpair : (p, x.val p) ∈ neighborPairs v := by
      simp [neighborPairs, hspare]
    refine Finset.mem_image.mpr
      ⟨⟨(p, x.val p), hpair⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    funext q
    by_cases hqp : q = p
    · subst hqp
      simp [neighborOf, replace_same]
    · simp [neighborOf, replace_other _ _ _ _ hqp, (hsame q hqp).symm]
  · intro hx
    obtain ⟨ps, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, adj_replace v ps.1.1 ps.1.2 (Finset.mem_product.mp ps.2).2⟩

lemma card_neighborSet (v : ArrVertex n k) :
    (Finset.univ.filter (fun x => arr_adjacent v x)).card = k * (n - k) := by
  classical
  rw [neighborSet_eq_image]
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_attach, neighborPairs, Finset.card_product]
    simp [card_spareSet]
  · intro a b hab
    have ha : a.1.2 ∈ spareSet v := (Finset.mem_product.mp a.2).2
    have hb : b.1.2 ∈ spareSet v := (Finset.mem_product.mp b.2).2
    have hpq : a.1.1 = b.1.1 := by
      by_contra hne
      have hleft : (neighborOf v a).val a.1.1 = a.1.2 := by
        simp [neighborOf, replace_same]
      have hright : (neighborOf v b).val a.1.1 = v.val a.1.1 := by
        simp [neighborOf, replace_other _ _ _ _ hne]
      rw [hab] at hleft
      exact (mem_spareSet.mp ha) a.1.1 (hleft.symm.trans hright).symm
    have hs : a.1.2 = b.1.2 := by
      have hleft : (neighborOf v a).val a.1.1 = a.1.2 := by
        simp [neighborOf, replace_same]
      have hright0 : (neighborOf v b).val b.1.1 = b.1.2 := by
        simp [neighborOf, replace_same]
      have hright : (neighborOf v b).val a.1.1 = b.1.2 := by
        rw [hpq]
        exact hright0
      rw [← hab] at hright
      exact hleft.symm.trans hright
    apply Subtype.ext
    apply Prod.ext
    · exact hpq
    · exact hs

lemma card_fullStar (v : ArrVertex n k) :
    (fullStar v).card = k * (n - k) + 1 := by
  classical
  rw [fullStar, Finset.card_insert_of_notMem]
  · rw [card_neighborSet]
  · simp [not_adj_self]

/-! ## Boundary count of the full star -/

/-- Symbols not used by the base vertex. -/
-- (definitions above)

lemma val_notMem_spareSet (v : ArrVertex n k) (p : Fin k) :
    v.val p ∉ spareSet v := by
  rw [mem_spareSet]
  intro h
  exact h p rfl

lemma card_choiceLeft (v : ArrVertex n k) (j : Fin k) :
    (insert (v.val j) (spareSet v)).card = n - k + 1 := by
  rw [Finset.card_insert_of_notMem (val_notMem_spareSet v j), card_spareSet]

lemma card_choiceRight (v : ArrVertex n k) (i : Fin k) :
    (insert (v.val i) (spareSet v)).card = n - k + 1 := by
  rw [Finset.card_insert_of_notMem (val_notMem_spareSet v i), card_spareSet]

/-- Forbidden choices for a pair of changed coordinates: the swap of the two
original symbols, and the `m` choices using the same spare symbol twice. -/
def invalidPairs (v : ArrVertex n k) (i j : Fin k) : Finset (Fin n × Fin n) :=
  {(v.val j, v.val i)} ∪ (spareSet v).image (fun s => (s, s))

/-- Allowed replacement pairs for coordinates `i < j`: coordinate `i` may use
the old symbol of `j` or a spare, coordinate `j` may use the old symbol of `i`
or a spare, excluding the swap and repeated spares. -/
def allowedPairs (v : ArrVertex n k) (i j : Fin k) : Finset (Fin n × Fin n) :=
  ((insert (v.val j) (spareSet v)) ×ˢ (insert (v.val i) (spareSet v))) \
    invalidPairs v i j

lemma card_invalidPairs (v : ArrVertex n k) (i j : Fin k) :
    (invalidPairs v i j).card = n - k + 1 := by
  have hdisj : Disjoint ({(v.val j, v.val i)} : Finset (Fin n × Fin n))
      ((spareSet v).image (fun s => (s, s))) := by
    rw [Finset.disjoint_left]
    intro x hx hxim
    simp only [Finset.mem_singleton] at hx
    rw [Finset.mem_image] at hxim
    obtain ⟨s, hs, hsx⟩ := hxim
    have hsv : s = v.val j := by
      have : (s, s) = (v.val j, v.val i) := hsx.trans hx
      exact congrArg Prod.fst this
    exact (val_notMem_spareSet v j) (hsv ▸ hs)
  rw [invalidPairs, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
    Finset.card_image_of_injective]
  · rw [card_spareSet]
    omega
  · intro a b h
    exact congrArg Prod.fst h

lemma invalidPairs_subset_product (v : ArrVertex n k) (i j : Fin k) :
    invalidPairs v i j ⊆
      (insert (v.val j) (spareSet v)) ×ˢ (insert (v.val i) (spareSet v)) := by
  intro z hz
  rw [invalidPairs, Finset.mem_union] at hz
  rw [Finset.mem_product]
  rcases hz with hz | hz
  · rw [Finset.mem_singleton] at hz
    subst z
    exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
  · rw [Finset.mem_image] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    exact ⟨Finset.mem_insert_of_mem hs, Finset.mem_insert_of_mem hs⟩

lemma card_allowedPairs (v : ArrVertex n k) (i j : Fin k) :
    (allowedPairs v i j).card = (n - k) * (n - k + 1) := by
  let prod := (insert (v.val j) (spareSet v)) ×ˢ
    (insert (v.val i) (spareSet v))
  have hsub : invalidPairs v i j ⊆ prod := invalidPairs_subset_product v i j
  have hcardprod : prod.card = (n - k + 1) * (n - k + 1) := by
    rw [Finset.card_product, card_choiceLeft, card_choiceRight]
  have hcardinv : (invalidPairs v i j).card = n - k + 1 := card_invalidPairs v i j
  have hinter : invalidPairs v i j ∩ prod = invalidPairs v i j := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_inter.mp hx).1
    · intro hx
      exact Finset.mem_inter.mpr ⟨hx, hsub hx⟩
  unfold allowedPairs
  rw [Finset.card_sdiff, hinter, hcardprod, hcardinv]
  have hsplit : (n - k + 1) * (n - k + 1) =
      (n - k) * (n - k + 1) + (n - k + 1) := by ring
  rw [hsplit, Nat.add_sub_cancel]

lemma mem_allowedPairs {v : ArrVertex n k} {i j : Fin k} {x y : Fin n} :
    (x, y) ∈ allowedPairs v i j ↔
      (x = v.val j ∨ x ∈ spareSet v) ∧
      (y = v.val i ∨ y ∈ spareSet v) ∧
      ¬ (x = v.val j ∧ y = v.val i) ∧
      ¬ (x = y ∧ x ∈ spareSet v) := by
  unfold allowedPairs invalidPairs
  simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_insert,
    Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hy⟩, hnot⟩
    refine ⟨hx, hy, ?_, ?_⟩
    · intro h
      exact hnot (Or.inl h)
    · rintro ⟨hxy, hs⟩
      exact hnot (Or.inr ⟨x, hs, rfl, hxy⟩)
  · rintro ⟨hx, hy, hnt, hnii⟩
    refine ⟨⟨hx, hy⟩, ?_⟩
    rintro (h | ⟨a, ha, hax, hay⟩)
    · exact hnt h
    · have hxa : x = a := hax.symm
      have hya : y = a := hay.symm
      exact hnii ⟨hxa.trans hya.symm, hxa ▸ ha⟩

/-- Ordered distinct coordinate pairs, with the smaller coordinate first. -/
def orderedPairs (k : ℕ) : Finset (Fin k × Fin k) :=
  ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))).filter
    (fun p => p.1 < p.2)

lemma card_orderedPairs (k : ℕ) :
    (orderedPairs k).card = Nat.choose k 2 := by
  unfold orderedPairs
  simpa using (Finset.card_product_filter_lt
    (s := (Finset.univ : Finset (Fin k))))

lemma mem_orderedPairs {k : ℕ} {p : Fin k × Fin k} :
    p ∈ orderedPairs k ↔ p.1 < p.2 := by
  simp [orderedPairs]

/-- Parameters for a boundary vertex of the full star: an ordered coordinate
pair and an allowed replacement pair. -/
def fullStarParams (v : ArrVertex n k) :
    Finset (Σ _ : Fin k × Fin k, Fin n × Fin n) :=
  (orderedPairs k).sigma (fun p => allowedPairs v p.1 p.2)

lemma card_fullStarParams (v : ArrVertex n k) :
    (fullStarParams v).card =
      Nat.choose k 2 * ((n - k) * (n - k + 1)) := by
  rw [fullStarParams, Finset.card_sigma]
  have hconst : ∀ p ∈ orderedPairs k,
      (allowedPairs v p.1 p.2).card = (n - k) * (n - k + 1) := by
    intro p _
    exact card_allowedPairs v p.1 p.2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_orderedPairs]
  simp [smul_eq_mul]

/-- The word obtained by replacing coordinates `i,j` of `v` by `x,y`. -/
def starPairFn (v : ArrVertex n k) (i j : Fin k) (x y : Fin n) : Fin k → Fin n :=
  fun p => if p = i then x else if p = j then y else v.val p

lemma allowed_left_ne {v : ArrVertex n k} {i j : Fin k} {x y : Fin n}
    (hij : i ≠ j) (hxy : (x, y) ∈ allowedPairs v i j) :
    x ≠ v.val i := by
  have h := (mem_allowedPairs.mp hxy).1
  rcases h with h | hs
  · intro hx
    have hvji : v.val j = v.val i := h.symm.trans hx
    exact hij (v.property hvji).symm
  · intro hx
    exact (mem_spareSet.mp hs) i hx.symm

lemma allowed_right_ne {v : ArrVertex n k} {i j : Fin k} {x y : Fin n}
    (hij : i ≠ j) (hxy : (x, y) ∈ allowedPairs v i j) :
    y ≠ v.val j := by
  have h := (mem_allowedPairs.mp hxy).2.1
  rcases h with h | hs
  · intro hy
    have hvij : v.val i = v.val j := h.symm.trans hy
    exact hij (v.property hvij)
  · intro hy
    exact (mem_spareSet.mp hs) j hy.symm

lemma allowed_left_ne_right {v : ArrVertex n k} {i j : Fin k} {x y : Fin n}
    (hij : i ≠ j) (hxy : (x, y) ∈ allowedPairs v i j) :
    x ≠ y := by
  have h := mem_allowedPairs.mp hxy
  rcases h.1 with hxj | hxsp
  · rcases h.2.1 with hyi | hysp
    · intro hxy_eq
      have hvij : v.val j = v.val i := hxj.symm.trans (hxy_eq.trans hyi)
      exact hij (v.property hvij).symm
    · intro hxy_eq
      exact (mem_spareSet.mp hysp) j (hxj.symm.trans hxy_eq)
  · rintro hxy_eq
    rcases h.2.1 with hyi | hysp
    · exact (mem_spareSet.mp hxsp) i (hxy_eq.trans hyi).symm
    · exact h.2.2.2 ⟨hxy_eq, hxsp⟩

lemma starPairFn_inj_of_allowed {v : ArrVertex n k} {i j : Fin k} {x y : Fin n}
    (hij : i ≠ j) (hxy : (x, y) ∈ allowedPairs v i j) :
    Function.Injective (starPairFn v i j x y) := by
  have hx := (mem_allowedPairs.mp hxy).1
  have hy := (mem_allowedPairs.mp hxy).2.1
  have hx_ne_vi := allowed_left_ne hij hxy
  have hy_ne_vj := allowed_right_ne hij hxy
  have hx_ne_y := allowed_left_ne_right hij hxy
  have hx_vq : ∀ q, x = v.val q → q = j := by
    intro q hq
    rcases hx with hxj | hxsp
    · exact (v.property (hxj.symm.trans hq)).symm
    · exact False.elim ((mem_spareSet.mp hxsp) q hq.symm)
  have hy_vq : ∀ q, y = v.val q → q = i := by
    intro q hq
    rcases hy with hyi | hysp
    · exact (v.property (hyi.symm.trans hq)).symm
    · exact False.elim ((mem_spareSet.mp hysp) q hq.symm)
  intro p q hpq
  simp only [starPairFn] at hpq
  by_cases hpi : p = i
  · subst p
    rw [if_pos rfl] at hpq
    by_cases hqi : q = i
    · exact hqi.symm
    · rw [if_neg hqi] at hpq
      by_cases hqj : q = j
      · subst q
        rw [if_pos rfl] at hpq
        exact absurd hpq hx_ne_y
      · rw [if_neg hqj] at hpq
        exact absurd (hx_vq q hpq) hqj
  · rw [if_neg hpi] at hpq
    by_cases hpj : p = j
    · subst p
      rw [if_pos rfl] at hpq
      by_cases hqi : q = i
      · subst q
        rw [if_pos rfl] at hpq
        exact absurd hpq.symm hx_ne_y
      · rw [if_neg hqi] at hpq
        by_cases hqj : q = j
        · subst q
          rfl
        · rw [if_neg hqj] at hpq
          exact absurd (hy_vq q hpq) hqi
    · rw [if_neg hpj] at hpq
      by_cases hqi : q = i
      · subst q
        rw [if_pos rfl] at hpq
        exact absurd (hx_vq p hpq.symm) hpj
      · rw [if_neg hqi] at hpq
        by_cases hqj : q = j
        · subst q
          rw [if_pos rfl] at hpq
          exact absurd (hy_vq p hpq.symm) hpi
        · rw [if_neg hqj] at hpq
          exact v.property hpq

/-- Total map from parameters to a word, falling back to `v` off valid
parameters. -/
def fullStarWordOf (v : ArrVertex n k)
    (z : Σ _ : Fin k × Fin k, Fin n × Fin n) : ArrVertex n k :=
  if h : Function.Injective (starPairFn v z.1.1 z.1.2 z.2.1 z.2.2) then
    ⟨starPairFn v z.1.1 z.1.2 z.2.1 z.2.2, h⟩
  else v

lemma fullStarWordOf_val_of_mem {v : ArrVertex n k}
    {z : Σ _ : Fin k × Fin k, Fin n × Fin n} (hz : z ∈ fullStarParams v) :
    (fullStarWordOf v z).val =
      starPairFn v z.1.1 z.1.2 z.2.1 z.2.2 := by
  have hz' := (Finset.mem_sigma.mp hz)
  have hij : z.1.1 < z.1.2 := mem_orderedPairs.mp hz'.1
  have hinj : Function.Injective
      (starPairFn v z.1.1 z.1.2 z.2.1 z.2.2) :=
    starPairFn_inj_of_allowed (ne_of_lt hij) hz'.2
  simp [fullStarWordOf, hinj]

lemma fullStarWordOf_apply_of_mem {v : ArrVertex n k}
    {z : Σ _ : Fin k × Fin k, Fin n × Fin n} (hz : z ∈ fullStarParams v)
    (p : Fin k) :
    (fullStarWordOf v z).val p =
      (if p = z.1.1 then z.2.1 else if p = z.1.2 then z.2.2 else v.val p) := by
  rw [fullStarWordOf_val_of_mem hz]
  rfl

lemma boundary_mem_fullStarWordOf {v : ArrVertex n k}
    {z : Σ _ : Fin k × Fin k, Fin n × Fin n} (hz : z ∈ fullStarParams v) :
    fullStarWordOf v z ∈ boundary (fullStar v) := by
  classical
  let i := z.1.1
  let j := z.1.2
  let x := z.2.1
  let y := z.2.2
  let w := fullStarWordOf v z
  have hz' := Finset.mem_sigma.mp hz
  have hij_lt : i < j := mem_orderedPairs.mp hz'.1
  have hij : i ≠ j := ne_of_lt hij_lt
  have hxy : (x, y) ∈ allowedPairs v i j := hz'.2
  have hx_ne_vi := allowed_left_ne hij hxy
  have hy_ne_vj := allowed_right_ne hij hxy
  have hx_ne_y := allowed_left_ne_right hij hxy
  have hwapply : w.val = starPairFn v i j x y := fullStarWordOf_val_of_mem hz
  have hdiff : diff v w = {i, j} := by
    ext p
    rw [mem_diff, Finset.mem_insert, Finset.mem_singleton]
    rw [hwapply]
    simp only [starPairFn]
    by_cases hpi : p = i
    · subst p
      simp [hij, hx_ne_vi]
    · by_cases hpj : p = j
      · subst p
        simp [hpi, hij.symm, hy_ne_vj]
      · simp [hpi, hpj]
  have hw_not_full : w ∉ fullStar v := by
    rw [mem_fullStar]
    rintro (hwv | hadj)
    · have : (diff v w).card = 0 := by rw [hwv, card_diff_self]
      rw [hdiff] at this
      have hcard : ({i, j} : Finset (Fin k)).card = 2 := Finset.card_pair hij
      omega
    · have hcard1 : (diff v w).card = 1 := by
        unfold arr_adjacent at hadj
        unfold diff
        simpa only [ne_comm] using hadj
      rw [hdiff] at hcard1
      have hcard : ({i, j} : Finset (Fin k)).card = 2 := Finset.card_pair hij
      omega
  have hw_bd : w ∈ boundary (fullStar v) := by
    rw [boundary, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hw_not_full, ?_⟩
    have hx_cases := (mem_allowedPairs.mp hxy).1
    have hy_cases := (mem_allowedPairs.mp hxy).2.1
    rcases hx_cases with hxj | hxsp
    · -- x equals old symbol at j; then y must be spare
      have hy_sp : y ∈ spareSet v := by
        rcases hy_cases with hyi | hysp
        · exfalso
          exact (mem_allowedPairs.mp hxy).2.2.1 ⟨hxj, hyi⟩
        · exact hysp
      refine ⟨replace v j y hy_sp, ?_, ?_⟩
      · rw [mem_fullStar]
        exact Or.inr (adj_replace v j y hy_sp)
      · unfold arr_adjacent
        have hfilter : Finset.univ.filter (fun p : Fin k =>
            (replace v j y hy_sp).val p ≠ w.val p) = {i} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          rw [hwapply]
          simp only [starPairFn]
          by_cases hpi : p = i
          · subst p
            rw [replace_other v j y hy_sp hij]
            have hneq : v.val i ≠ x := by
              rw [hxj]
              intro h
              exact hij (v.property h)
            simp [hneq]
          · by_cases hpj : p = j
            · subst p
              rw [replace_same]
              have hneq : v.val j ≠ y := (Ne.symm hy_ne_vj)
              simp [hpi, hneq]
            · rw [replace_other v j y hy_sp hpj]
              simp [hpi, hpj]
        rw [hfilter]
        simp
    · -- x is spare
      refine ⟨replace v i x hxsp, ?_, ?_⟩
      · rw [mem_fullStar]
        exact Or.inr (adj_replace v i x hxsp)
      · unfold arr_adjacent
        have hfilter : Finset.univ.filter (fun p : Fin k =>
            (replace v i x hxsp).val p ≠ w.val p) = {j} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          rw [hwapply]
          simp only [starPairFn]
          by_cases hpi : p = i
          · subst p
            rw [replace_same]
            simp [hij]
          · rw [replace_other v i x hxsp hpi]
            by_cases hpj : p = j
            · subst p
              have hneq : v.val j ≠ y := (Ne.symm hy_ne_vj)
              simp [hpi, hneq]
            · simp [hpi, hpj]
        rw [hfilter]
        simp
  exact hw_bd

lemma diff_fullStarWordOf_of_mem {v : ArrVertex n k}
    {z : Σ _ : Fin k × Fin k, Fin n × Fin n} (hz : z ∈ fullStarParams v) :
    diff v (fullStarWordOf v z) = {z.1.1, z.1.2} := by
  have hz' := Finset.mem_sigma.mp hz
  have hij_lt : z.1.1 < z.1.2 := mem_orderedPairs.mp hz'.1
  have hij : z.1.1 ≠ z.1.2 := ne_of_lt hij_lt
  have hxy : z.2 ∈ allowedPairs v z.1.1 z.1.2 := hz'.2
  have hxne := allowed_left_ne hij hxy
  have hyne := allowed_right_ne hij hxy
  ext p
  rw [mem_diff, Finset.mem_insert, Finset.mem_singleton]
  rw [fullStarWordOf_val_of_mem hz]
  simp only [starPairFn]
  by_cases hpi : p = z.1.1
  · subst p
    simp [hij, hxne]
  · by_cases hpj : p = z.1.2
    · subst p
      simp [hpi, hij.symm, hyne]
    · simp [hpi, hpj]

lemma allowed_of_boundary_diff_pair {v w u : ArrVertex n k} {i j : Fin k}
    (hij_lt : i < j) (hD : diff v w = {i, j})
    (huV : arr_adjacent v u) (huW : arr_adjacent u w) :
    (w.val i, w.val j) ∈ allowedPairs v i j := by
  have hij : i ≠ j := ne_of_lt hij_lt
  have hiD : i ∈ diff v w := by rw [hD]; simp
  have hjD : j ∈ diff v w := by rw [hD]; simp
  have hw_i_ne : w.val i ≠ v.val i := mem_diff.mp hiD
  have hw_j_ne : w.val j ≠ v.val j := mem_diff.mp hjD
  have hw_eq_of_not : ∀ q, q ∉ ({i, j} : Finset (Fin k)) →
      w.val q = v.val q := by
    intro q hq
    have hqD : q ∉ diff v w := by rwa [hD]
    by_contra hne
    exact hqD (mem_diff.mpr hne)
  have hx_choice : w.val i = v.val j ∨ w.val i ∈ spareSet v := by
    by_cases hxj : w.val i = v.val j
    · exact Or.inl hxj
    · right
      rw [mem_spareSet]
      intro q hvq
      by_cases hqi : q = i
      · subst q
        exact hw_i_ne hvq.symm
      · by_cases hqj : q = j
        · subst q
          exact hxj hvq.symm
        · have hqnot : q ∉ ({i, j} : Finset (Fin k)) := by simp [hqi, hqj]
          have hwq := hw_eq_of_not q hqnot
          have hwi : w.val i = w.val q := by
            rw [hwq]
            exact hvq.symm
          exact hqi (w.property hwi).symm
  have hy_choice : w.val j = v.val i ∨ w.val j ∈ spareSet v := by
    by_cases hyi : w.val j = v.val i
    · exact Or.inl hyi
    · right
      rw [mem_spareSet]
      intro q hvq
      by_cases hqj : q = j
      · subst q
        exact hw_j_ne hvq.symm
      · by_cases hqi : q = i
        · subst q
          exact hyi hvq.symm
        · have hqnot : q ∉ ({i, j} : Finset (Fin k)) := by simp [hqi, hqj]
          have hwq := hw_eq_of_not q hqnot
          have hwj : w.val j = w.val q := by
            rw [hwq]
            exact hvq.symm
          exact hqj (w.property hwj).symm
  have hntrans : ¬ (w.val i = v.val j ∧ w.val j = v.val i) := by
    rintro ⟨hxi, hyj⟩
    obtain ⟨a, hva, hsVU⟩ := exists_unique_diff_of_adj huV
    obtain ⟨b, hbw, hsUW⟩ := exists_unique_diff_of_adj huW
    have hua_spare : u.val a ∈ spareSet v := by
      rw [mem_spareSet]
      intro q hq
      by_cases hqa : q = a
      · subst q
        exact hva hq
      · have hvu : v.val q = u.val q := hsVU q hqa
        have huq_ne : u.val q ≠ u.val a := fun h => hqa (u.property h)
        exact huq_ne (hvu.symm.trans hq)
    have ha_ne_b : a ≠ b := by
      intro hab
      have hsub : diff v w ⊆ {a} := by
        intro q hq
        by_cases hqa : q = a
        · exact Finset.mem_singleton.mpr hqa
        · have hqb : q ≠ b := by
            intro hqb_eq
            exact hqa (hqb_eq.trans hab.symm)
          have hvu : v.val q = u.val q := hsVU q hqa
          have huw : u.val q = w.val q := hsUW q hqb
          have hwv : w.val q = v.val q := (hvu.trans huw).symm
          exfalso
          exact (mem_diff.mp hq) hwv
      have hcard : (diff v w).card = 2 := by
        rw [hD]
        exact Finset.card_pair hij
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hle
      omega
    have hwa : w.val a = u.val a := (hsUW a ha_ne_b).symm
    have ha_mem : a ∈ diff v w := by
      rw [mem_diff]
      intro h
      have hvu : v.val a = u.val a := by
        rw [← hwa]
        exact h.symm
      exact hva hvu
    have ha_ij : a ∈ ({i, j} : Finset (Fin k)) := by
      have := ha_mem
      rwa [hD] at this
    have hwa_spare : w.val a ∈ spareSet v := by
      rw [hwa]
      exact hua_spare
    rw [Finset.mem_insert, Finset.mem_singleton] at ha_ij
    rcases ha_ij with hai | haj
    · subst a
      have hsp : v.val j ∈ spareSet v := by
        rw [hxi] at hwa_spare
        exact hwa_spare
      exact (val_notMem_spareSet v j) hsp
    · subst a
      have hsp : v.val i ∈ spareSet v := by
        rw [hyj] at hwa_spare
        exact hwa_spare
      exact (val_notMem_spareSet v i) hsp
  have hnii : ¬ (w.val i = w.val j ∧ w.val i ∈ spareSet v) := by
    rintro ⟨heq, _⟩
    exact hij (w.property heq)
  rw [mem_allowedPairs]
  exact ⟨hx_choice, hy_choice, hntrans, hnii⟩

lemma pair_eq_of_lt_eq {k : ℕ} {a b c d : Fin k}
    (hab : a < b) (hcd : c < d)
    (h : ({a, b} : Finset (Fin k)) = {c, d}) :
    a = c ∧ b = d := by
  have ha_mem : a ∈ ({c, d} : Finset (Fin k)) := by
    rw [← h]; simp
  have hb_mem : b ∈ ({c, d} : Finset (Fin k)) := by
    rw [← h]; simp
  rw [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
  rcases ha_mem with hac | had
  · have hbd_eq : b = d := by
      rcases hb_mem with hba | hbd
      · exfalso
        rw [hba, ← hac] at hab
        exact lt_irrefl a hab
      · exact hbd
    exact ⟨hac, hbd_eq⟩
  · have hca : c < a := by
      rw [← had] at hcd
      exact hcd
    rcases hb_mem with hbc | hbd
    · have hcb : c < b := lt_trans hca hab
      rw [hbc] at hcb
      exact absurd hcb (lt_irrefl c)
    · exfalso
      have hba : b = a := hbd.trans had.symm
      rw [hba] at hab
      exact lt_irrefl a hab

/-- The parameters with the right word are an exact bijection onto the
boundary of the full star. -/
theorem card_boundary_fullStar (hk : 3 ≤ k) (hkn : k < n)
    (v : ArrVertex n k) :
    (boundary (fullStar v)).card =
      Nat.choose k 2 * (n - k) * (n - k + 1) := by
  classical
  have himage : (fullStarParams v).image (fullStarWordOf v) =
      boundary (fullStar v) := by
    ext w
    constructor
    · intro hw
      rw [Finset.mem_image] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      exact boundary_mem_fullStarWordOf hz
    · intro hwmem
      rw [boundary, Finset.mem_filter] at hwmem
      obtain ⟨_, hw_not_full, u, huS, huW⟩ := hwmem
      have hu_ne_v : u ≠ v := by
        intro huv
        rw [huv] at huW
        exact hw_not_full ((mem_fullStar (v := v)).mpr (Or.inr huW))
      have huV : arr_adjacent v u := by
        rcases (mem_fullStar (v := v)).mp huS with huv | hadj
        · exact absurd huv hu_ne_v
        · exact hadj
      have hdu : (diff v u).card = 1 := by
        unfold diff
        unfold arr_adjacent at huV
        simpa only [ne_comm] using huV
      have hle : (diff v w).card ≤ 2 := by
        have h := card_diff_le_of_adj v huW
        rw [hdu] at h
        omega
      have hcard_ne0 : (diff v w).card ≠ 0 := by
        intro h0
        have hwv : w = v := eq_of_card_diff_zero h0
        exact hw_not_full ((mem_fullStar (v := v)).mpr (Or.inl hwv))
      have hcard_ne1 : (diff v w).card ≠ 1 := by
        intro h1
        have hadj : arr_adjacent v w := adj_of_card_diff_one h1
        exact hw_not_full ((mem_fullStar (v := v)).mpr (Or.inr hadj))
      have hcard2 : (diff v w).card = 2 := by omega
      obtain ⟨a, b, hab, hDab⟩ := Finset.card_eq_two.mp hcard2
      let i : Fin k := if a < b then a else b
      let j : Fin k := if a < b then b else a
      have hij_lt : i < j := by
        dsimp only [i, j]
        split_ifs with hlt
        · exact hlt
        · have hba : b ≤ a := le_of_not_gt hlt
          exact lt_of_le_of_ne hba (Ne.symm hab)
      have hij : i ≠ j := ne_of_lt hij_lt
      have hD : diff v w = {i, j} := by
        dsimp only [i, j]
        split_ifs with hlt
        · simpa using hDab
        · rw [Finset.pair_comm b a]
          exact hDab
      have hallowed : (w.val i, w.val j) ∈ allowedPairs v i j :=
        allowed_of_boundary_diff_pair hij_lt hD huV huW
      let z : Σ _ : Fin k × Fin k, Fin n × Fin n :=
        ⟨(i, j), (w.val i, w.val j)⟩
      have hz : z ∈ fullStarParams v := by
        rw [fullStarParams, Finset.mem_sigma]
        refine ⟨?_, ?_⟩
        · rw [mem_orderedPairs]
          exact hij_lt
        · exact hallowed
      rw [Finset.mem_image]
      refine ⟨z, hz, ?_⟩
      apply Subtype.ext
      funext p
      rw [fullStarWordOf_apply_of_mem hz]
      dsimp only [z]
      by_cases hpi : p = i
      · subst p
        simp
      · by_cases hpj : p = j
        · subst p
          simp [hpi]
        · simp [hpi, hpj]
          have hqnot : p ∉ diff v w := by
            rw [hD]
            simp [hpi, hpj]
          by_contra hne
          exact hqnot (mem_diff.mpr (Ne.symm hne))
  have hinj : Set.InjOn (fullStarWordOf v) ↑(fullStarParams v) := by
    intro z1 hz1 z2 hz2 heq
    have hd1 := diff_fullStarWordOf_of_mem hz1
    have hd2 := diff_fullStarWordOf_of_mem hz2
    have hDset : ({z1.1.1, z1.1.2} : Finset (Fin k)) =
        {z2.1.1, z2.1.2} := by
      rw [← hd1, heq, hd2]
    have hlt1 : z1.1.1 < z1.1.2 :=
      mem_orderedPairs.mp (Finset.mem_sigma.mp hz1).1
    have hlt2 : z2.1.1 < z2.1.2 :=
      mem_orderedPairs.mp (Finset.mem_sigma.mp hz2).1
    have hpair := pair_eq_of_lt_eq hlt1 hlt2 hDset
    rcases z1 with ⟨⟨i1, j1⟩, ⟨x1, y1⟩⟩
    rcases z2 with ⟨⟨i2, j2⟩, ⟨x2, y2⟩⟩
    simp only at hpair hlt1 hlt2 hz1 hz2 heq
    rcases hpair with ⟨hi, hj⟩
    subst i2
    subst j2
    have hxi := congrArg (fun w : ArrVertex n k => w.val i1) heq
    rw [fullStarWordOf_apply_of_mem hz1, fullStarWordOf_apply_of_mem hz2] at hxi
    simp at hxi
    have hyj := congrArg (fun w : ArrVertex n k => w.val j1) heq
    rw [fullStarWordOf_apply_of_mem hz1, fullStarWordOf_apply_of_mem hz2] at hyj
    have hji : j1 ≠ i1 := (ne_of_lt hlt1).symm
    simp [hji] at hyj
    subst x2
    subst y2
    rfl
  rw [← himage]
  rw [Finset.card_image_of_injOn hinj]
  rw [card_fullStarParams v]
  ring

/-- The `kappa_g` upper bound specialised to the full star, in terms of the
full-star boundary set. -/
theorem kappa_le_fullStar
    (hk : 3 ≤ k) (hkn : k < n) (v : ArrVertex n k) (g : ℕ)
    (hg : g ≤ k * (n - k)) :
    ExtraConnectivity.kappa g n k ≤ ((boundary (fullStar v)).card : ℕ∞) := by
  apply ExtraConnectivity.kappa_le_star_boundary hk hkn
    (fullStar_partialStar v) g
  rw [card_fullStar]
  omega

/-- General upper bound for the `g`-extra connectivity of `A(n,k)` coming from
the full radius-one star: for `3 ≤ k < n` and `g ≤ k(n-k)`,
`kappa_g(A(n,k)) ≤ binom(k,2) m (m+1)` with `m = n-k`. -/
theorem kappa_le_fullStar_formula
    (hk : 3 ≤ k) (hkn : k < n) (v : ArrVertex n k) (g : ℕ)
    (hg : g ≤ k * (n - k)) :
    ExtraConnectivity.kappa g n k ≤
      ((Nat.choose k 2 * (n - k) * (n - k + 1) : ℕ) : ℕ∞) := by
  have h := kappa_le_fullStar hk hkn v g hg
  simpa only [card_boundary_fullStar hk hkn v] using h

/-- Conditional exact form of the full-star bound: if every admissible
component profile value is at least the full-star boundary, then the full-star
cut is optimal. -/
theorem kappa_eq_fullStar_formula_of_profile_lower
    (hk : 3 ≤ k) (hkn : k < n) (v : ArrVertex n k) (g : ℕ)
    (hg : g ≤ k * (n - k))
    (hprof : ∀ r : ℕ, g + 1 ≤ r →
      2 * r ≤ Fintype.card (ArrVertex n k) →
      Nat.choose k 2 * (n - k) * (n - k + 1) ≤ boundary_profile r n k) :
    ExtraConnectivity.kappa g n k =
      ((Nat.choose k 2 * (n - k) * (n - k + 1) : ℕ) : ℕ∞) := by
  have h := ExtraConnectivity.kappa_eq_of_star_boundary_of_profile_lower hk hkn
    (fullStar_partialStar v) g (by rw [card_fullStar]; omega)
    (by
      intro r hr1 hr2
      rw [card_boundary_fullStar hk hkn v]
      exact hprof r hr1 hr2)
  simpa only [card_boundary_fullStar hk hkn v] using h

/-- Conditional exact `A(10,5)` form: with profile lower bound `300` on all
admissible component sizes, `kappa_g(A(10,5)) = 300` for `g ≤ 25`. -/
theorem kappa_eq_A10_5_of_profile_lower (g : ℕ) (hg : g ≤ 25)
    (hprof : ∀ r : ℕ, g + 1 ≤ r →
      2 * r ≤ Fintype.card (ArrVertex 10 5) →
      300 ≤ boundary_profile r 10 5) :
    ExtraConnectivity.kappa g 10 5 = (300 : ℕ∞) := by
  let v : ArrVertex 10 5 :=
    ⟨fun p => ⟨p.val, by have := p.isLt; omega⟩, by
      intro p q h
      exact Fin.ext (congrArg (fun x : Fin 10 => x.val) h)⟩
  have h := kappa_eq_fullStar_formula_of_profile_lower
    (n := 10) (k := 5) (by decide) (by decide) v g (by simpa using hg)
    (by
      intro r hr1 hr2
      have hconst : Nat.choose 5 2 * (10 - 5) * (10 - 5 + 1) = 300 := by
        decide
      rw [hconst]
      exact hprof r hr1 hr2)
  norm_num at h
  exact h

/-- The `A(10,5)` instance of the full-star extra-connectivity upper bound:
for every `g ≤ 25`, `kappa_g(A(10,5)) ≤ 300`. -/
theorem kappa_le_fullStar_A10_5 (g : ℕ) (hg : g ≤ 25) :
    ExtraConnectivity.kappa g 10 5 ≤ (300 : ℕ∞) := by
  let v : ArrVertex 10 5 :=
    ⟨fun p => ⟨p.val, by have := p.isLt; omega⟩, by
      intro p q h
      exact Fin.ext (congrArg (fun x : Fin 10 => x.val) h)⟩
  have h := kappa_le_fullStar_formula (n := 10) (k := 5) (by decide) (by decide)
    v g (by simpa using hg)
  norm_num at h ⊢
  exact h

end Arrangement.FullStar
