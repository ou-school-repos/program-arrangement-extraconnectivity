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

/-- The `kappa_g` upper bound specialised to the full star.  The remaining
boundary count will replace the displayed set cardinality by
`C(k,2) * (n-k) * (n-k+1)`. -/
theorem kappa_le_fullStar
    (hk : 3 ≤ k) (hkn : k < n) (v : ArrVertex n k) (g : ℕ)
    (hg : g ≤ k * (n - k)) :
    ExtraConnectivity.kappa g n k ≤ ((boundary (fullStar v)).card : ℕ∞) := by
  apply ExtraConnectivity.kappa_le_star_boundary hk hkn
    (fullStar_partialStar v) g
  rw [card_fullStar]
  omega

end Arrangement.FullStar
