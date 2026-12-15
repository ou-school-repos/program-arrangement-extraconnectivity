import Arrangement.PlainRecursionResearch
import Arrangement.BoxShadowResearch
import Mathlib.Tactic

/-!
# Slice-state closure for the `(16,10), P=16` box branch of `A(10,5)`

This module connects the exact slice identity in `A(10,5)` to the arbitrary
binary-box shadow bound.  The first theorem isolates the two-slice boundary
decomposition; the second packages the box-branch lower bound.
-/

namespace Arrangement
open Finset
open BoxShadow

noncomputable section
open Classical

lemma sliceBoundary_empty {n k : ℕ} (s : Fin n) :
    sliceBoundary (k := k) s ∅ = ∅ := by
  ext w
  simp [sliceBoundary]

/-- If a slice equals the whole projection pool, its outside-pool slice
boundary is its full slice boundary. -/
lemma sliceBdryOutside_eq_sliceBoundary_of_slice_eq_pool
    {S : Finset (ArrVertex 10 5)} {s : Fin 10}
    (hQ : sliceAt S s = projectionPool S) :
    sliceBdryOutside S s = sliceBoundary s (sliceAt S s) := by
  rw [sliceBdryOutside, ← hQ]
  ext x
  simp only [Finset.mem_sdiff]
  constructor
  · intro hx
    exact hx.1
  · intro hx
    refine ⟨hx, ?_⟩
    intro hxQ
    have hxb := mem_sliceBoundary_iff.mp hx
    exact hxb.2.1 hxQ

/-- Two-slice specialization of the exact slice identity in `A(10,5)`.
If all nonzero slices are `s0` and `s1`, the projection pool has size `16`,
the `s0` slice has size `16` (hence equals the projection pool), and the
`s1` slice has size `10`, then

`|N(S)| = 70 + |sliceBoundary s0 Q| + |sliceBoundary s1 B \ Q|`.
-/
theorem two_slice_external_neighbors_eq
    (S : Finset (ArrVertex 10 5)) (s0 s1 : Fin 10) (hs01 : s0 ≠ s1)
    (hS : S.card = 26)
    (hs0card : (sliceAt S s0).card = 16)
    (hs1card : (sliceAt S s1).card = 10)
    (hzero : ∀ s : Fin 10, s ≠ s0 → s ≠ s1 → sliceAt S s = ∅)
    (hP : (projectionPool S).card = 16) :
    external_neighbors S =
      70 + (sliceBoundary s0 (sliceAt S s0)).card +
        (sliceBdryOutside S s1).card := by
  have hQeq : sliceAt S s0 = projectionPool S := by
    apply Finset.eq_of_subset_of_card_le (sliceAt_subset_pool S s0)
    rw [hs0card, hP]
  have hs0out : sliceBdryOutside S s0 = sliceBoundary s0 (sliceAt S s0) :=
    sliceBdryOutside_eq_sliceBoundary_of_slice_eq_pool hQeq
  have hs1out : sliceBdryOutside S s1 = sliceBoundary s1 (sliceAt S s1) \ projectionPool S := rfl
  have hother : ∀ s : Fin 10, s ≠ s0 → s ≠ s1 → (sliceBdryOutside S s).card = 0 := by
    intro s hs0 hs1
    have hslice := hzero s hs0 hs1
    rw [sliceBdryOutside, hslice, sliceBoundary_empty]
    simp
  have hsum : (∑ s : Fin 10, (sliceBdryOutside S s).card) =
      (sliceBoundary s0 (sliceAt S s0)).card + (sliceBdryOutside S s1).card := by
    let f : Fin 10 → ℕ := fun s => (sliceBdryOutside S s).card
    have hsubset : ({s0, s1} : Finset (Fin 10)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hsupp : (∑ s : Fin 10, f s) = ∑ s ∈ ({s0, s1} : Finset (Fin 10)), f s := by
      symm
      apply Finset.sum_subset hsubset
      intro s _ hsnot
      have hs0 : s ≠ s0 := by intro h; subst h; exact hsnot (by simp)
      have hs1 : s ≠ s1 := by
        intro h
        subst h
        exact hsnot (by simp)
      exact hother s hs0 hs1
    rw [hsupp, Finset.sum_pair hs01]
    dsimp only [f]
    rw [hs0out]
  rw [slice_identity S, hS, hP, hsum]
  omega

/-- Lower-bound form of the two-slice identity: if the `16`-slice has
boundary at least `128` and the outside-pool boundary of the `10`-slice is at
least `100`, then `S` has at least `298` external neighbors. -/
theorem two_slice_external_neighbors_ge_298
    (S : Finset (ArrVertex 10 5)) (s0 s1 : Fin 10) (hs01 : s0 ≠ s1)
    (hS : S.card = 26)
    (hs0card : (sliceAt S s0).card = 16)
    (hs1card : (sliceAt S s1).card = 10)
    (hzero : ∀ s : Fin 10, s ≠ s0 → s ≠ s1 → sliceAt S s = ∅)
    (hP : (projectionPool S).card = 16)
    (hQbd : 128 ≤ (sliceBoundary s0 (sliceAt S s0)).card)
    (hBbd : 100 ≤ (sliceBdryOutside S s1).card) :
    298 ≤ external_neighbors S := by
  rw [two_slice_external_neighbors_eq S s0 s1 hs01 hS hs0card hs1card hzero hP]
  omega


lemma removeWord_mem_restrictFinset {m k : ℕ} (s : Fin (m + 1))
    (Q : Finset (ArrVertex (m + 1) k)) (hQ : ∀ q ∈ Q, Avoids s q)
    {q : ArrVertex (m + 1) k} (hq : q ∈ Q) :
    removeWord s q (hQ q hq) ∈ restrictFinset s Q hQ := by
  unfold restrictFinset
  rw [Finset.mem_image]
  exact ⟨⟨q, hq⟩, by simp, rfl⟩

lemma exists_of_mem_restrictFinset {m k : ℕ} (s : Fin (m + 1))
    (Q : Finset (ArrVertex (m + 1) k)) (hQ : ∀ q ∈ Q, Avoids s q)
    {x : ArrVertex m k} (hx : x ∈ restrictFinset s Q hQ) :
    ∃ q, ∃ hq : q ∈ Q, removeWord s q (hQ q hq) = x := by
  unfold restrictFinset at hx
  rw [Finset.mem_image] at hx
  obtain ⟨q, hq, hqx⟩ := hx
  exact ⟨q.1, q.2, hqx⟩

lemma addWord_injective {m k : ℕ} (s : Fin (m + 1)) :
    Function.Injective (fun v : ArrVertex m k => addWord s v) := by
  intro v w h
  apply Subtype.ext
  funext i
  have hval := congrArg (fun x : ArrVertex (m + 1) k => x.1 i) h
  exact addSym_injective s (by simpa [addWord, addSym] using hval)

lemma boxOutsideBoundary_card_le_sliceBdryOutside
    (S : Finset (ArrVertex 10 5)) (s0 s1 : Fin 10)
    (hQeq : sliceAt S s0 = projectionPool S)
    (hQavoid1 : ∀ q ∈ sliceAt S s0, Avoids s1 q)
    (Sbox : Fin 4 → Finset (Fin 9))
    (hSbox : ∀ p : Fin 4, (Sbox p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (Sbox p) (Sbox q))
    (hQrestrict : restrictFinset s1 (sliceAt S s0) hQavoid1 =
      boxOf Sbox hSbox hdisj)
    (B1 : Finset (ArrVertex 9 4))
    (hBrestrict : restrictFinset s1 (sliceAt S s1)
      (fun q hq => sliceAt_avoids S s1 hq) = B1) :
    (boxOutsideBoundary Sbox hSbox hdisj B1).card ≤
      (sliceBdryOutside S s1).card := by
  let hBavoid1 : ∀ q ∈ sliceAt S s1, Avoids s1 q :=
    fun q hq => sliceAt_avoids S s1 hq
  apply Finset.card_le_card_of_injOn
    (fun w : ArrVertex 9 4 => addWord s1 w)
  · intro w hw
    have hwF : w ∈ boxOutsideBoundary Sbox hSbox hdisj B1 := by simpa using hw
    unfold boxOutsideBoundary at hwF
    rw [Finset.mem_filter] at hwF
    obtain ⟨_, hwbox, hwB1, b1, hb1B1, hadj⟩ := hwF
    change addWord s1 w ∈ sliceBdryOutside S s1
    rw [mem_sliceBdryOutside]
    have hfwAvoid : Avoids s1 (addWord s1 w) := addWord_avoids s1 w
    have hfwNotB0 : addWord s1 w ∉ sliceAt S s1 := by
      intro hmem
      have hmemR : removeWord s1 (addWord s1 w) (hBavoid1 _ hmem) ∈
          restrictFinset s1 (sliceAt S s1) hBavoid1 :=
        removeWord_mem_restrictFinset s1 (sliceAt S s1) hBavoid1 hmem
      have hrem : removeWord s1 (addWord s1 w) (hBavoid1 _ hmem) = w := by
        simpa using removeWord_addWord s1 w
      rw [hrem, hBrestrict] at hmemR
      exact hwB1 hmemR
    have hadj0 : ∃ b0 ∈ sliceAt S s1, arr_adjacent b0 (addWord s1 w) := by
      have hb1R : b1 ∈ restrictFinset s1 (sliceAt S s1) hBavoid1 := by
        rw [hBrestrict]
        exact hb1B1
      obtain ⟨b0, hb0, hremb⟩ :=
        exists_of_mem_restrictFinset s1 (sliceAt S s1) hBavoid1 hb1R
      refine ⟨b0, hb0, ?_⟩
      have hb0eq : b0 = addWord s1 b1 := by
        have h := addWord_removeWord s1 b0 (hBavoid1 b0 hb0)
        rw [hremb] at h
        exact h.symm
      rw [hb0eq]
      have hleft : arr_adjacent
          (removeWord s1 (addWord s1 b1) (addWord_avoids s1 b1))
          (removeWord s1 (addWord s1 w) (addWord_avoids s1 w)) := by
        simpa using hadj
      exact (arr_adjacent_avoidEquiv s1 (addWord s1 b1) (addWord s1 w)
        (addWord_avoids s1 b1) (addWord_avoids s1 w)).mp hleft
    have hfwNotPool : addWord s1 w ∉ projectionPool S := by
      intro hmemP
      have hmemQ0 : addWord s1 w ∈ sliceAt S s0 := by
        rw [hQeq]
        exact hmemP
      have hmemR : removeWord s1 (addWord s1 w) (hQavoid1 _ hmemQ0) ∈
          restrictFinset s1 (sliceAt S s0) hQavoid1 :=
        removeWord_mem_restrictFinset s1 (sliceAt S s0) hQavoid1 hmemQ0
      have hrem : removeWord s1 (addWord s1 w) (hQavoid1 _ hmemQ0) = w := by
        simpa using removeWord_addWord s1 w
      rw [hrem, hQrestrict] at hmemR
      exact hwbox hmemR
    exact ⟨hfwAvoid, hfwNotB0, hadj0, hfwNotPool⟩
  · intro w1 hw1 w2 hw2 heq
    exact addWord_injective s1 heq

lemma sliceBoundary_ge_128_of_box
    (Q : Finset (ArrVertex 10 4)) (s0 : Fin 10)
    (hQavoid0 : ∀ q ∈ Q, Avoids s0 q)
    (Sbox : Fin 4 → Finset (Fin 9))
    (hSbox : ∀ p : Fin 4, (Sbox p).card = 2)
    (hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (Sbox p) (Sbox q))
    (hQrestrict : restrictFinset s0 Q hQavoid0 = boxOf Sbox hSbox hdisj) :
    128 ≤ (sliceBoundary s0 Q).card := by
  rw [sliceBoundary_card_eq_external_neighbors_restrict s0 Q hQavoid0, hQrestrict]
  have hout := outsideBoundary_empty_ge_128 Sbox hSbox hdisj
  have heq : outsideBoundary Sbox hSbox hdisj ∅ =
      extBoundarySet (boxOf Sbox hSbox hdisj) := by
    ext w
    rw [mem_outsideBoundary_iff]
    unfold boxOf
    simp only [extBoundarySet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.sdiff_empty]
    constructor
    · rintro ⟨h1, _, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, h1, h3⟩
  rw [external_neighbors_eq_card_extBoundarySet, ← heq]
  exact hout

/-- Closure of the `(16,10), P=16` box branch under the two slice restrictions:
if the 16-slice restricts to a binary box after deleting either slice symbol,
and the 10-slice restricts to a 10-point subset of that box after deleting
`s1`, then `S` has at least 298 external neighbors. -/
theorem box_slice_state_external_neighbors_ge_298
    (S : Finset (ArrVertex 10 5)) (s0 s1 : Fin 10) (hs01 : s0 ≠ s1)
    (hS : S.card = 26)
    (hs0card : (sliceAt S s0).card = 16)
    (hs1card : (sliceAt S s1).card = 10)
    (hzero : ∀ s : Fin 10, s ≠ s0 → s ≠ s1 → sliceAt S s = ∅)
    (hP : (projectionPool S).card = 16)
    (hQavoid1 : ∀ q ∈ sliceAt S s0, Avoids s1 q)
    (S0 : Fin 4 → Finset (Fin 9))
    (hS0 : ∀ p : Fin 4, (S0 p).card = 2)
    (hdisj0 : ∀ p q : Fin 4, p ≠ q → Disjoint (S0 p) (S0 q))
    (hQrestrict0 : restrictFinset s0 (sliceAt S s0)
      (fun q hq => sliceAt_avoids S s0 hq) = boxOf S0 hS0 hdisj0)
    (S1 : Fin 4 → Finset (Fin 9))
    (hS1 : ∀ p : Fin 4, (S1 p).card = 2)
    (hdisj1 : ∀ p q : Fin 4, p ≠ q → Disjoint (S1 p) (S1 q))
    (hQrestrict1 : restrictFinset s1 (sliceAt S s0) hQavoid1 =
      boxOf S1 hS1 hdisj1)
    (B1 : Finset (ArrVertex 9 4))
    (hBrestrict : restrictFinset s1 (sliceAt S s1)
      (fun q hq => sliceAt_avoids S s1 hq) = B1)
    (hBsub : B1 ⊆ boxOf S1 hS1 hdisj1)
    (hBcard : B1.card = 10) :
    298 ≤ external_neighbors S := by
  have hQeq : sliceAt S s0 = projectionPool S := by
    apply Finset.eq_of_subset_of_card_le (sliceAt_subset_pool S s0)
    rw [hs0card, hP]
  have hQbd : 128 ≤ (sliceBoundary s0 (sliceAt S s0)).card :=
    sliceBoundary_ge_128_of_box (sliceAt S s0) s0
      (fun q hq => sliceAt_avoids S s0 hq)
      S0 hS0 hdisj0 hQrestrict0
  have hle := boxOutsideBoundary_card_le_sliceBdryOutside S s0 s1 hQeq
    hQavoid1 S1 hS1 hdisj1 hQrestrict1 B1 hBrestrict
  have hbox := boxOutsideBoundary_ge_100 S1 hS1 hdisj1 B1 hBsub hBcard
  exact two_slice_external_neighbors_ge_298 S s0 s1 hs01 hS hs0card hs1card
    hzero hP hQbd (by omega)


end

end Arrangement
