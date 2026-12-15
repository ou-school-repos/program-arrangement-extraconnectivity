import Arrangement.PlainRecursionResearch
import Arrangement.A94StateUniquenessResearch
import Mathlib.Data.Fintype.CardEmbedding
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



lemma restrictFinset_subset_of_subset {m k : ℕ} (s : Fin (m + 1))
    (Q1 Q2 : Finset (ArrVertex (m + 1) k))
    (hQ12 : Q1 ⊆ Q2)
    (hQ1 : ∀ q ∈ Q1, Avoids s q) (hQ2 : ∀ q ∈ Q2, Avoids s q) :
    restrictFinset s Q1 hQ1 ⊆ restrictFinset s Q2 hQ2 := by
  intro x hx
  obtain ⟨q, hq, hrem⟩ := exists_of_mem_restrictFinset s Q1 hQ1 hx
  have hq2 := hQ12 hq
  have hmem := removeWord_mem_restrictFinset s Q2 hQ2 hq2
  have hproveq : removeWord s q (hQ2 q hq2) = x := by
    rw [← hrem]
  rw [hproveq] at hmem
  exact hmem

/-- Discharges the binary-box representation of the 16-slice and the
avoided-symbol condition for the second slice slot from the `A(9,4)` profile
bound `external_neighbors ≤ 131`. -/
theorem box_restriction_and_avoid_of_boundary_le131
    (S : Finset (ArrVertex 10 5)) (s0 s1 : Fin 10) (hs01 : s0 ≠ s1)
    (hs0card : (sliceAt S s0).card = 16)
    (hs1card : (sliceAt S s1).card = 10)
    (hP : (projectionPool S).card = 16)
    (hbd : external_neighbors
      (restrictFinset s0 (sliceAt S s0)
        (fun q hq => sliceAt_avoids S s0 hq)) ≤ 131) :
    ∃ (S0 : Fin 4 → Finset (Fin 9))
      (hS0 : ∀ p : Fin 4, (S0 p).card = 2)
      (hdisj0 : ∀ p q : Fin 4, p ≠ q → Disjoint (S0 p) (S0 q)),
      restrictFinset s0 (sliceAt S s0)
          (fun q hq => sliceAt_avoids S s0 hq) = boxOf S0 hS0 hdisj0 ∧
       (∀ q ∈ sliceAt S s0, Avoids s1 q) := by
  let Q0 := sliceAt S s0
  let hQ0avoid : ∀ q ∈ Q0, Avoids s0 q :=
    fun q hq => sliceAt_avoids S s0 hq
  let Q := restrictFinset s0 Q0 hQ0avoid
  have hQcard : Q.card = 16 := by
    dsimp only [Q]
    rw [card_restrictFinset, hs0card]
  have hQeq : Q0 = projectionPool S := by
    apply Finset.eq_of_subset_of_card_le (sliceAt_subset_pool S s0)
    rw [hs0card, hP]
  have hbox := binary_box_of_boundary_le131 Q hQcard hbd
  let S0 : Fin 4 → Finset (Fin 9) := fun p => coordSymbols Q p
  have hS0 : ∀ p : Fin 4, (S0 p).card = 2 := hbox.1
  have hdisj0 : ∀ p q : Fin 4, p ≠ q → Disjoint (S0 p) (S0 q) := hbox.2.1
  have hQmem := hbox.2.2
  have hQbox : Q = boxOf S0 hS0 hdisj0 := by
    rw [boxOf_eq_symbolBox S0 hS0 hdisj0]
    ext v
    simp only [symbolBox, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hQmem v
  let B0 := sliceAt S s1
  have hB0sub : B0 ⊆ Q0 := by
    intro b hb
    have hmemP : b ∈ projectionPool S := sliceAt_subset_pool S s1 hb
    rw [hQeq]
    exact hmemP
  have hBavoid0 : ∀ b ∈ B0, Avoids s0 b :=
    fun b hb => sliceAt_avoids S s0 (hB0sub hb)
  let B' := restrictFinset s0 B0 hBavoid0
  have hB'card : B'.card = 10 := by
    dsimp only [B']
    rw [card_restrictFinset, hs1card]
  have hB'sub : B' ⊆ Q :=
    restrictFinset_subset_of_subset s0 B0 Q0 hB0sub hBavoid0 hQ0avoid
  have hB'subbox : B' ⊆ boxOf S0 hS0 hdisj0 := by
    rw [← hQbox]
    exact hB'sub
  let s1' : Fin 9 := removeSym s0 s1 (Ne.symm hs01)
  have hB'avoid : ∀ b ∈ B', ∀ p : Fin 4, b.val p ≠ s1' := by
    intro x hx p
    obtain ⟨b, hb, hrem⟩ := exists_of_mem_restrictFinset s0 B0 hBavoid0 hx
    have hbAvoid1 : Avoids s1 b := sliceAt_avoids S s1 hb
    have hbEq : addWord s0 x = b := by
      have h := addWord_removeWord s0 b (hBavoid0 b hb)
      rw [hrem] at h
      exact h
    intro hxp
    apply hbAvoid1 p
    have hbval : b.val p = addSym s0 (x.val p) := by
      rw [← hbEq]
      rfl
    rw [hbval, hxp]
    exact addSym_removeSym s0 s1 (Ne.symm hs01)
  have hs1'not : ∀ p : Fin 4, s1' ∉ S0 p :=
    box_avoids_symbol_of_ten_subset S0 hS0 hdisj0 B' s1' hB'subbox hB'card hB'avoid
  have hQavoid1 : ∀ q ∈ sliceAt S s0, Avoids s1 q := by
    intro q0 hq0 p
    have hq0avoid0 : Avoids s0 q0 := hQ0avoid q0 hq0
    let q := removeWord s0 q0 hq0avoid0
    have hqQ : q ∈ Q := by
      dsimp only [Q]
      exact removeWord_mem_restrictFinset s0 Q0 hQ0avoid hq0
    have hqbox : q ∈ boxOf S0 hS0 hdisj0 := by
      rw [← hQbox]
      exact hqQ
    have hqcoord : q.val p ∈ S0 p := by
      have hqbox' := hqbox
      rw [boxOf_eq_symbolBox S0 hS0 hdisj0] at hqbox'
      exact (Finset.mem_filter.mp hqbox').2 p
    have hq0eq : q0 = addWord s0 q := by
      have h := addWord_removeWord s0 q0 hq0avoid0
      exact h.symm
    intro hq0p
    have hq0val : q0.val p = addSym s0 (q.val p) := by
      rw [hq0eq]
      rfl
    have heq' : addSym s0 (q.val p) = s1 := by
      rw [← hq0val]
      exact hq0p
    have hqeqs1' : q.val p = s1' := by
      apply addSym_injective s0
      calc
        addSym s0 (q.val p) = s1 := heq'
        _ = addSym s0 s1' := (addSym_removeSym s0 s1 (Ne.symm hs01)).symm
    exact hs1'not p (hqeqs1' ▸ hqcoord)
  exact ⟨S0, hS0, hdisj0, hQbox, hQavoid1⟩



/-- Reparametrizing a binary box after deleting its other avoided symbol still
gives a binary box. -/
theorem restrict_box_other_symbol
    (S : Finset (ArrVertex 10 5)) (s0 s1 : Fin 10) (hs01 : s0 ≠ s1)
    (hs0card : (sliceAt S s0).card = 16)
    (hQavoid1 : ∀ q ∈ sliceAt S s0, Avoids s1 q)
    (S0 : Fin 4 → Finset (Fin 9))
    (hS0 : ∀ p : Fin 4, (S0 p).card = 2)
    (hdisj0 : ∀ p q : Fin 4, p ≠ q → Disjoint (S0 p) (S0 q))
    (hQbox0 : restrictFinset s0 (sliceAt S s0)
        (fun q hq => sliceAt_avoids S s0 hq) = boxOf S0 hS0 hdisj0) :
    ∃ (S1 : Fin 4 → Finset (Fin 9))
      (hS1 : ∀ p : Fin 4, (S1 p).card = 2)
      (hdisj1 : ∀ p q : Fin 4, p ≠ q → Disjoint (S1 p) (S1 q)),
      restrictFinset s1 (sliceAt S s0) hQavoid1 = boxOf S1 hS1 hdisj1 := by
  let Q0 := sliceAt S s0
  let hQ0avoid0 : ∀ q ∈ Q0, Avoids s0 q :=
    fun q hq => sliceAt_avoids S s0 hq
  let Q := restrictFinset s0 Q0 hQ0avoid0
  let Q1 := restrictFinset s1 Q0 hQavoid1
  have hQ1card : Q1.card = 16 := by
    dsimp only [Q1]
    rw [card_restrictFinset, hs0card]
  let s1' : Fin 9 := removeSym s0 s1 (Ne.symm hs01)
  have hs1'not : ∀ p : Fin 4, s1' ∉ S0 p := by
    intro p hp
    have hp' := mem_S_eq_symAt S0 hS0 p hp
    let b : Bool := if s1' = symAt S0 hS0 p true then true else false
    have hsym_b : symAt S0 hS0 p b = s1' := by
      dsimp only [b]
      split_ifs with h
      · exact h.symm
      · rcases hp' with h0 | h1
        · exact h0.symm
        · exact False.elim (h h1)
    let v0 : Cube4 := fun _ => b
    have hqcoord : (boxWord S0 hS0 hdisj0 v0).val p = s1' := by
      change symAt S0 hS0 p b = s1'
      exact hsym_b
    have hqQbox : boxWord S0 hS0 hdisj0 v0 ∈ boxOf S0 hS0 hdisj0 := by
      unfold boxOf
      exact Finset.mem_image.mpr ⟨v0, Finset.mem_univ _, rfl⟩
    have hqQ : boxWord S0 hS0 hdisj0 v0 ∈ Q := by
      change boxWord S0 hS0 hdisj0 v0 ∈
        restrictFinset s0 (sliceAt S s0) (fun q hq => sliceAt_avoids S s0 hq)
      rw [hQbox0]
      exact hqQbox
    obtain ⟨q0, hq0, hrem⟩ :=
      exists_of_mem_restrictFinset s0 Q0 hQ0avoid0 hqQ
    have hq0eq : q0 = addWord s0 (boxWord S0 hS0 hdisj0 v0) := by
      have h := addWord_removeWord s0 q0 (hQ0avoid0 q0 hq0)
      rw [hrem] at h
      exact h.symm
    have hq0p : q0.val p = s1 := by
      have hval : q0.val p = addSym s0 ((boxWord S0 hS0 hdisj0 v0).val p) := by
        rw [hq0eq]
        rfl
      rw [hval, hqcoord]
      exact addSym_removeSym s0 s1 (Ne.symm hs01)
    exact (hQavoid1 q0 hq0) p hq0p
  let mapSym : Fin 9 → Fin 9 := fun a =>
    if h : addSym s0 a ≠ s1 then removeSym s1 (addSym s0 a) h else 0
  have hcoord : ∀ p : Fin 4, (coordSymbols Q1 p).card ≤ 2 := by
    intro p
    have hsub : coordSymbols Q1 p ⊆ (S0 p).image mapSym := by
      intro x hx
      unfold coordSymbols at hx
      rw [Finset.mem_image] at hx
      obtain ⟨v, hvQ1, rfl⟩ := hx
      unfold Q1 at hvQ1
      obtain ⟨q0, hq0, hremv⟩ :=
        exists_of_mem_restrictFinset s1 Q0 hQavoid1 hvQ1
      have hq0avoid0 : Avoids s0 q0 := hQ0avoid0 q0 hq0
      let q := removeWord s0 q0 hq0avoid0
      have hqQ : q ∈ Q := by
        dsimp only [Q]
        exact removeWord_mem_restrictFinset s0 Q0 hQ0avoid0 hq0
      have hqcoord : q.val p ∈ S0 p := by
        have hqbox := hqQ
        change q ∈ restrictFinset s0 (sliceAt S s0)
          (fun q hq => sliceAt_avoids S s0 hq) at hqbox
        rw [hQbox0] at hqbox
        have hqbox' := hqbox
        rw [boxOf_eq_symbolBox S0 hS0 hdisj0] at hqbox'
        exact (Finset.mem_filter.mp hqbox').2 p
      have hq0eq : q0 = addWord s0 q := by
        have h := addWord_removeWord s0 q0 hq0avoid0
        exact h.symm
      have hvval : v.val p = mapSym (q.val p) := by
        have hq0avoid1 : Avoids s1 q0 := hQavoid1 q0 hq0
        have hvval2 : v.val p = removeSym s1 (q0.val p) (hq0avoid1 p) := by
          have hc := congrArg (fun w : ArrVertex 9 4 => w.val p) hremv
          exact hc.symm
        have hq0val : q0.val p = addSym s0 (q.val p) := by
          rw [hq0eq]
          rfl
        have hadd_ne : addSym s0 (q.val p) ≠ s1 := by
          intro heq
          have hqeqs1' : q.val p = s1' := by
            apply addSym_injective s0
            calc
              addSym s0 (q.val p) = s1 := heq
              _ = addSym s0 s1' := (addSym_removeSym s0 s1 (Ne.symm hs01)).symm
          exact hs1'not p (hqeqs1' ▸ hqcoord)
        have hrm : removeSym s1 (q0.val p) (hq0avoid1 p) =
            removeSym s1 (addSym s0 (q.val p)) hadd_ne :=
          (removeSym_eq_iff s1 (q0.val p) (addSym s0 (q.val p))
            (hq0avoid1 p) hadd_ne).mpr hq0val
        have hmap : mapSym (q.val p) =
            removeSym s1 (addSym s0 (q.val p)) hadd_ne := by
          dsimp only [mapSym]
          rw [dif_pos hadd_ne]
        rw [hmap]
        exact hvval2.trans hrm
      rw [Finset.mem_image]
      exact ⟨q.val p, hqcoord, hvval.symm⟩
    calc
      (coordSymbols Q1 p).card ≤ ((S0 p).image mapSym).card :=
        Finset.card_le_card hsub
      _ ≤ (S0 p).card := Finset.card_image_le
      _ = 2 := hS0 p
  have hbox1 := eq_symbolBox_of_coordSymbols_card_le_two Q1 hQ1card hcoord
  let S1 : Fin 4 → Finset (Fin 9) := fun p => coordSymbols Q1 p
  have hS1 : ∀ p : Fin 4, (S1 p).card = 2 := hbox1.1
  have hdisj1 : ∀ p q : Fin 4, p ≠ q → Disjoint (S1 p) (S1 q) := hbox1.2.1
  have hQ1box : Q1 = boxOf S1 hS1 hdisj1 := by
    rw [boxOf_eq_symbolBox S1 hS1 hdisj1]
    ext v
    simp only [symbolBox, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hbox1.2.2 v
  exact ⟨S1, hS1, hdisj1, hQ1box⟩



/-- Box-branch closure for the `(16,10), P=16` state with all box and
avoided-symbol hypotheses discharged from the `A(9,4)` boundary bound
`|∂Q| ≤ 131`. -/
theorem box_slice_state_of_boundary_le131_ge_298
    (S : Finset (ArrVertex 10 5)) (s0 s1 : Fin 10) (hs01 : s0 ≠ s1)
    (hS : S.card = 26)
    (hs0card : (sliceAt S s0).card = 16)
    (hs1card : (sliceAt S s1).card = 10)
    (hzero : ∀ s : Fin 10, s ≠ s0 → s ≠ s1 → sliceAt S s = ∅)
    (hP : (projectionPool S).card = 16)
    (hbd : external_neighbors
      (restrictFinset s0 (sliceAt S s0)
        (fun q hq => sliceAt_avoids S s0 hq)) ≤ 131) :
    298 ≤ external_neighbors S := by
  obtain ⟨S0, hS0, hdisj0, hQrestrict0, hQavoid1⟩ :=
    box_restriction_and_avoid_of_boundary_le131 S s0 s1 hs01
      hs0card hs1card hP hbd
  obtain ⟨S1, hS1, hdisj1, hQrestrict1⟩ :=
    restrict_box_other_symbol S s0 s1 hs01 hs0card hQavoid1
      S0 hS0 hdisj0 hQrestrict0
  let B1 : Finset (ArrVertex 9 4) :=
    restrictFinset s1 (sliceAt S s1) (fun q hq => sliceAt_avoids S s1 hq)
  have hB1card : B1.card = 10 := by
    dsimp only [B1]
    rw [card_restrictFinset, hs1card]
  have hQeq : sliceAt S s0 = projectionPool S := by
    apply Finset.eq_of_subset_of_card_le (sliceAt_subset_pool S s0)
    rw [hs0card, hP]
  have hB0subQ0 : sliceAt S s1 ⊆ sliceAt S s0 := by
    intro b hb
    rw [hQeq]
    exact sliceAt_subset_pool S s1 hb
  have hB1sub : B1 ⊆ boxOf S1 hS1 hdisj1 := by
    have hsub := restrictFinset_subset_of_subset s1 (sliceAt S s1) (sliceAt S s0)
      hB0subQ0 (fun q hq => sliceAt_avoids S s1 hq) hQavoid1
    rw [hQrestrict1] at hsub
    exact hsub
  exact box_slice_state_external_neighbors_ge_298 S s0 s1 hs01 hS
    hs0card hs1card hzero hP hQavoid1
    S0 hS0 hdisj0 hQrestrict0
    S1 hS1 hdisj1 hQrestrict1
    B1 rfl hB1sub hB1card



def arrEquivEmbedding (n k : ℕ) : ArrVertex n k ≃ (Fin k ↪ Fin n) where
  toFun v := ⟨v.val, v.property⟩
  invFun e := ⟨e, e.injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma card_arrVertex (n k : ℕ) :
    Fintype.card (ArrVertex n k) = Nat.descFactorial n k := by
  rw [Fintype.card_congr (arrEquivEmbedding n k), Fintype.card_embedding_eq]
  simp

lemma checkProfile_94_ten : checkProfile 8 3 10 10 102 phi83 = true := by
  decide

/-- Plain-recursion profile lower bound at `A(9,4), R=10`. -/
lemma profile_94_ten_ge_102 : 102 ≤ boundary_profile 10 9 4 := by
  apply profile_lower_of_check (N := 8) (K := 3) (R := 10)
    (maxSlice := 10) (target := 102) (φ := phi83) phi83_sound checkProfile_94_ten
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega

lemma sliceBdryOutside_card_ge_96
    (S : Finset (ArrVertex 10 5)) (s : Fin 10)
    (hP : (projectionPool S).card = 16)
    (hs : (sliceAt S s).card = 10)
    (hbound : 102 ≤ (sliceBoundary s (sliceAt S s)).card) :
    96 ≤ (sliceBdryOutside S s).card := by
  let Q := sliceAt S s
  let P := projectionPool S
  let B := sliceBoundary s Q
  have hQsub : Q ⊆ P := sliceAt_subset_pool S s
  have hDiff : (P \ Q).card = 6 := by
    have h := Finset.card_sdiff_add_card_eq_card hQsub
    have hP' : P.card = 16 := hP
    have hQ' : Q.card = 10 := hs
    omega
  have hInterSub : (P ∩ B) ⊆ P \ Q := by
    intro x hx
    rw [Finset.mem_inter] at hx
    rw [Finset.mem_sdiff]
    refine ⟨hx.1, ?_⟩
    intro hxQ
    have hxb := mem_sliceBoundary_iff.mp hx.2
    exact hxb.2.1 hxQ
  have hInterCard : (P ∩ B).card ≤ 6 :=
    (Finset.card_le_card hInterSub).trans_eq hDiff
  have hcard : (sliceBdryOutside S s).card = B.card - (P ∩ B).card := by
    dsimp only [sliceBdryOutside, B, P]
    rw [Finset.card_sdiff]
  have hBcard : 102 ≤ B.card := hbound
  omega

/-- Non-box branch of the `(16,10), P=16` slice state: if the restricted
16-slice has boundary at least `132`, the plain `A(9,4)` profile bound gives
at least `102` for the 10-slice and hence at least `96` outside the projection
pool, yielding `70 + 132 + 96 = 298`. -/
theorem nonbox_slice_state_external_neighbors_ge_298
    (S : Finset (ArrVertex 10 5)) (s0 s1 : Fin 10) (hs01 : s0 ≠ s1)
    (hS : S.card = 26)
    (hs0card : (sliceAt S s0).card = 16)
    (hs1card : (sliceAt S s1).card = 10)
    (hzero : ∀ s : Fin 10, s ≠ s0 → s ≠ s1 → sliceAt S s = ∅)
    (hP : (projectionPool S).card = 16)
    (hQbd : 132 ≤ external_neighbors
      (restrictFinset s0 (sliceAt S s0)
        (fun q hq => sliceAt_avoids S s0 hq))) :
    298 ≤ external_neighbors S := by
  have hQboundary : 132 ≤ (sliceBoundary s0 (sliceAt S s0)).card := by
    rw [sliceBoundary_card_eq_external_neighbors_restrict s0 (sliceAt S s0)
      (fun q hq => sliceAt_avoids S s0 hq)]
    exact hQbd
  let B1 : Finset (ArrVertex 9 4) :=
    restrictFinset s1 (sliceAt S s1) (fun q hq => sliceAt_avoids S s1 hq)
  have hB1card : B1.card = 10 := by
    dsimp only [B1]
    rw [card_restrictFinset, hs1card]
  have hB1prof : 102 ≤ external_neighbors B1 :=
    profile_94_ten_ge_102.trans (boundary_profile_le B1 hB1card)
  have hBboundary : 102 ≤ (sliceBoundary s1 (sliceAt S s1)).card := by
    rw [sliceBoundary_card_eq_external_neighbors_restrict s1 (sliceAt S s1)
      (fun q hq => sliceAt_avoids S s1 hq)]
    exact hB1prof
  have hBoutside : 96 ≤ (sliceBdryOutside S s1).card :=
    sliceBdryOutside_card_ge_96 S s1 hP hs1card hBboundary
  rw [two_slice_external_neighbors_eq S s0 s1 hs01 hS hs0card hs1card hzero hP]
  omega



/-- Full closure of the `(16,10), P=16` two-slice state in `A(10,5)`: either
the restricted 16-slice has boundary at most 131 and the binary-box branch
applies, or it has boundary at least 132 and the plain-recursion non-box branch
applies. -/
theorem slice_state_16_10_P16_ge_298
    (S : Finset (ArrVertex 10 5)) (s0 s1 : Fin 10) (hs01 : s0 ≠ s1)
    (hS : S.card = 26)
    (hs0card : (sliceAt S s0).card = 16)
    (hs1card : (sliceAt S s1).card = 10)
    (hzero : ∀ s : Fin 10, s ≠ s0 → s ≠ s1 → sliceAt S s = ∅)
    (hP : (projectionPool S).card = 16) :
    298 ≤ external_neighbors S := by
  by_cases hle : external_neighbors
      (restrictFinset s0 (sliceAt S s0)
        (fun q hq => sliceAt_avoids S s0 hq)) ≤ 131
  · exact box_slice_state_of_boundary_le131_ge_298 S s0 s1 hs01 hS
      hs0card hs1card hzero hP hle
  · have hge : 132 ≤ external_neighbors
        (restrictFinset s0 (sliceAt S s0)
          (fun q hq => sliceAt_avoids S s0 hq)) := by omega
    exact nonbox_slice_state_external_neighbors_ge_298 S s0 s1 hs01 hS
      hs0card hs1card hzero hP hge



def phi94small : ℕ → ℕ
  | 1 => 20
  | 2 => 34
  | 3 => 47
  | 4 => 56
  | 5 => 67
  | 6 => 76
  | 7 => 84
  | 8 => 88
  | 9 => 95
  | 10 => 102
  | 11 => 109
  | 12 => 116
  | 13 => 122
  | 14 => 126
  | 15 => 129
  | 16 => 128
  | _ => 0

def checkAll94small : Bool :=
  (List.range 16).all fun i =>
    let R := i + 1
    checkProfile 8 3 R R (phi94small R) phi83

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma checkAll94small_true : checkAll94small = true := by decide

lemma phi94small_zero_of_gt {a : ℕ} (ha : 16 < a) : phi94small a = 0 := by
  unfold phi94small; split <;> omega

lemma phi94small_lower {R : ℕ} (hR1 : 1 ≤ R) (hR26 : R ≤ 16) :
    phi94small R ≤ boundary_profile R 9 4 := by
  have hmem : R - 1 ∈ List.range 16 := by rw [List.mem_range]; omega
  have hcheck := List.all_eq_true.mp checkAll94small_true (R - 1) hmem
  have hReq : R - 1 + 1 = R := by omega
  rw [hReq] at hcheck
  apply profile_lower_of_check (N := 8) (K := 3) (R := R)
    (maxSlice := R) (target := phi94small R) (φ := phi83) phi83_sound hcheck
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
    omega
  · intro a ha haR; omega

lemma phi94small_sound : ∀ a, 0 < a → phi94small a ≤ boundary_profile a 9 4 := by
  intro a ha
  by_cases ha16 : a ≤ 16
  · exact phi94small_lower (by omega) ha16
  · rw [phi94small_zero_of_gt (by omega)]; exact Nat.zero_le _


theorem plainBound_A10_5_le_external_neighbors
    (S : Finset (ArrVertex 10 5)) (hS : S.card = 26) :
    plainBound 9 4 26 (projectionPool S).card
      (fun s : Fin 10 => (sliceAt S s).card) phi94small ≤ external_neighbors S :=
  plainBound_le_external_neighbors (N := 9) (K := 4) (R := 26)
    S hS rfl phi94small (by intro a ha; exact phi94small_sound a ha)

def target1412 : List ℕ := [14, 12, 0, 0, 0, 0, 0, 0, 0, 0]

lemma plainBound_1412_ge_298 :
    (List.range 13).all (fun i =>
      decide (298 ≤ plainBoundListFull 9 4 26 (14 + i) target1412 phi94small)) = true := by
  decide

/-- The `(14,12)` two-slice state already clears `298` by plain recursion. -/
theorem plain_state_14_12_ge_298
    (S : Finset (ArrVertex 10 5)) (hS : S.card = 26)
    (hpart : sortedSliceList 9 (fun s : Fin 10 => (sliceAt S s).card) = target1412) :
    298 ≤ external_neighbors S := by
  let a : Fin 10 → ℕ := fun s => (sliceAt S s).card
  let P := (projectionPool S).card
  have hPle : P ≤ 26 := by
    dsimp only [P, projectionPool]
    exact (Finset.card_image_le (s := S) (f := projLast)).trans_eq hS
  have hPge : 14 ≤ P := by
    have hmem14 : (14 : ℕ) ∈ sortedSliceList 9 a := by
      rw [hpart]
      simp [target1412]
    rw [mem_sortedSliceList_iff] at hmem14
    obtain ⟨s, hs⟩ := hmem14
    dsimp only [a] at hs
    have hle := Finset.card_le_card (sliceAt_subset_pool S s)
    dsimp only [P]
    omega
  have hmem : P - 14 ∈ List.range 13 := by
    rw [List.mem_range]
    omega
  have hcheck := List.all_eq_true.mp plainBound_1412_ge_298 (P - 14) hmem
  have hPsub : 14 + (P - 14) = P := by omega
  rw [hPsub] at hcheck
  have hge : 298 ≤ plainBoundListFull 9 4 26 P target1412 phi94small := by
    simpa using hcheck
  have hplainEq : plainBound 9 4 26 P a phi94small =
      plainBoundListFull 9 4 26 P target1412 phi94small := by
    dsimp only [a]
    rw [plainBound_eq_listFull, ← hpart]
    exact (plainBoundListFull_perm 9 4 26 P phi94small
      (sortedSliceList_perm 9 (fun s : Fin 10 => (sliceAt S s).card))).symm
  have hplain := plainBound_A10_5_le_external_neighbors S hS
  dsimp only [a, P] at hplainEq
  rw [hplainEq] at hplain
  exact hge.trans hplain


def target1511 : List ℕ := [15, 11, 0, 0, 0, 0, 0, 0, 0, 0]

lemma plainBound_1511_ge_298 :
    (List.range 12).all (fun i =>
      decide (298 ≤ plainBoundListFull 9 4 26 (15 + i) target1511 phi94small)) = true := by
  decide

/-- The `(15,11)` two-slice state also clears `298` by plain recursion. -/
theorem plain_state_15_11_ge_298
    (S : Finset (ArrVertex 10 5)) (hS : S.card = 26)
    (hpart : sortedSliceList 9 (fun s : Fin 10 => (sliceAt S s).card) = target1511) :
    298 ≤ external_neighbors S := by
  let a : Fin 10 → ℕ := fun s => (sliceAt S s).card
  let P := (projectionPool S).card
  have hPle : P ≤ 26 := by
    dsimp only [P, projectionPool]
    exact (Finset.card_image_le (s := S) (f := projLast)).trans_eq hS
  have hPge : 15 ≤ P := by
    have hmem15 : (15 : ℕ) ∈ sortedSliceList 9 a := by
      rw [hpart]
      simp [target1511]
    rw [mem_sortedSliceList_iff] at hmem15
    obtain ⟨s, hs⟩ := hmem15
    dsimp only [a] at hs
    have hle := Finset.card_le_card (sliceAt_subset_pool S s)
    dsimp only [P]
    omega
  have hmem : P - 15 ∈ List.range 12 := by
    rw [List.mem_range]
    omega
  have hcheck := List.all_eq_true.mp plainBound_1511_ge_298 (P - 15) hmem
  have hPsub : 15 + (P - 15) = P := by omega
  rw [hPsub] at hcheck
  have hge : 298 ≤ plainBoundListFull 9 4 26 P target1511 phi94small := by
    simpa using hcheck
  have hplainEq : plainBound 9 4 26 P a phi94small =
      plainBoundListFull 9 4 26 P target1511 phi94small := by
    dsimp only [a]
    rw [plainBound_eq_listFull, ← hpart]
    exact (plainBoundListFull_perm 9 4 26 P phi94small
      (sortedSliceList_perm 9 (fun s : Fin 10 => (sliceAt S s).card))).symm
  have hplain := plainBound_A10_5_le_external_neighbors S hS
  dsimp only [a, P] at hplainEq
  rw [hplainEq] at hplain
  exact hge.trans hplain

end
end Arrangement
