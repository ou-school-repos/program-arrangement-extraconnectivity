import Arrangement.SliceIdentityResearch
import Arrangement.SliceArithmeticResearch
import Arrangement.Capstone
import Mathlib.Tactic

/-!
# Plain slice recursion in Lean

This module connects the exact slice identity to the plain-recursion lower
bound.  It proves:

* restriction to the alphabet avoiding a symbol `s` is graph-isomorphic to
  `A(n-1,k)`;
* the slice boundary in `A(n,k)` therefore dominates the profile bound for
  the restricted slice;
* the projection-word incidence budget `∑ f_s = k P` turns the slice identity
  into the closed-form plain recursion bound.
-/

namespace Arrangement
open Finset

noncomputable section
open Classical

variable {n k : ℕ}

/-! ## Removing a symbol from the alphabet -/

section AvoidEquiv

variable {m k : ℕ}

/-- Insert `s` into the alphabet of `A(m,k)` and avoid the removed symbol. -/
def addSym (s : Fin (m + 1)) (x : Fin m) : Fin (m + 1) := s.succAbove x

/-- Remove an absent symbol `s` from a symbol in the remaining alphabet. -/
def removeSym (s : Fin (m + 1)) (x : Fin (m + 1)) (hx : x ≠ s) : Fin m :=
  Classical.choose (Fin.exists_succAbove_eq hx)

lemma addSym_ne (s : Fin (m + 1)) (x : Fin m) : addSym s x ≠ s :=
  Fin.succAbove_ne s x

lemma removeSym_addSym (s : Fin (m + 1)) (x : Fin m) :
    removeSym s (addSym s x) (addSym_ne s x) = x :=
  Fin.succAbove_right_injective (by
    unfold addSym removeSym
    exact Classical.choose_spec (Fin.exists_succAbove_eq (addSym_ne s x)))

lemma addSym_removeSym (s : Fin (m + 1)) (x : Fin (m + 1)) (hx : x ≠ s) :
    addSym s (removeSym s x hx) = x := by
  unfold removeSym addSym
  exact Classical.choose_spec (Fin.exists_succAbove_eq hx)

lemma addSym_injective (s : Fin (m + 1)) : Function.Injective (addSym s) :=
  Fin.succAbove_right_injective

/-- Map a word avoiding `s` to a word over the alphabet of size `m`. -/
def removeWord (s : Fin (m + 1)) (w : ArrVertex (m + 1) k) (hw : Avoids s w) :
    ArrVertex m k :=
  ⟨fun i => removeSym s (w.1 i) (hw i), by
    intro i j hij
    apply w.2
    have hij' : removeSym s (w.val i) (hw i) = removeSym s (w.val j) (hw j) := hij
    calc
      w.val i = addSym s (removeSym s (w.val i) (hw i)) :=
        (addSym_removeSym s (w.val i) (hw i)).symm
      _ = addSym s (removeSym s (w.val j) (hw j)) := by rw [hij']
      _ = w.val j := addSym_removeSym s (w.val j) (hw j)⟩

/-- Add the missing alphabet symbol `s` back to every coordinate. -/
def addWord (s : Fin (m + 1)) (v : ArrVertex m k) : ArrVertex (m + 1) k :=
  ⟨fun i => addSym s (v.1 i), by
    intro i j hij
    exact v.2 (addSym_injective s hij)⟩

@[simp] lemma addWord_avoids (s : Fin (m + 1)) (v : ArrVertex m k) :
    Avoids s (addWord s v) := by
  intro i hi
  exact addSym_ne s (v.1 i) hi

@[simp] lemma removeWord_addWord (s : Fin (m + 1)) (v : ArrVertex m k) :
    removeWord s (addWord s v) (addWord_avoids s v) = v := by
  apply Subtype.ext
  funext i
  simp only [removeWord, addWord]
  exact removeSym_addSym s (v.1 i)

@[simp] lemma addWord_removeWord (s : Fin (m + 1)) (w : ArrVertex (m + 1) k)
    (hw : Avoids s w) :
    addWord s (removeWord s w hw) = w := by
  apply Subtype.ext
  funext i
  simp only [addWord, removeWord]
  exact addSym_removeSym s (w.1 i) (hw i)

/-- Alphabet-restriction equivalence between words avoiding `s` and `A(m,k)`. -/
def avoidEquiv (s : Fin (m + 1)) : {w : ArrVertex (m + 1) k // Avoids s w} ≃ ArrVertex m k where
  toFun w := removeWord s w.1 w.2
  invFun v := ⟨addWord s v, addWord_avoids s v⟩
  left_inv w := by
    apply Subtype.ext
    exact addWord_removeWord s w.1 w.2
  right_inv v := removeWord_addWord s v

lemma removeSym_eq_iff (s : Fin (m + 1)) (x y : Fin (m + 1))
    (hx : x ≠ s) (hy : y ≠ s) :
    removeSym s x hx = removeSym s y hy ↔ x = y := by
  constructor
  · intro h
    have h' := congrArg (addSym s) h
    rw [addSym_removeSym s x hx, addSym_removeSym s y hy] at h'
    exact h'
  · intro h
    subst h
    rfl

/-- The equivalence preserves adjacency. -/
lemma arr_adjacent_avoidEquiv (s : Fin (m + 1)) (u v : ArrVertex (m + 1) k)
    (hu : Avoids s u) (hv : Avoids s v) :
    arr_adjacent (removeWord s u hu) (removeWord s v hv) ↔ arr_adjacent u v := by
  have hcoord : ∀ i : Fin k,
      ((removeWord s u hu).val i ≠ (removeWord s v hv).val i) ↔
        (u.val i ≠ v.val i) := by
    intro i
    show removeSym s (u.val i) (hu i) ≠ removeSym s (v.val i) (hv i) ↔
      u.val i ≠ v.val i
    exact not_congr (removeSym_eq_iff s (u.val i) (v.val i) (hu i) (hv i))
  have hfilter :
      Finset.univ.filter (fun i : Fin k =>
        (removeWord s u hu).val i ≠ (removeWord s v hv).val i) =
      Finset.univ.filter (fun i : Fin k => u.val i ≠ v.val i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcoord i
  unfold arr_adjacent
  rw [hfilter]

end AvoidEquiv

/-! ## Slice boundary dominates the restricted profile -/

/-- Restrict a finset of words all avoiding `s` to `A(m,k)`. -/
def restrictFinset {m : ℕ} (s : Fin (m + 1)) (Q : Finset (ArrVertex (m + 1) k))
    (hQ : ∀ q ∈ Q, Avoids s q) : Finset (ArrVertex m k) :=
  Q.attach.image (fun q => removeWord s q.1 (hQ q.1 q.2))

lemma card_restrictFinset {m : ℕ} (s : Fin (m + 1))
    (Q : Finset (ArrVertex (m + 1) k)) (hQ : ∀ q ∈ Q, Avoids s q) :
    (restrictFinset s Q hQ).card = Q.card := by
  unfold restrictFinset
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have hsub : (⟨a.1, hQ a.1 a.2⟩ : {w : ArrVertex (m + 1) k // Avoids s w}) =
        ⟨b.1, hQ b.1 b.2⟩ := by
      apply (avoidEquiv (k := k) s).injective
      exact hab
    have hval : a.1 = b.1 := by
      simpa using congrArg (fun q : {w : ArrVertex (m + 1) k // Avoids s w} => q.1) hsub
    exact Subtype.ext hval


/-! ## Slice boundary is the external boundary of the restricted slice -/

/-- External boundary as a finset. -/
def extBoundarySet {n k : ℕ} (V : Finset (ArrVertex n k)) : Finset (ArrVertex n k) :=
  Finset.univ.filter (fun w => w ∉ V ∧ ∃ v ∈ V, arr_adjacent v w)

lemma external_neighbors_eq_card_extBoundarySet {n k : ℕ}
    (V : Finset (ArrVertex n k)) :
    external_neighbors V = (extBoundarySet V).card := rfl

lemma mem_sliceBoundary_iff {n k : ℕ} {s : Fin n}
    {Q : Finset (ArrVertex n k)} {w : ArrVertex n k} :
    w ∈ sliceBoundary s Q ↔
      Avoids s w ∧ w ∉ Q ∧ ∃ q ∈ Q, arr_adjacent q w := by
  simp [sliceBoundary]

lemma sliceBoundary_card_eq_external_neighbors_restrict {m k : ℕ}
    (s : Fin (m + 1)) (Q : Finset (ArrVertex (m + 1) k))
    (hQ : ∀ q ∈ Q, Avoids s q) :
    (sliceBoundary s Q).card =
      external_neighbors (restrictFinset s Q hQ) := by
  classical
  rw [external_neighbors_eq_card_extBoundarySet]
  let R := restrictFinset s Q hQ
  refine Finset.card_bij
    (fun w hw => removeWord s w (mem_sliceBoundary_iff.mp hw).1) ?_ ?_ ?_
  · intro w hw
    have hwb := mem_sliceBoundary_iff.mp hw
    obtain ⟨havoid, hwQ, q, hqQ, hadj⟩ := hwb
    unfold extBoundarySet
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro hmem
      unfold restrictFinset at hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨q', hq', heq⟩ := hmem
      have hval := congrArg (fun v : ArrVertex m k => addWord s v) heq
      rw [addWord_removeWord s w havoid] at hval
      have hwq : w = q'.1 := by
        rw [← hval]
        exact addWord_removeWord s q'.1 (hQ q'.1 q'.2)
      exact hwQ (hwq ▸ q'.2)
    · refine ⟨removeWord s q (hQ q hqQ), ?_, ?_⟩
      · unfold restrictFinset
        rw [Finset.mem_image]
        exact ⟨⟨q, hqQ⟩, by simp, by rfl⟩
      · rw [arr_adjacent_avoidEquiv s q w (hQ q hqQ) havoid]
        exact hadj
  · intro w1 hw1 w2 hw2 heq
    have h1 := (mem_sliceBoundary_iff.mp hw1).1
    have h2 := (mem_sliceBoundary_iff.mp hw2).1
    have h' := congrArg (fun v : ArrVertex m k => addWord s v) heq
    rw [addWord_removeWord s w1 h1, addWord_removeWord s w2 h2] at h'
    exact h'
  · intro b hb
    have hb' := (Finset.mem_filter.mp hb).2
    obtain ⟨hbR, y, hyR, hadj⟩ := hb'
    let w := addWord s b
    have hwAvoids : Avoids s w := addWord_avoids s b
    have hwNotQ : w ∉ Q := by
      intro hwQ
      apply hbR
      unfold restrictFinset
      rw [Finset.mem_image]
      refine ⟨⟨w, hwQ⟩, by simp, ?_⟩
      change removeWord s w (hQ w hwQ) = b
      exact removeWord_addWord s b
    have hwAdj : ∃ q ∈ Q, arr_adjacent q w := by
      have hyR' : y ∈ restrictFinset s Q hQ := hyR
      unfold restrictFinset at hyR'
      rw [Finset.mem_image] at hyR'
      obtain ⟨q', hq', heq⟩ := hyR'
      refine ⟨q'.1, q'.2, ?_⟩
      have hqAvoid : Avoids s q'.1 := hQ q'.1 q'.2
      have heq' : removeWord s q'.1 hqAvoid = y := heq
      have hwAvoid' : Avoids s w := addWord_avoids s b
      apply (arr_adjacent_avoidEquiv s q'.1 w hqAvoid hwAvoid').mp
      have hb_rem : removeWord s w hwAvoid' = b := removeWord_addWord s b
      rw [heq', hb_rem]
      exact hadj
    refine ⟨w, mem_sliceBoundary_iff.mpr ⟨hwAvoids, hwNotQ, hwAdj⟩, ?_⟩
    exact removeWord_addWord s b

/-! ## Projection-word incidences -/

/-- The set of symbols appearing in a word. -/
def wordSymbols {n k : ℕ} (w : ArrVertex n k) : Finset (Fin n) :=
  Finset.univ.image (fun i : Fin k => w.val i)

lemma card_wordSymbols {n k : ℕ} (w : ArrVertex n k) :
    (wordSymbols w).card = k := by
  unfold wordSymbols
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact w.2 hij

lemma mem_wordSymbols {n k : ℕ} {w : ArrVertex n k} {s : Fin n} :
    s ∈ wordSymbols w ↔ ∃ i : Fin k, w.val i = s := by
  simp [wordSymbols]

/-- Number of projection-pool words that use symbol `s`. -/
def symbolIncidence {n k : ℕ} (S : Finset (ArrVertex n (k + 1))) (s : Fin n) : ℕ :=
  ((projectionPool S).filter (fun w => s ∈ wordSymbols w)).card

/-- Number of projection-pool words avoiding symbol `s`. -/
def symbolAvoidCount {n k : ℕ} (S : Finset (ArrVertex n (k + 1))) (s : Fin n) : ℕ :=
  ((projectionPool S).filter (fun w => Avoids s w)).card

lemma symbolIncidence_add_avoid {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1))) (s : Fin n) :
    symbolIncidence S s + symbolAvoidCount S s = (projectionPool S).card := by
  classical
  unfold symbolIncidence symbolAvoidCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext w
    constructor
    · intro hw
      rw [Finset.mem_union] at hw
      rcases hw with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    · intro hw
      rw [Finset.mem_union]
      by_cases h : s ∈ wordSymbols w
      · left
        exact Finset.mem_filter.mpr ⟨hw, h⟩
      · right
        have havoid : Avoids s w := by
          intro i hi
          apply h
          rw [mem_wordSymbols]
          exact ⟨i, hi⟩
        exact Finset.mem_filter.mpr ⟨hw, havoid⟩
  · rw [Finset.disjoint_left]
    intro w h1 h2
    have huse := (Finset.mem_filter.mp h1).2
    have havoid := (Finset.mem_filter.mp h2).2
    rw [mem_wordSymbols] at huse
    obtain ⟨i, hi⟩ := huse
    exact havoid i hi

lemma sum_symbolIncidence {n k : ℕ} (S : Finset (ArrVertex n (k + 1))) :
    (∑ s : Fin n, symbolIncidence S s) = k * (projectionPool S).card := by
  classical
  unfold symbolIncidence
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ w ∈ projectionPool S,
      (∑ s : Fin n, if s ∈ wordSymbols w then 1 else 0) = k := by
    intro w _
    rw [← Finset.card_filter]
    have : (Finset.univ.filter (fun s : Fin n => s ∈ wordSymbols w)) = wordSymbols w := by
      ext s; simp
    rw [this, card_wordSymbols]
  calc
    (∑ w ∈ projectionPool S, ∑ s : Fin n, if s ∈ wordSymbols w then 1 else 0)
        = ∑ _w ∈ projectionPool S, k := Finset.sum_congr rfl hinner
    _ = k * (projectionPool S).card := by
      rw [Finset.sum_const, Nat.mul_comm]
      simp

lemma sliceAt_subset_pool {n k : ℕ} (S : Finset (ArrVertex n (k + 1))) (s : Fin n) :
    sliceAt S s ⊆ projectionPool S := by
  intro q hq
  obtain ⟨v, hv, _, rfl⟩ := mem_sliceAt.mp hq
  exact mem_projectionPool.mpr ⟨v, hv, rfl⟩

lemma sliceAt_avoids {n k : ℕ} (S : Finset (ArrVertex n (k + 1))) (s : Fin n)
    {q : ArrVertex n k} (hq : q ∈ sliceAt S s) : Avoids s q := by
  obtain ⟨v, hv, hlast, rfl⟩ := mem_sliceAt.mp hq
  have havoid := avoids_iff_appendLast_projLast v
  -- v = appendLast (projLast v) (lastSym v) avoids its last symbol
  have hlen : lastSym v = s := hlast
  simpa [hlen] using havoid

lemma sliceAt_subset_avoidFilter {n k : ℕ} (S : Finset (ArrVertex n (k + 1)))
    (s : Fin n) :
    sliceAt S s ⊆ (projectionPool S).filter (fun w => Avoids s w) := by
  intro q hq
  exact Finset.mem_filter.mpr ⟨sliceAt_subset_pool S s hq, sliceAt_avoids S s hq⟩

lemma sliceSize_le_avoidCount {n k : ℕ} (S : Finset (ArrVertex n (k + 1)))
    (s : Fin n) :
    (sliceAt S s).card ≤ symbolAvoidCount S s :=
  Finset.card_le_card (sliceAt_subset_avoidFilter S s)

lemma incidence_le_avoidCapacity {n k : ℕ} (S : Finset (ArrVertex n (k + 1)))
    (s : Fin n) :
    symbolIncidence S s ≤ (projectionPool S).card - (sliceAt S s).card := by
  have h1 := symbolIncidence_add_avoid S s
  have h2 := sliceSize_le_avoidCount S s
  omega

/-- Arithmetic residual domination for one slice. -/
lemma slice_residual_le_sliceBdryOutside {n k : ℕ} {s : Fin n}
    {S : Finset (ArrVertex n (k + 1))} {P phi_s : ℕ}
    (hP : P = (projectionPool S).card)
    (hphi : phi_s ≤ (sliceBoundary s (sliceAt S s)).card) :
    slice_residual phi_s P (sliceAt S s).card (symbolIncidence S s) P ≤
      (sliceBdryOutside S s).card := by
  subst P
  let Q := sliceAt S s
  let B := sliceBoundary s Q
  let Pset := projectionPool S
  let A := Q.card
  let f := symbolIncidence S s
  have hfcap : f ≤ (projectionPool S).card - A :=
    incidence_le_avoidCapacity S s
  have hBcard : B.card = (sliceBdryOutside S s).card + (B ∩ Pset).card := by
    have hdisj : Disjoint (B \ Pset) (B ∩ Pset) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    have hunion : (B \ Pset) ∪ (B ∩ Pset) = B := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    conv_lhs => rw [← hunion]
    rw [Finset.card_union_of_disjoint hdisj]
    rfl
  have hinter_le : (B ∩ Pset).card ≤ (projectionPool S).card - f - A := by
    have hsubset : B ∩ Pset ⊆ (Pset.filter (fun w => Avoids s w)) \ Q := by
      intro w hw
      have hwb := (Finset.mem_inter.mp hw).1
      have hwP := (Finset.mem_inter.mp hw).2
      have hb := mem_sliceBoundary_iff.mp hwb
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_filter.mpr ⟨hwP, hb.1⟩, hb.2.1⟩
    have hcardle := Finset.card_le_card hsubset
    have hsubQ : Q ⊆ Pset.filter (fun w => Avoids s w) := sliceAt_subset_avoidFilter S s
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsubQ
    have hcount : (Pset.filter (fun w => Avoids s w)).card = symbolAvoidCount S s := by
      dsimp only [Pset, symbolAvoidCount]
    have hfval : f = symbolIncidence S s := rfl
    have h := symbolIncidence_add_avoid S s
    have hA : A = Q.card := rfl
    have hcardAvoid : (Pset.filter (fun w => Avoids s w)).card =
        (projectionPool S).card - f := by
      omega
    have hdiffcard : ((Pset.filter (fun w => Avoids s w)) \ Q).card =
        (projectionPool S).card - f - A := by
      omega
    omega
  have hBdef : B.card = (sliceBoundary s (sliceAt S s)).card := rfl
  have hBphi : phi_s ≤ B.card := hphi
  have hBcard' : (sliceBoundary s (sliceAt S s)).card =
      (sliceBdryOutside S s).card + (B ∩ Pset).card := hBcard
  have hinter' : (B ∩ Pset).card ≤ (projectionPool S).card - f - A := hinter_le
  have hA : A = (sliceAt S s).card := rfl
  have hfval : f = symbolIncidence S s := rfl
  have hphi_le : phi_s ≤
      (sliceBdryOutside S s).card + (B ∩ Pset).card := by
    omega
  have hAle : A ≤ (projectionPool S).card := by
    change (sliceAt S s).card ≤ (projectionPool S).card
    exact Finset.card_le_card (sliceAt_subset_pool S s)
  have hfacap : f + A ≤ (projectionPool S).card := by
    have hf' : f ≤ (projectionPool S).card - (sliceAt S s).card := by
      rw [← hA]
      exact hfcap
    omega
  have h1 : phi_s + A + f - (projectionPool S).card ≤
      (sliceBdryOutside S s).card := by
    omega
  have h2 : phi_s - (projectionPool S).card ≤
      (sliceBdryOutside S s).card := by
    omega
  unfold slice_residual
  omega


/-! ## Plain recursion bound -/

/-- Lower bound on a slice boundary from the restricted profile at `A(N,K)`. -/
lemma profile_le_sliceBoundary {N K : ℕ} (s : Fin (N + 1))
    (Q : Finset (ArrVertex (N + 1) K)) (hQ : ∀ q ∈ Q, Avoids s q) :
    boundary_profile Q.card N K ≤ (sliceBoundary s Q).card := by
  rw [sliceBoundary_card_eq_external_neighbors_restrict s Q hQ]
  exact boundary_profile_le (restrictFinset s Q hQ) (card_restrictFinset s Q hQ)

/-- Closed-form plain recursion bound for a slice size vector `a` and a
profile lower-bound function `φ`. -/
def plainBound (N K R P : ℕ) (a : Fin (N + 1) → ℕ) (φ : ℕ → ℕ) : ℕ :=
  let phi : Fin (N + 1) → ℕ := fun s => if a s = 0 then 0 else φ (a s)
  (N + 1 - K) * P - R +
    (∑ s : Fin (N + 1), slice_residual_base (phi s) P (a s) P) +
    max 0 (K * P -
      ∑ s : Fin (N + 1), slice_residual_useful (phi s) P (a s)
        (slice_residual_base (phi s) P (a s) P))

/-- Plain-recursion soundness: if `φ` bounds the profile profile at `A(N,K)`,
then `plainBound` bounds the external boundary in `A(N+1,K+1)`. -/
theorem plainBound_le_external_neighbors {N K R P : ℕ}
    (S : Finset (ArrVertex (N + 1) (K + 1)))
    (hS : S.card = R)
    (hP : P = (projectionPool S).card)
    (φ : ℕ → ℕ)
    (hφ : ∀ a, 0 < a → φ a ≤ boundary_profile a N K) :
    plainBound N K R P (fun s => (sliceAt S s).card) φ ≤
      external_neighbors S := by
  subst P
  let a : Fin (N + 1) → ℕ := fun s => (sliceAt S s).card
  let f : Fin (N + 1) → ℕ := fun s => symbolIncidence S s
  let phi : Fin (N + 1) → ℕ := fun s => if a s = 0 then 0 else φ (a s)
  have hf : ∀ s, f s ≤ (projectionPool S).card - a s := by
    intro s
    exact incidence_le_avoidCapacity S s
  have hquota : K * (projectionPool S).card ≤ ∑ s, f s := by
    rw [sum_symbolIncidence S]
  have hsum_res := sum_slice_residual_lower_bound
    (phi := phi) (P := fun _ => (projectionPool S).card)
    (a := a) (f := f) (cap := fun _ => (projectionPool S).card)
    (q := K * (projectionPool S).card) hf hquota
  have hsum_le :
      (∑ s : Fin (N + 1),
        slice_residual (phi s) (projectionPool S).card (a s) (f s)
          (projectionPool S).card) ≤
      ∑ s : Fin (N + 1), (sliceBdryOutside S s).card := by
    apply Finset.sum_le_sum
    intro s _
    have hphi_s : phi s ≤ (sliceBoundary s (sliceAt S s)).card := by
      dsimp only [phi, a]
      by_cases ha0 : (sliceAt S s).card = 0
      · simp [ha0]
      · simp only [ha0, ↓reduceIte]
        have hpos : 0 < (sliceAt S s).card := Nat.pos_of_ne_zero ha0
        have hprof := hφ (sliceAt S s).card hpos
        have hprof' := profile_le_sliceBoundary s (sliceAt S s)
          (fun q hq => sliceAt_avoids S s hq)
        exact hprof.trans hprof'
    exact slice_residual_le_sliceBdryOutside (s := s) (S := S) (P := (projectionPool S).card)
      (phi_s := phi s) rfl hphi_s
  have hid := slice_identity S
  rw [hS] at hid
  dsimp only [plainBound]
  change (N + 1 - K) * (projectionPool S).card - R +
      (∑ s : Fin (N + 1),
        slice_residual_base (phi s) (projectionPool S).card (a s)
          (projectionPool S).card) +
      max 0 (K * (projectionPool S).card -
        ∑ s : Fin (N + 1),
          slice_residual_useful (phi s) (projectionPool S).card (a s)
            (slice_residual_base (phi s) (projectionPool S).card (a s)
              (projectionPool S).card)) ≤ external_neighbors S
  omega

end

end Arrangement
