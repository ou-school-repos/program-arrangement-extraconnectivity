import Arrangement.ArrDefs
import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Generic slice identity for arrangement graphs

Definitions and the exact decomposition of the external boundary by the last
coordinate slice.  Vertices live in `A(n, k+1)`; projections delete the last
coordinate and live in `A(n, k)`.
-/

namespace Arrangement
open Finset

noncomputable section
open Classical

variable {n k : ℕ}

/-- Delete the last coordinate. -/
def projLast (v : ArrVertex n (k + 1)) : ArrVertex n k :=
  ⟨fun i => v.1 i.castSucc, by
    intro i j hij
    have h := v.2 hij
    exact Fin.castSucc_inj.mp h⟩

/-- Last coordinate symbol. -/
def lastSym (v : ArrVertex n (k + 1)) : Fin n := v.1 (Fin.last k)

/-- A projection word avoids symbol `s`. -/
def Avoids (s : Fin n) (w : ArrVertex n k) : Prop :=
  ∀ i, w.1 i ≠ s

/-- Extend a length-`k` word by a final symbol not already present. -/
def appendLast (w : ArrVertex n k) (s : Fin n) (hs : Avoids s w) :
    ArrVertex n (k + 1) :=
  ⟨Fin.lastCases s (fun i => w.1 i), by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j =>
            have hjs : s = w.1 j := by
              simpa using hij
            exact False.elim (hs j hjs.symm)
    | cast i =>
        induction j using Fin.lastCases with
        | last =>
            have his : w.1 i = s := by
              simpa using hij
            exact False.elim (hs i his)
        | cast j =>
            exact congrArg Fin.castSucc (w.2 (by simpa using hij))⟩

@[simp] lemma projLast_appendLast (w : ArrVertex n k) (s : Fin n)
    (hs : Avoids s w) : projLast (appendLast w s hs) = w := by
  apply Subtype.ext
  funext i
  simp [projLast, appendLast]

@[simp] lemma lastSym_appendLast (w : ArrVertex n k) (s : Fin n)
    (hs : Avoids s w) : lastSym (appendLast w s hs) = s := by
  simp [lastSym, appendLast]

@[simp] lemma appendLast_castSucc (w : ArrVertex n k) (s : Fin n)
    (hs : Avoids s w) (i : Fin k) :
    (appendLast w s hs).1 i.castSucc = w.1 i := by
  simp [appendLast]

@[simp] lemma appendLast_lastVal (w : ArrVertex n k) (s : Fin n)
    (hs : Avoids s w) :
    (appendLast w s hs).1 (Fin.last k) = s := by
  simp [appendLast]

lemma avoids_lastSym_of_proj_eq {v w : ArrVertex n (k + 1)}
    (h : projLast v = projLast w) : Avoids (lastSym v) (projLast w) := by
  intro i hi
  have hproj : (projLast v).1 i = (projLast w).1 i := by
    rw [h]
  have heq : v.1 i.castSucc = v.1 (Fin.last k) := by
    calc
      v.1 i.castSucc = (projLast v).1 i := rfl
      _ = (projLast w).1 i := hproj
      _ = lastSym v := hi
      _ = v.1 (Fin.last k) := rfl
  exact (ne_of_lt (Fin.castSucc_lt_last i)) (v.2 heq)

lemma avoids_iff_appendLast_projLast (v : ArrVertex n (k + 1)) :
    Avoids (lastSym v) (projLast v) := by
  intro i hi
  have hvi : v.1 i.castSucc = (projLast v).1 i := rfl
  have hlast : lastSym v = v.1 (Fin.last k) := rfl
  have : v.1 i.castSucc = v.1 (Fin.last k) := by
    rw [hvi, hi, hlast]
  exact (ne_of_lt (Fin.castSucc_lt_last i)) (v.2 this)

lemma appendLast_projLast (v : ArrVertex n (k + 1)) :
    appendLast (projLast v) (lastSym v) (avoids_iff_appendLast_projLast v) = v := by
  apply Subtype.ext
  funext i
  induction i using Fin.lastCases with
  | last => simp [appendLast, lastSym]
  | cast i => simp [appendLast, projLast]

lemma appendLast_proof_irrel (w : ArrVertex n k) (s : Fin n)
    (h₁ h₂ : Avoids s w) : appendLast w s h₁ = appendLast w s h₂ := by
  apply Subtype.ext
  funext i
  induction i using Fin.lastCases with
  | last => simp [appendLast]
  | cast i => simp [appendLast]

/-- Projection pool of a set. -/
def projectionPool (S : Finset (ArrVertex n (k + 1))) : Finset (ArrVertex n k) :=
  S.image projLast

/-- Slice at final symbol `s`. -/
def sliceAt (S : Finset (ArrVertex n (k + 1))) (s : Fin n) : Finset (ArrVertex n k) :=
  (S.filter (fun v => lastSym v = s)).image projLast

/-- Boundary of a slice inside the alphabet avoiding `s`. -/
def sliceBoundary (s : Fin n) (Q : Finset (ArrVertex n k)) : Finset (ArrVertex n k) :=
  Finset.univ.filter (fun w => Avoids s w ∧ w ∉ Q ∧ ∃ q ∈ Q, arr_adjacent q w)

/-- External boundary set in `A(n, k+1)`. -/
def extSet (S : Finset (ArrVertex n (k + 1))) : Finset (ArrVertex n (k + 1)) :=
  Finset.univ.filter (fun w => w ∉ S ∧ ∃ v ∈ S, arr_adjacent v w)

lemma external_neighbors_eq_card_extSet (S : Finset (ArrVertex n (k + 1))) :
    external_neighbors S = (extSet S).card := rfl

lemma arr_adjacent_symm {u v : ArrVertex n k} (h : arr_adjacent u v) :
    arr_adjacent v u := by
  unfold arr_adjacent at *
  simpa [ne_comm] using h

/-- Equal projections with distinct last symbols are adjacent. -/
lemma arr_adjacent_of_projLast_eq_of_lastSym_ne {u v : ArrVertex n (k + 1)}
    (hp : projLast u = projLast v) (hl : lastSym u ≠ lastSym v) :
    arr_adjacent u v := by
  unfold arr_adjacent
  have hfilter : Finset.univ.filter (fun p : Fin (k + 1) => u.1 p ≠ v.1 p)
      = {Fin.last k} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hne
      induction p using Fin.lastCases with
      | last => rfl
      | cast i =>
          apply False.elim
          apply hne
          have := congrArg (fun x : ArrVertex n k => x.1 i) hp
          exact this
    · intro hp'
      rw [hp']
      exact hl
  rw [hfilter]
  simp

lemma lastSym_eq_of_projLast_eq_of_not_adj {u v : ArrVertex n (k + 1)}
    (hp : projLast u = projLast v) (hna : ¬ arr_adjacent u v) :
    lastSym u = lastSym v := by
  by_contra hl
  exact hna (arr_adjacent_of_projLast_eq_of_lastSym_ne hp hl)

/-- Adjacency of projections transfers to adjacency of extensions with a common
last symbol avoiding both words. -/
lemma arr_adjacent_appendLast {q q' : ArrVertex n k} {s : Fin n}
    (hq : Avoids s q) (hq' : Avoids s q') (h : arr_adjacent q q') :
    arr_adjacent (appendLast q s hq) (appendLast q' s hq') := by
  unfold arr_adjacent at *
  let f : Fin (k + 1) → Prop := fun p =>
    (appendLast q s hq).1 p ≠ (appendLast q' s hq').1 p
  let g : Fin k → Prop := fun p => q.1 p ≠ q'.1 p
  have hgf : Finset.univ.filter f = (Finset.univ.filter g).image Fin.castSucc := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp
      induction p using Fin.lastCases with
      | last =>
          simp [f, appendLast] at hp
      | cast i =>
          exact ⟨i, by simpa [f, g, appendLast] using hp, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      simpa [f, g, appendLast] using hi
  rw [hgf, Finset.card_image_of_injective _ (fun a b hab => Fin.castSucc_inj.mp hab)]
  exact h

/-- Adjacency in `A(n,k+1)` with equal last symbols descends to projections. -/
lemma arr_adjacent_projLast_of_lastSym_eq {u v : ArrVertex n (k + 1)}
    (hl : lastSym u = lastSym v) (h : arr_adjacent u v) :
    arr_adjacent (projLast u) (projLast v) := by
  unfold arr_adjacent at *
  let f : Fin (k + 1) → Prop := fun p => u.1 p ≠ v.1 p
  let g : Fin k → Prop := fun p => (projLast u).1 p ≠ (projLast v).1 p
  have hgf : Finset.univ.filter f = (Finset.univ.filter g).image Fin.castSucc := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp
      induction p using Fin.lastCases with
      | last =>
          apply False.elim
          apply hp
          exact hl
      | cast i =>
          exact ⟨i, by simpa [g, projLast] using hp, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      simpa [f, g, projLast] using hi
  rw [hgf, Finset.card_image_of_injective _ (fun a b hab => Fin.castSucc_inj.mp hab)] at h
  exact h

/-- Number of symbols absent from an injective length-`k` word. -/
lemma card_allowedLast (q : ArrVertex n k) :
    (Finset.univ.filter (fun s : Fin n => Avoids s q)).card = n - k := by
  let im : Finset (Fin n) := Finset.univ.image (fun i : Fin k => q.1 i)
  have him : im.card = k := by
    rw [Finset.card_image_of_injective _ q.2]
    simp
  have hfilter : Finset.univ.filter (fun s : Fin n => Avoids s q) = Finset.univ \ im := by
    ext s
    constructor
    · intro hs
      rw [Finset.mem_filter] at hs
      obtain ⟨_, hA⟩ := hs
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.mem_image]
      rintro ⟨i, -, hi⟩
      exact hA i hi
    · intro hs
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro i hi
      rw [Finset.mem_sdiff] at hs
      apply hs.2
      rw [Finset.mem_image]
      exact ⟨i, Finset.mem_univ _, hi⟩
  rw [hfilter, Finset.card_sdiff]
  simp [him]


lemma mem_projectionPool {S : Finset (ArrVertex n (k + 1))} {q : ArrVertex n k} :
    q ∈ projectionPool S ↔ ∃ v ∈ S, projLast v = q := by
  simp [projectionPool]

lemma mem_sliceAt {S : Finset (ArrVertex n (k + 1))} {s : Fin n} {q : ArrVertex n k} :
    q ∈ sliceAt S s ↔ ∃ v ∈ S, lastSym v = s ∧ projLast v = q := by
  rw [sliceAt, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Finset.mem_filter] at hv
    exact ⟨v, hv.1, hv.2, rfl⟩
  · rintro ⟨v, hv, hs, hp⟩
    refine ⟨v, ?_, hp⟩
    rw [Finset.mem_filter]
    exact ⟨hv, hs⟩

lemma projectionPool_subset (S : Finset (ArrVertex n (k + 1))) :
    S.image projLast = projectionPool S := rfl

/-- Lifts of the projection pool. -/
def poolLifts (S : Finset (ArrVertex n (k + 1))) : Finset (ArrVertex n (k + 1)) :=
  Finset.univ.filter (fun w => projLast w ∈ projectionPool S)

/-- External neighbours whose projection lies in the projection pool. -/
def poolExt (S : Finset (ArrVertex n (k + 1))) : Finset (ArrVertex n (k + 1)) :=
  Finset.univ.filter (fun w => projLast w ∈ projectionPool S ∧ w ∉ S)

/-- External neighbours whose projection is outside the pool. -/
def bdryExt (S : Finset (ArrVertex n (k + 1))) : Finset (ArrVertex n (k + 1)) :=
  Finset.univ.filter (fun w =>
    projLast w ∉ projectionPool S ∧ w ∉ S ∧ ∃ v ∈ S, arr_adjacent v w)

lemma card_poolLifts (S : Finset (ArrVertex n (k + 1))) :
    (poolLifts S).card = (n - k) * (projectionPool S).card := by
  let allowed : ArrVertex n k → Finset (Fin n) := fun q =>
    Finset.univ.filter (fun s : Fin n => Avoids s q)
  let T := (projectionPool S).sigma allowed
  have hbij : (poolLifts S).card = T.card := by
    refine Finset.card_nbij
      (fun w => (Sigma.mk (projLast w) (lastSym w) :
        (q : ArrVertex n k) × Fin n)) ?_ ?_ ?_
    · intro w hw
      have hw' : projLast w ∈ projectionPool S := (Finset.mem_filter.mp hw).2
      change Sigma.mk (projLast w) (lastSym w) ∈
        (projectionPool S).sigma allowed
      rw [Finset.mem_sigma]
      refine ⟨hw', ?_⟩
      dsimp only [allowed]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, avoids_iff_appendLast_projLast w⟩
    · intro u hu v hv heq
      have hp : projLast u = projLast v := congrArg Sigma.fst heq
      have hs : lastSym u = lastSym v := by
        have := congrArg Sigma.snd heq
        simpa using this
      have hu' := appendLast_projLast u
      have hv' := appendLast_projLast v
      have happ : appendLast (projLast u) (lastSym u)
            (avoids_iff_appendLast_projLast u) =
          appendLast (projLast v) (lastSym v)
            (avoids_iff_appendLast_projLast v) := by
        apply Subtype.ext
        funext i
        induction i using Fin.lastCases with
        | last =>
            simpa using hs
        | cast i =>
            have h := congrArg (fun x : ArrVertex n k => x.1 i) hp
            simpa using h
      calc
        u = appendLast (projLast u) (lastSym u)
              (avoids_iff_appendLast_projLast u) := hu'.symm
        _ = appendLast (projLast v) (lastSym v)
              (avoids_iff_appendLast_projLast v) := happ
        _ = v := hv'
    · intro p hp
      rcases p with ⟨q, s⟩
      have hp' : q ∈ projectionPool S ∧ s ∈ allowed q := by
        change Sigma.mk q s ∈ (projectionPool S).sigma allowed at hp
        rwa [Finset.mem_sigma] at hp
      have hs : Avoids s q := (Finset.mem_filter.mp hp'.2).2
      refine ⟨appendLast q s hs, ?_, ?_⟩
      · simpa [poolLifts, projLast_appendLast] using hp'.1
      · simp
  rw [hbij]
  simp only [T, Finset.card_sigma, allowed, card_allowedLast, Finset.sum_const,
    smul_eq_mul]
  ring


lemma eq_of_projLast_eq_of_lastSym_eq {u v : ArrVertex n (k + 1)}
    (hp : projLast u = projLast v) (hs : lastSym u = lastSym v) : u = v := by
  have hu' := appendLast_projLast u
  have hv' := appendLast_projLast v
  have happ : appendLast (projLast u) (lastSym u)
        (avoids_iff_appendLast_projLast u) =
      appendLast (projLast v) (lastSym v)
        (avoids_iff_appendLast_projLast v) := by
    apply Subtype.ext
    funext i
    induction i using Fin.lastCases with
    | last => simpa using hs
    | cast i =>
        have h := congrArg (fun x : ArrVertex n k => x.1 i) hp
        simpa using h
  calc
    u = appendLast (projLast u) (lastSym u)
          (avoids_iff_appendLast_projLast u) := hu'.symm
    _ = appendLast (projLast v) (lastSym v)
          (avoids_iff_appendLast_projLast v) := happ
    _ = v := hv'

lemma filter_diff_eq_singleton_of_arr_adjacent {u v : ArrVertex n k}
    (h : arr_adjacent u v) {p : Fin k} (hp : u.1 p ≠ v.1 p) :
    Finset.univ.filter (fun q : Fin k => u.1 q ≠ v.1 q) = {p} := by
  unfold arr_adjacent at h
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h
  have hmem : p ∈ Finset.univ.filter (fun q : Fin k => u.1 q ≠ v.1 q) := by
    simp [hp]
  have hpq : p = q := by
    rw [hq] at hmem
    simpa using hmem
  rw [hq, hpq]

lemma projLast_eq_of_arr_adjacent_of_lastSym_ne {u v : ArrVertex n (k + 1)}
    (h : arr_adjacent u v) (hl : lastSym u ≠ lastSym v) :
    projLast u = projLast v := by
  have hf := filter_diff_eq_singleton_of_arr_adjacent h hl
  apply Subtype.ext
  funext i
  have hnot : ¬ (u.1 i.castSucc ≠ v.1 i.castSucc) := by
    intro hne
    have hmem : i.castSucc ∈
        Finset.univ.filter (fun q : Fin (k + 1) => u.1 q ≠ v.1 q) := by
      simp [hne]
    rw [hf] at hmem
    have := Finset.mem_singleton.mp hmem
    exact (ne_of_lt (Fin.castSucc_lt_last i)) this
  exact not_not.mp hnot

lemma lastSym_eq_of_arr_adjacent_of_projLast_mem {S : Finset (ArrVertex n (k + 1))}
    {v w : ArrVertex n (k + 1)} (hv : v ∈ S) (hup : projLast w ∉ projectionPool S)
    (hadj : arr_adjacent v w) : lastSym v = lastSym w := by
  by_contra hl
  have hp := projLast_eq_of_arr_adjacent_of_lastSym_ne hadj hl
  apply hup
  rw [← hp]
  exact mem_projectionPool.mpr ⟨v, hv, rfl⟩

lemma poolExt_eq_sdiff (S : Finset (ArrVertex n (k + 1))) :
    poolExt S = poolLifts S \ S := by
  ext w
  simp [poolExt, poolLifts]

lemma S_subset_poolLifts (S : Finset (ArrVertex n (k + 1))) :
    S ⊆ poolLifts S := by
  intro v hv
  simp only [poolLifts, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_projectionPool.mpr ⟨v, hv, rfl⟩

lemma card_poolExt (S : Finset (ArrVertex n (k + 1))) :
    (poolExt S).card = (n - k) * (projectionPool S).card - S.card := by
  rw [poolExt_eq_sdiff]
  have h := Finset.card_sdiff_add_card_eq_card (S_subset_poolLifts S)
  rw [card_poolLifts] at h
  omega

/-- The last-coordinate symbols used by a set. -/
def occupiedLastSymbols (S : Finset (ArrVertex n (k + 1))) : Finset (Fin n) :=
  S.image lastSym

/-- Pool extensions landing in a last-coordinate slice not used by the set. -/
def unoccupiedPoolExt (S : Finset (ArrVertex n (k + 1))) :
    Finset (ArrVertex n (k + 1)) :=
  (poolExt S).filter (fun w => lastSym w ∉ occupiedLastSymbols S)

/-- Exact count of the part of the boundary entering empty last-coordinate
slices. Each projection in the pool contributes once for every unused symbol
that it avoids. This preserves the symbol-collision information. -/
theorem card_unoccupiedPoolExt (S : Finset (ArrVertex n (k + 1))) :
    (unoccupiedPoolExt S).card =
      ∑ q ∈ projectionPool S,
        (Finset.univ.filter fun s : Fin n =>
          s ∉ occupiedLastSymbols S ∧ Avoids s q).card := by
  classical
  let allowed : ArrVertex n k → Finset (Fin n) := fun q =>
    Finset.univ.filter fun s : Fin n =>
      s ∉ occupiedLastSymbols S ∧ Avoids s q
  let T := (projectionPool S).sigma allowed
  have hbij : (unoccupiedPoolExt S).card = T.card := by
    refine Finset.card_nbij
      (fun w => (Sigma.mk (projLast w) (lastSym w) :
        (q : ArrVertex n k) × Fin n)) ?_ ?_ ?_
    · intro w hw
      have hw' := Finset.mem_filter.mp hw
      have hp : projLast w ∈ projectionPool S := by
        exact (Finset.mem_filter.mp hw'.1).2.1
      have hsOcc : lastSym w ∉ occupiedLastSymbols S := hw'.2
      have hsAvoid : Avoids (lastSym w) (projLast w) :=
        avoids_iff_appendLast_projLast w
      change Sigma.mk (projLast w) (lastSym w) ∈ T
      rw [Finset.mem_sigma]
      refine ⟨hp, ?_⟩
      dsimp only [allowed]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hsOcc, hsAvoid⟩
    · intro u hu v hv heq
      have hp : projLast u = projLast v := congrArg Sigma.fst heq
      have hs : lastSym u = lastSym v := by
        have h := congrArg Sigma.snd heq
        simpa using h
      have hu' := appendLast_projLast u
      have hv' := appendLast_projLast v
      have happ : appendLast (projLast u) (lastSym u)
            (avoids_iff_appendLast_projLast u) =
          appendLast (projLast v) (lastSym v)
            (avoids_iff_appendLast_projLast v) := by
        apply Subtype.ext
        funext i
        induction i using Fin.lastCases with
        | last => simpa using hs
        | cast i =>
            have h := congrArg (fun x : ArrVertex n k => x.1 i) hp
            simpa using h
      calc
        u = appendLast (projLast u) (lastSym u)
              (avoids_iff_appendLast_projLast u) := hu'.symm
        _ = appendLast (projLast v) (lastSym v)
              (avoids_iff_appendLast_projLast v) := happ
        _ = v := hv'
    · intro p hp
      rcases p with ⟨q, s⟩
      have hp' : q ∈ projectionPool S ∧ s ∈ allowed q := by
        change Sigma.mk q s ∈ T at hp
        rwa [Finset.mem_sigma] at hp
      have hsOcc : s ∉ occupiedLastSymbols S :=
        (Finset.mem_filter.mp hp'.2).2.1
      have hsAvoid : Avoids s q := (Finset.mem_filter.mp hp'.2).2.2
      let w := appendLast q s hsAvoid
      have hnotS : w ∉ S := by
        intro hwS
        have hlastMem : lastSym w ∈ occupiedLastSymbols S := by
          rw [occupiedLastSymbols, Finset.mem_image]
          exact ⟨w, hwS, rfl⟩
        apply hsOcc
        simpa [w] using hlastMem
      refine ⟨w, ?_, ?_⟩
      · change w ∈ unoccupiedPoolExt S
        rw [unoccupiedPoolExt, Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [poolExt, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simpa [w] using hp'.1, hnotS⟩
        · simpa [w] using hsOcc
      · simp [w]
  rw [hbij]
  simp only [T, Finset.card_sigma, allowed]

/-- Empty-slice pool extensions are actual external neighbors. -/
lemma unoccupiedPoolExt_subset_extSet (S : Finset (ArrVertex n (k + 1))) :
    unoccupiedPoolExt S ⊆ extSet S := by
  intro w hw
  have hw' := Finset.mem_filter.mp hw
  have hp : projLast w ∈ projectionPool S :=
    (Finset.mem_filter.mp hw'.1).2.1
  have hnot : w ∉ S := (Finset.mem_filter.mp hw'.1).2.2
  obtain ⟨v, hvS, hproj⟩ := mem_projectionPool.mp hp
  have hlast : lastSym v ≠ lastSym w := by
    intro heq
    apply hw'.2
    rw [occupiedLastSymbols, Finset.mem_image]
    exact ⟨v, hvS, heq⟩
  simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hnot, ⟨v, hvS,
    arr_adjacent_of_projLast_eq_of_lastSym_ne hproj hlast⟩⟩

/-- The unoccupied-slice contribution is a certified lower bound on the full
external boundary. -/
theorem unoccupied_slice_boundary_lower_bound
    (S : Finset (ArrVertex n (k + 1))) :
    (∑ q ∈ projectionPool S,
      (Finset.univ.filter fun s : Fin n =>
        s ∉ occupiedLastSymbols S ∧ Avoids s q).card) ≤
      external_neighbors S := by
  rw [← card_unoccupiedPoolExt]
  rw [external_neighbors_eq_card_extSet]
  exact Finset.card_le_card (unoccupiedPoolExt_subset_extSet S)

def sliceBdryOutside (S : Finset (ArrVertex n (k + 1))) (s : Fin n) :
    Finset (ArrVertex n k) :=
  sliceBoundary s (sliceAt S s) \ projectionPool S

lemma mem_sliceBdryOutside {S : Finset (ArrVertex n (k + 1))} {s : Fin n}
    {q : ArrVertex n k} :
    q ∈ sliceBdryOutside S s ↔
      Avoids s q ∧ q ∉ sliceAt S s ∧
        (∃ q0 ∈ sliceAt S s, arr_adjacent q0 q) ∧ q ∉ projectionPool S := by
  simp only [sliceBdryOutside, sliceBoundary, Finset.mem_sdiff,
    Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

lemma card_bdryExt (S : Finset (ArrVertex n (k + 1))) :
    (bdryExt S).card = ∑ s : Fin n, (sliceBdryOutside S s).card := by
  let TS := (Finset.univ : Finset (Fin n)).sigma (fun s => sliceBdryOutside S s)
  have hbij : (bdryExt S).card = TS.card := by
    refine Finset.card_nbij
      (fun w => (Sigma.mk (lastSym w) (projLast w) :
        (s : Fin n) × ArrVertex n k)) ?_ ?_ ?_
    · intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      obtain ⟨hout, hwS, v, hvS, hadj⟩ := hw'
      have hlast : lastSym v = lastSym w :=
        lastSym_eq_of_arr_adjacent_of_projLast_mem hvS hout hadj
      have hqout : projLast w ∉ projectionPool S := hout
      have havoids : Avoids (lastSym w) (projLast w) :=
        avoids_iff_appendLast_projLast w
      have hqnotSlice : projLast w ∉ sliceAt S (lastSym w) := by
        intro hmem
        obtain ⟨u, huS, hulast, huproj⟩ := mem_sliceAt.mp hmem
        have hw_eq_u : w = u := by
          apply eq_of_projLast_eq_of_lastSym_eq
          · exact huproj.symm
          · rw [hulast]
        exact hwS (hw_eq_u ▸ huS)
      have hq0mem : projLast v ∈ sliceAt S (lastSym w) := by
        rw [mem_sliceAt]
        exact ⟨v, hvS, hlast, rfl⟩
      have hprojadj : arr_adjacent (projLast v) (projLast w) :=
        arr_adjacent_projLast_of_lastSym_eq hlast hadj
      change Sigma.mk (lastSym w) (projLast w) ∈ TS
      simp only [TS, Finset.mem_sigma]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mem_sliceBdryOutside]
      exact ⟨havoids, hqnotSlice, ⟨projLast v, hq0mem, hprojadj⟩, hqout⟩
    · intro u hu v hv heq
      have hp : projLast u = projLast v := congrArg Sigma.snd heq
      have hs : lastSym u = lastSym v := congrArg Sigma.fst heq
      exact eq_of_projLast_eq_of_lastSym_eq hp hs
    · intro p hp
      rcases p with ⟨s, q⟩
      have hp' : q ∈ sliceBdryOutside S s := by
        change Sigma.mk s q ∈ TS at hp
        rw [Finset.mem_sigma] at hp
        exact hp.2
      rw [mem_sliceBdryOutside] at hp'
      obtain ⟨havoids, hqnotSlice, hqbdry, hqout⟩ := hp'
      let w := appendLast q s havoids
      have hlast : lastSym w = s := lastSym_appendLast q s havoids
      have hproj : projLast w = q := projLast_appendLast q s havoids
      have hw_notS : w ∉ S := by
        intro hwS
        apply hqnotSlice
        rw [mem_sliceAt]
        refine ⟨w, hwS, ?_, ?_⟩
        · exact hlast
        · exact hproj
      have hw_ext : w ∈ bdryExt S := by
        simp only [bdryExt, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, hw_notS, ?_⟩
        · rw [hproj]
          exact hqout
        · obtain ⟨q0, hq0mem, hq0adj⟩ := hqbdry
          obtain ⟨v, hvS, hvlast, hvproj⟩ := mem_sliceAt.mp hq0mem
          refine ⟨v, hvS, ?_⟩
          have hq0avoid : Avoids s q0 := by
            obtain ⟨u, huS, hulast, huproj⟩ := mem_sliceAt.mp hq0mem
            have huavoid := avoids_iff_appendLast_projLast u
            simpa [hulast, huproj] using huavoid
          have hq0append : appendLast q0 s hq0avoid = v := by
            apply Subtype.ext
            funext i
            induction i using Fin.lastCases with
            | last =>
                simp only [appendLast_lastVal]
                exact hvlast.symm
            | cast i =>
                simp only [appendLast_castSucc]
                exact (congrArg (fun x : ArrVertex n k => x.1 i) hvproj).symm
          have hadj : arr_adjacent (appendLast q0 s hq0avoid)
              (appendLast q s havoids) :=
            arr_adjacent_appendLast hq0avoid havoids hq0adj
          rw [hq0append] at hadj
          exact hadj
      refine ⟨w, hw_ext, ?_⟩
      simp only
      rw [hlast, hproj]
  rw [hbij]
  simp only [TS, Finset.card_sigma]


lemma lastSym_ne_of_projLast_eq_of_ne {u v : ArrVertex n (k + 1)}
    (hp : projLast u = projLast v) (hne : u ≠ v) :
    lastSym u ≠ lastSym v := by
  intro hs
  exact hne (eq_of_projLast_eq_of_lastSym_eq hp hs)

lemma mem_extSet_iff {S : Finset (ArrVertex n (k + 1))}
    {w : ArrVertex n (k + 1)} :
    w ∈ extSet S ↔ w ∉ S ∧ ∃ v ∈ S, arr_adjacent v w := by
  simp [extSet]

lemma extSet_eq_poolExt_union_bdryExt (S : Finset (ArrVertex n (k + 1))) :
    extSet S = poolExt S ∪ bdryExt S := by
  ext w
  by_cases hp : projLast w ∈ projectionPool S
  · constructor
    · intro hw
      have hw' := mem_extSet_iff.mp hw
      have hwe : w ∈ poolExt S := by
        simp only [poolExt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp, hw'.1⟩
      exact Finset.mem_union.mpr (Or.inl hwe)
    · intro hw
      have hwe : w ∈ poolExt S := by
        by_contra hnot
        rcases Finset.mem_union.mp hw with h | h
        · exact hnot h
        · have hb := (Finset.mem_filter.mp h).2
          exact hb.1 hp
      have hw' := (Finset.mem_filter.mp hwe).2
      rw [mem_extSet_iff]
      refine ⟨hw'.2, ?_⟩
      obtain ⟨v, hvS, hvproj⟩ := mem_projectionPool.mp hw'.1
      refine ⟨v, hvS, ?_⟩
      by_cases hvw : v = w
      · exact False.elim (hw'.2 (hvw ▸ hvS))
      · have hproj : projLast v = projLast w := hvproj
        exact arr_adjacent_of_projLast_eq_of_lastSym_ne hproj
          (lastSym_ne_of_projLast_eq_of_ne hproj hvw)
  · constructor
    · intro hw
      have hw' := mem_extSet_iff.mp hw
      have hwb : w ∈ bdryExt S := by
        simp only [bdryExt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp, hw'.1, hw'.2⟩
      exact Finset.mem_union.mpr (Or.inr hwb)
    · intro hw
      rcases Finset.mem_union.mp hw with h | h
      · have hpe := (Finset.mem_filter.mp h).2
        exact False.elim (hp hpe.1)
      · have hb := (Finset.mem_filter.mp h).2
        rw [mem_extSet_iff]
        exact ⟨hb.2.1, hb.2.2⟩


lemma disjoint_poolExt_bdryExt (S : Finset (ArrVertex n (k + 1))) :
    Disjoint (poolExt S) (bdryExt S) := by
  rw [Finset.disjoint_left]
  intro w hwp hwb
  exact (Finset.mem_filter.mp hwb).2.1 (Finset.mem_filter.mp hwp).2.1

/-- Every external neighbor in an unoccupied last-symbol slice is a pool
extension, and every such pool extension is an external neighbor. -/
theorem extSet_filter_unoccupied_eq (S : Finset (ArrVertex n (k + 1))) :
    (extSet S).filter
      (fun w => lastSym w ∉ occupiedLastSymbols S) = unoccupiedPoolExt S := by
  apply Finset.ext
  intro w
  constructor
  · intro hw
    have hw' := Finset.mem_filter.mp hw
    have hext := mem_extSet_iff.mp hw'.1
    obtain ⟨v, hvS, hadj⟩ := hext.2
    have hlast : lastSym v ≠ lastSym w := by
      intro heq
      apply hw'.2
      rw [occupiedLastSymbols, Finset.mem_image]
      exact ⟨v, hvS, heq⟩
    have hproj := projLast_eq_of_arr_adjacent_of_lastSym_ne hadj hlast
    have hp : projLast w ∈ projectionPool S :=
      mem_projectionPool.mpr ⟨v, hvS, hproj⟩
    have hpool : w ∈ poolExt S := by
      rw [poolExt, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hp, hext.1⟩
    exact Finset.mem_filter.mpr ⟨hpool, hw'.2⟩
  · intro hw
    have hw' := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr
      ⟨(unoccupiedPoolExt_subset_extSet S) hw, hw'.2⟩

/-- The external boundary splits into disjoint parts according to whether the
last-coordinate slice symbol is occupied by the original set. -/
theorem extSet_partition_by_last_symbol (S : Finset (ArrVertex n (k + 1))) :
    extSet S = unoccupiedPoolExt S ∪
      (extSet S).filter (fun w => lastSym w ∈ occupiedLastSymbols S) := by
  rw [← extSet_filter_unoccupied_eq]
  ext w
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hw
    by_cases ho : lastSym w ∈ occupiedLastSymbols S
    · exact Or.inr ⟨hw, ho⟩
    · exact Or.inl ⟨hw, ho⟩
  · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw

/-- The two parts of `extSet_partition_by_last_symbol` are disjoint because
they occupy disjoint last-coordinate symbol classes. -/
theorem disjoint_unoccupied_occupied_extSet (S : Finset (ArrVertex n (k + 1))) :
    Disjoint (unoccupiedPoolExt S)
      ((extSet S).filter (fun w => lastSym w ∈ occupiedLastSymbols S)) := by
  rw [← extSet_filter_unoccupied_eq]
  apply Finset.disjoint_left.mpr
  intro w hw₁ hw₂
  exact (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2

/-- Exact slice identity in `A(n, k+1)`:
the external boundary equals the pool lifts outside `S`, plus the boundary of
every last-coordinate slice outside the projection pool. -/
theorem slice_identity (S : Finset (ArrVertex n (k + 1))) :
    external_neighbors S =
      (n - k) * (projectionPool S).card - S.card +
        ∑ s : Fin n, (sliceBdryOutside S s).card := by
  rw [external_neighbors_eq_card_extSet,
    extSet_eq_poolExt_union_bdryExt,
    Finset.card_union_of_disjoint (disjoint_poolExt_bdryExt S),
    card_poolExt, card_bdryExt]

end

end Arrangement
