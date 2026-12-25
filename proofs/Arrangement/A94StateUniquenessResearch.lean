import Arrangement.PlainRecursionResearch
import Arrangement.BinaryBoxResearch
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Finite plain-recursion state check for `A(9,4), R=16`

This module evaluates the proved plain-recursion bound over the finite list of
nonincreasing slice-size lists.  It is intended to supply the concrete
`A(8,3)` profile table and the uniqueness of the low state `(8,8), P=8`.
-/

namespace Arrangement
open Finset

noncomputable section
open Classical

/-- Plain recursion expression evaluated on a list of all slice sizes,
including zero-sized slices. -/
def plainBoundListFull (N K R P : ℕ) (l : List ℕ) (φ : ℕ → ℕ) : ℕ :=
  let phi : ℕ → ℕ := fun a => if a = 0 then 0 else φ a
  let base : ℕ → ℕ := fun a => slice_residual_base (phi a) P a P
  let useful : ℕ → ℕ := fun a =>
    slice_residual_useful (phi a) P a (base a)
  (N + 1 - K) * P - R + (l.map base).sum +
    max 0 (K * P - (l.map useful).sum)

lemma plainBound_eq_listFull (N K R P : ℕ) (a : Fin (N + 1) → ℕ)
    (φ : ℕ → ℕ) :
    plainBound N K R P a φ =
      plainBoundListFull N K R P (List.ofFn a) φ := by
  unfold plainBound plainBoundListFull
  dsimp only
  have hbase :
      (∑ s : Fin (N + 1),
        slice_residual_base (if a s = 0 then 0 else φ (a s)) P (a s) P) =
      ((List.ofFn a).map (fun x =>
        slice_residual_base (if x = 0 then 0 else φ x) P x P)).sum := by
    rw [← List.sum_ofFn, List.map_ofFn]
    rfl
  have huseful :
      (∑ s : Fin (N + 1),
        slice_residual_useful (if a s = 0 then 0 else φ (a s)) P (a s)
          (slice_residual_base (if a s = 0 then 0 else φ (a s)) P (a s) P)) =
      ((List.ofFn a).map (fun x =>
        slice_residual_useful (if x = 0 then 0 else φ x) P x
          (slice_residual_base (if x = 0 then 0 else φ x) P x P))).sum := by
    rw [← List.sum_ofFn, List.map_ofFn]
    rfl
  rw [hbase, huseful]

lemma plainBoundListFull_perm (N K R P : ℕ) (φ : ℕ → ℕ)
    {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    plainBoundListFull N K R P l₁ φ = plainBoundListFull N K R P l₂ φ := by
  unfold plainBoundListFull
  dsimp only
  rw [h.map (fun x => slice_residual_base (if x = 0 then 0 else φ x) P x P) |>.sum_eq,
    h.map (fun x => slice_residual_useful (if x = 0 then 0 else φ x) P x
      (slice_residual_base (if x = 0 then 0 else φ x) P x P)) |>.sum_eq]

/-- All nonincreasing nonnegative lists of length `left`, sum `R`, and entries
at most `maxPart`. -/
def sortedLists : ℕ → ℕ → ℕ → List (List ℕ)
  | R, 0, _ => if R = 0 then [[]] else []
  | R, left + 1, maxPart =>
      (List.range (min R maxPart + 1)).flatMap (fun x =>
        (sortedLists (R - x) left x).map (fun t => x :: t))

lemma mem_sortedLists {R left maxPart : ℕ} :
    ∀ {l : List ℕ}, l.length = left → l.Pairwise (· ≥ ·) →
      l.sum = R → (∀ x ∈ l, x ≤ maxPart) →
      l ∈ sortedLists R left maxPart := by
  induction left generalizing R maxPart with
  | zero =>
      intro l hlen _ hsum _
      cases l with
      | nil =>
          simp only [List.sum_nil] at hsum
          subst R
          simp [sortedLists]
      | cons x t => simp at hlen
  | succ left ih =>
      intro l hlen hpair hsum hmax
      cases l with
      | nil => simp at hlen
      | cons x t =>
          have htlen : t.length = left := by simpa using hlen
          have hsum' : x + t.sum = R := by simpa using hsum
          have hpair' : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hpair).2
          have htx : ∀ y ∈ t, y ≤ x := (List.pairwise_cons.mp hpair).1
          have hxle : x ≤ maxPart := hmax x (by simp)
          have hxR : x ≤ R := by omega
          have hxrange : x ≤ min R maxPart := by
            simp only [Nat.min_def]
            split_ifs <;> omega
          have hxmem : x ∈ List.range (min R maxPart + 1) := by
            rw [List.mem_range]
            omega
          have htmem : t ∈ sortedLists (R - x) left x := by
            apply ih htlen hpair'
            · omega
            · intro y hy
              exact htx y hy
          unfold sortedLists
          rw [List.mem_flatMap]
          refine ⟨x, hxmem, ?_⟩
          rw [List.mem_map]
          exact ⟨t, htmem, rfl⟩

/-- The sorted list of slice sizes associated to a vector. -/
def sortedSliceList (N : ℕ) (a : Fin (N + 1) → ℕ) : List ℕ :=
  (List.ofFn a).mergeSort (fun x y => decide (x ≥ y))

lemma sortedSliceList_perm (N : ℕ) (a : Fin (N + 1) → ℕ) :
    (sortedSliceList N a).Perm (List.ofFn a) :=
  List.mergeSort_perm _ _

lemma sortedSliceList_length (N : ℕ) (a : Fin (N + 1) → ℕ) :
    (sortedSliceList N a).length = N + 1 := by
  rw [sortedSliceList, List.length_mergeSort, List.length_ofFn]

lemma sortedSliceList_pairwise (N : ℕ) (a : Fin (N + 1) → ℕ) :
    (sortedSliceList N a).Pairwise (· ≥ ·) := by
  have h := List.sortedGE_mergeSort (l := List.ofFn a)
  simpa [sortedSliceList] using h.pairwise

lemma sortedSliceList_sum (N R : ℕ) (a : Fin (N + 1) → ℕ)
    (hR : (∑ s, a s) = R) :
    (sortedSliceList N a).sum = R := by
  unfold sortedSliceList
  rw [List.Perm.sum_eq (List.mergeSort_perm _ _), List.sum_ofFn]
  exact hR

lemma sortedSliceList_mem (N R : ℕ) (a : Fin (N + 1) → ℕ)
    (hR : (∑ s, a s) = R) (hmax : ∀ s, a s ≤ R) :
    sortedSliceList N a ∈ sortedLists R (N + 1) R := by
  apply mem_sortedLists
  · exact sortedSliceList_length N a
  · exact sortedSliceList_pairwise N a
  · exact sortedSliceList_sum N R a hR
  · intro x hx
    have hx' : x ∈ List.ofFn a :=
      (sortedSliceList_perm N a).mem_iff.mp hx
    rw [List.mem_ofFn] at hx'
    obtain ⟨s, rfl⟩ := hx'
    exact hmax s


/-- Exact single-coordinate profile at `A(6,1)`. -/
def phi61 (a : ℕ) : ℕ := 6 - a

/-- Proved plain-recursion lower profile at `A(7,2)` (sizes 1..16). -/
def phi72 : ℕ → ℕ
  | 1 => 10
  | 2 => 14
  | 3 => 17
  | 4 => 16
  | 5 => 19
  | 6 => 18
  | 7 => 20
  | 8 => 19
  | 9 => 18
  | 10 => 20
  | 11 => 19
  | 12 => 18
  | 13 => 19
  | 14 => 18
  | 15 => 17
  | 16 => 16
  | _ => 0

/-- Proved plain-recursion lower profile at `A(8,3)` (sizes 1..16). -/
def phi83 : ℕ → ℕ
  | 1 => 15
  | 2 => 24
  | 3 => 32
  | 4 => 36
  | 5 => 42
  | 6 => 46
  | 7 => 49
  | 8 => 48
  | 9 => 54
  | 10 => 58
  | 11 => 61
  | 12 => 60
  | 13 => 64
  | 14 => 68
  | 15 => 70
  | 16 => 69
  | _ => 0

def listLeP (l : List ℕ) (P : ℕ) : Bool :=
  l.all (fun x => decide (x ≤ P))

/-- Boolean finite check: every feasible state `(l,P)` with all slice sizes at
most `maxSlice` has plain bound at least `target`. -/
def checkProfile (N K R maxSlice target : ℕ) (φ : ℕ → ℕ) : Bool :=
  (sortedLists R (N + 1) R).all fun l =>
    (List.range (R + 1)).all fun P =>
      (!listLeP l P) ||
        (!l.all (fun x => decide (x ≤ maxSlice))) ||
        decide (target ≤ plainBoundListFull N K R P l φ)

/-- Boolean finite check for the unique low state at `A(9,4), R=16`. -/
def targetList94 : List ℕ := [8, 8, 0, 0, 0, 0, 0, 0, 0]

def checkUnique94 : Bool :=
  (sortedLists 16 9 16).all fun l =>
    (List.range 17).all fun P =>
      (!listLeP l P) ||
        decide (132 ≤ plainBoundListFull 8 3 16 P l phi83) ||
        (decide (l = targetList94) && decide (P = 8))

-- checkUnique94 is proved below after the general bridge lemmas.

/-! ## Generic bridge from the finite check to profiles -/

lemma sum_sliceAt_card {N K : ℕ} (S : Finset (ArrVertex (N + 1) (K + 1))) :
    (∑ s : Fin (N + 1), (sliceAt S s).card) = S.card := by
  classical
  let T := (Finset.univ : Finset (Fin (N + 1))).sigma (fun s => sliceAt S s)
  have hbij : S.card = T.card := by
    refine Finset.card_nbij
      (fun v : ArrVertex (N + 1) (K + 1) =>
        (Sigma.mk (lastSym v) (projLast v) : (s : Fin (N + 1)) × ArrVertex (N + 1) K))
      ?_ ?_ ?_
    · intro v hv
      change Sigma.mk (lastSym v) (projLast v) ∈ T
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mem_sliceAt]
      exact ⟨v, hv, rfl, rfl⟩
    · intro u hu v hv heq
      have hp : projLast u = projLast v := congrArg Sigma.snd heq
      have hs : lastSym u = lastSym v := by
        have := congrArg Sigma.fst heq
        simpa using this
      exact eq_of_projLast_eq_of_lastSym_eq hp hs
    · intro x hx
      rcases x with ⟨s, q⟩
      have hx' : q ∈ sliceAt S s := by
        change Sigma.mk s q ∈ T at hx
        rw [Finset.mem_sigma] at hx
        exact hx.2
      obtain ⟨v, hv, hlast, hproj⟩ := mem_sliceAt.mp hx'
      refine ⟨v, hv, ?_⟩
      exact Sigma.ext hlast (heq_of_eq hproj)
  rw [hbij]
  simp only [T, Finset.card_sigma]

lemma mem_sortedSliceList_iff {N : ℕ} {a : Fin (N + 1) → ℕ} {x : ℕ} :
    x ∈ sortedSliceList N a ↔ ∃ s, a s = x := by
  unfold sortedSliceList
  rw [List.mem_mergeSort, List.mem_ofFn]

lemma listLeP_eq_true_iff {l : List ℕ} {P : ℕ} :
    listLeP l P = true ↔ ∀ x ∈ l, x ≤ P := by
  simp [listLeP]

/-- A positive finite check certifies the next profile level. -/
lemma profile_lower_of_check {N K R maxSlice target : ℕ} {φ : ℕ → ℕ}
    (hφ : ∀ a, 0 < a → φ a ≤ boundary_profile a N K)
    (hcheck : checkProfile N K R maxSlice target φ = true)
    (hex : ∃ V : Finset (ArrVertex (N + 1) (K + 1)), V.card = R)
    (hmaxlice : ∀ a, 0 < a → a ≤ R → a ≤ maxSlice) :
    target ≤ boundary_profile R (N + 1) (K + 1) := by
  classical
  obtain ⟨S, hS, hext⟩ := boundary_profile_attained hex
  let P := (projectionPool S).card
  let a : Fin (N + 1) → ℕ := fun s => (sliceAt S s).card
  have hsumA : (∑ s, a s) = R := by
    dsimp only [a]
    rw [sum_sliceAt_card, hS]
  have hmaxA : ∀ s, a s ≤ R := by
    intro s
    dsimp only [a]
    calc
      (sliceAt S s).card ≤ (S.filter (fun v => lastSym v = s)).card := by
        unfold sliceAt
        exact Finset.card_image_le
      _ ≤ S.card := Finset.card_filter_le _ _
      _ = R := hS
  have hmemList : sortedSliceList N a ∈ sortedLists R (N + 1) R :=
    sortedSliceList_mem N R a hsumA hmaxA
  have hPleR : P ≤ R := by
    dsimp only [P, projectionPool]
    exact (Finset.card_image_le (s := S) (f := projLast)).trans_eq hS
  have hPmem : P ∈ List.range (R + 1) := by
    rw [List.mem_range]
    omega
  have hleP : listLeP (sortedSliceList N a) P = true := by
    rw [listLeP_eq_true_iff]
    intro x hx
    rw [mem_sortedSliceList_iff] at hx
    obtain ⟨s, rfl⟩ := hx
    dsimp only [P, a]
    exact Finset.card_le_card (sliceAt_subset_pool S s)
  have hleMax : (sortedSliceList N a).all (fun x => decide (x ≤ maxSlice)) = true := by
    rw [List.all_eq_true]
    intro x hx
    rw [mem_sortedSliceList_iff] at hx
    obtain ⟨s, rfl⟩ := hx
    simp only [decide_eq_true_eq]
    by_cases h0 : a s = 0
    · omega
    · exact hmaxlice (a s) (Nat.pos_of_ne_zero h0) (hmaxA s)
  have hall := List.all_eq_true.mp hcheck
  have hrow := hall (sortedSliceList N a) hmemList
  have hrow2 := List.all_eq_true.mp hrow P hPmem
  have hdec : target ≤ plainBoundListFull N K R P (sortedSliceList N a) φ := by
    have hguard : (!listLeP (sortedSliceList N a) P) = false := by
      simp [hleP]
    have hguardMax : (!(sortedSliceList N a).all (fun x => decide (x ≤ maxSlice))) = false := by
      simp [hleMax]
    simp only [hguard, hguardMax, Bool.false_or, decide_eq_true_eq] at hrow2
    exact hrow2
  have hplain_eq : plainBound N K R P a φ =
      plainBoundListFull N K R P (sortedSliceList N a) φ := by
    rw [plainBound_eq_listFull]
    exact (plainBoundListFull_perm N K R P φ (sortedSliceList_perm N a)).symm
  have hplain := plainBound_le_external_neighbors (N := N) (K := K) (R := R) (P := P)
    S hS rfl φ (by
      intro x hx
      exact hφ x hx)
  rw [hplain_eq] at hplain
  have htarget : target ≤ external_neighbors S := hdec.trans hplain
  rw [hext] at htarget
  exact htarget

/-! ## Base profile `A(n,1)` -/

def arrVertexOneEquiv (n : ℕ) : ArrVertex n 1 ≃ Fin n where
  toFun v := v.val ⟨0, by decide⟩
  invFun x := ⟨fun _ => x, by intro i j _; fin_cases i; fin_cases j; rfl⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    fin_cases i
    rfl
  right_inv x := rfl

lemma card_arrVertex_one (n : ℕ) : Fintype.card (ArrVertex n 1) = n := by
  calc
    Fintype.card (ArrVertex n 1) = Fintype.card (Fin n) :=
      Fintype.card_congr (arrVertexOneEquiv n)
    _ = n := Fintype.card_fin n

lemma exists_card_arrVertex_of_le {N K R : ℕ}
    (h : R ≤ Fintype.card (ArrVertex N K)) :
    ∃ V : Finset (ArrVertex N K), V.card = R := by
  have h' : R ≤ (Finset.univ : Finset (ArrVertex N K)).card := by
    simpa using h
  obtain ⟨V, -, hV⟩ := Finset.exists_subset_card_eq h'
  exact ⟨V, hV⟩

lemma arr_adjacent_one_of_ne {n : ℕ} {u v : ArrVertex n 1} (h : u ≠ v) :
    arr_adjacent u v := by
  unfold arr_adjacent
  have hne : u.val ⟨0, by decide⟩ ≠ v.val ⟨0, by decide⟩ := by
    intro h0
    apply h
    apply Subtype.ext
    funext i
    fin_cases i
    exact h0
  have hfilter :
      (Finset.univ.filter (fun p : Fin 1 => u.val p ≠ v.val p)) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro p _
    fin_cases p
    exact hne
  rw [hfilter]
  simp

lemma external_neighbors_oneCoord {n : ℕ} (S : Finset (ArrVertex n 1))
    (hS : S.Nonempty) : external_neighbors S = n - S.card := by
  have hset : extBoundarySet S = (Finset.univ : Finset (ArrVertex n 1)) \ S := by
    ext w
    constructor
    · intro hw
      unfold extBoundarySet at hw
      rw [Finset.mem_filter] at hw
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw.2.1⟩
    · intro hw
      rw [Finset.mem_sdiff] at hw
      unfold extBoundarySet
      rw [Finset.mem_filter]
      obtain ⟨v, hv⟩ := hS
      have hvne : v ≠ w := fun h => hw.2 (h ▸ hv)
      exact ⟨Finset.mem_univ _, hw.2, v, hv, arr_adjacent_one_of_ne hvne⟩
  rw [external_neighbors_eq_card_extBoundarySet, hset, Finset.card_sdiff,
    Finset.inter_univ, Finset.card_univ, card_arrVertex_one]

lemma boundary_profile_oneCoord_eq {n R : ℕ} (hR1 : 1 ≤ R) (hRn : R ≤ n) :
    boundary_profile R n 1 = n - R := by
  have hex : ∃ V : Finset (ArrVertex n 1), V.card = R :=
    exists_card_arrVertex_of_le (by simpa [card_arrVertex_one] using hRn)
  obtain ⟨S, hS, heq⟩ := boundary_profile_attained hex
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  rw [← heq, external_neighbors_oneCoord S hne, hS]

lemma phi61_sound : ∀ a, 0 < a → phi61 a ≤ boundary_profile a 6 1 := by
  intro a ha
  by_cases ha6 : a ≤ 6
  · have h := boundary_profile_oneCoord_eq (n := 6) (R := a) (by omega) ha6
    rw [h]
    exact le_of_eq rfl
  · have hzero : phi61 a = 0 := by
      unfold phi61
      omega
    rw [hzero]
    exact Nat.zero_le _

/-! ## Finite profile certificates -/

def checkAll72 : Bool :=
  (List.range 17).all fun R => checkProfile 6 1 R 16 (phi72 R) phi61

def checkAll83 : Bool :=
  (List.range 17).all fun R => checkProfile 7 2 R 16 (phi83 R) phi72

lemma checkAll72_true : checkAll72 = true := by decide
lemma checkAll83_true : checkAll83 = true := by decide
lemma checkUnique94_true : checkUnique94 = true := by decide

lemma phi72_zero_of_gt {a : ℕ} (ha : 16 < a) : phi72 a = 0 := by
  unfold phi72
  split <;> omega

lemma phi83_zero_of_gt {a : ℕ} (ha : 16 < a) : phi83 a = 0 := by
  unfold phi83
  split <;> omega

lemma profile_72_lower {R : ℕ} (hR1 : 1 ≤ R) (hR16 : R ≤ 16) :
    phi72 R ≤ boundary_profile R 7 2 := by
  have hmem : R ∈ List.range 17 := by
    rw [List.mem_range]
    omega
  have hcheck : checkProfile 6 1 R 16 (phi72 R) phi61 = true :=
    List.all_eq_true.mp checkAll72_true R hmem
  apply profile_lower_of_check (maxSlice := 16) phi61_sound hcheck
  · have hcard : Fintype.card (ArrVertex (6 + 1) (1 + 1)) = 42 := by decide
    exact exists_card_arrVertex_of_le (by omega)
  · intro a ha haR
    omega

lemma phi72_sound : ∀ a, 0 < a → phi72 a ≤ boundary_profile a 7 2 := by
  intro a ha
  by_cases ha16 : a ≤ 16
  · exact profile_72_lower (by omega) ha16
  · rw [phi72_zero_of_gt (by omega)]
    exact Nat.zero_le _

lemma profile_83_lower {R : ℕ} (hR1 : 1 ≤ R) (hR16 : R ≤ 16) :
    phi83 R ≤ boundary_profile R 8 3 := by
  have hmem : R ∈ List.range 17 := by
    rw [List.mem_range]
    omega
  have hcheck : checkProfile 7 2 R 16 (phi83 R) phi72 = true :=
    List.all_eq_true.mp checkAll83_true R hmem
  apply profile_lower_of_check (maxSlice := 16) phi72_sound hcheck
  · have hcard : Fintype.card (ArrVertex (7 + 1) (2 + 1)) = 336 := by
      set_option maxRecDepth 10000 in
      decide
    exact exists_card_arrVertex_of_le (by omega)
  · intro a ha haR
    omega

lemma phi83_sound : ∀ a, 0 < a → phi83 a ≤ boundary_profile a 8 3 := by
  intro a ha
  by_cases ha16 : a ≤ 16
  · exact profile_83_lower (by omega) ha16
  · rw [phi83_zero_of_gt (by omega)]
    exact Nat.zero_le _

/-! ## Unique low state at `A(9,4), R=16` -/

lemma sliceAt_card_eq_filter_card {N K : ℕ}
    (S : Finset (ArrVertex (N + 1) (K + 1))) (s : Fin (N + 1)) :
    (sliceAt S s).card =
      (S.filter (fun v => lastSym v = s)).card := by
  classical
  let A := S.filter (fun v => lastSym v = s)
  have hcard : A.card = (sliceAt S s).card := by
    refine Finset.card_nbij (fun v : ArrVertex (N + 1) (K + 1) => projLast v) ?_ ?_ ?_
    · intro v hv
      have hv' : v ∈ S ∧ lastSym v = s := by simpa [A] using hv
      change projLast v ∈ sliceAt S s
      rw [mem_sliceAt]
      exact ⟨v, hv'.1, hv'.2, rfl⟩
    · intro u hu v hv heq
      have hu' : u ∈ S ∧ lastSym u = s := by simpa [A] using hu
      have hv' : v ∈ S ∧ lastSym v = s := by simpa [A] using hv
      exact eq_of_projLast_eq_of_lastSym_eq heq (by rw [hu'.2, hv'.2])
    · intro q hq
      change q ∈ sliceAt S s at hq
      obtain ⟨v, hv, hlast, hproj⟩ := mem_sliceAt.mp hq
      refine ⟨v, ?_, hproj⟩
      change v ∈ A
      have : v ∈ S ∧ lastSym v = s := ⟨hv, hlast⟩
      simpa [A] using this
  exact hcard.symm

lemma unique_a94_last (S : Finset (ArrVertex 9 4)) (hS : S.card = 16)
    (hbd : external_neighbors S ≤ 131) :
    let a : Fin 9 → ℕ := fun s => (sliceAt S s).card
    let P := (projectionPool S).card
    sortedSliceList 8 a = targetList94 ∧ P = 8 := by
  classical
  let a : Fin 9 → ℕ := fun s => (sliceAt S s).card
  let P := (projectionPool S).card
  have hsumA : (∑ s, a s) = 16 := by
    dsimp only [a]
    rw [sum_sliceAt_card, hS]
  have hmaxA : ∀ s, a s ≤ 16 := by
    intro s
    dsimp only [a]
    calc
      (sliceAt S s).card ≤ (S.filter (fun v => lastSym v = s)).card := by
        rw [sliceAt_card_eq_filter_card]
      _ ≤ S.card := Finset.card_filter_le _ _
      _ = 16 := hS
  have hmemList : sortedSliceList 8 a ∈ sortedLists 16 9 16 :=
    sortedSliceList_mem 8 16 a hsumA hmaxA
  have hPle16 : P ≤ 16 := by
    dsimp only [P, projectionPool]
    exact (Finset.card_image_le (s := S) (f := projLast)).trans_eq hS
  have hPmem : P ∈ List.range 17 := by
    rw [List.mem_range]
    omega
  have hleP : listLeP (sortedSliceList 8 a) P = true := by
    rw [listLeP_eq_true_iff]
    intro x hx
    rw [mem_sortedSliceList_iff] at hx
    obtain ⟨s, rfl⟩ := hx
    dsimp only [P, a]
    exact Finset.card_le_card (sliceAt_subset_pool S s)
  have hcheck := checkUnique94_true
  unfold checkUnique94 at hcheck
  have hall := List.all_eq_true.mp hcheck
  have hrow := hall (sortedSliceList 8 a) hmemList
  have hrow2 := List.all_eq_true.mp hrow P hPmem
  have hguard : (!listLeP (sortedSliceList 8 a) P) = false := by
    simp [hleP]
  have hplain_eq : plainBound 8 3 16 P a phi83 =
      plainBoundListFull 8 3 16 P (sortedSliceList 8 a) phi83 := by
    rw [plainBound_eq_listFull]
    exact (plainBoundListFull_perm 8 3 16 P phi83 (sortedSliceList_perm 8 a)).symm
  have hplain := plainBound_le_external_neighbors (N := 8) (K := 3) (R := 16) (P := P)
    S hS rfl phi83 (by intro x hx; exact phi83_sound x hx)
  rw [hplain_eq] at hplain
  have hbound_le : plainBoundListFull 8 3 16 P (sortedSliceList 8 a) phi83 ≤ 131 :=
    hplain.trans hbd
  have hnot132 : ¬ 132 ≤ plainBoundListFull 8 3 16 P (sortedSliceList 8 a) phi83 := by
    omega
  have hdec132 : decide (132 ≤ plainBoundListFull 8 3 16 P
      (sortedSliceList 8 a) phi83) = false := by
    simp [hnot132]
  simp only [hguard, hdec132, Bool.false_or] at hrow2
  have hl : sortedSliceList 8 a = targetList94 := by
    by_contra h
    simp [h] at hrow2
  have hP8 : P = 8 := by
    by_contra h
    simp [h] at hrow2
  exact ⟨hl, hP8⟩

/-! ## Coordinate permutation symmetry -/

def permCoordWord (σ : Equiv.Perm (Fin 4)) (v : ArrVertex 9 4) : ArrVertex 9 4 :=
  ⟨fun i => v.val (σ i), by
    intro i j hij
    exact σ.injective (v.2 hij)⟩

def permCoordEquiv (σ : Equiv.Perm (Fin 4)) : ArrVertex 9 4 ≃ ArrVertex 9 4 where
  toFun := permCoordWord σ
  invFun := permCoordWord σ.symm
  left_inv v := by
    apply Subtype.ext
    funext i
    simp [permCoordWord]
  right_inv v := by
    apply Subtype.ext
    funext i
    simp [permCoordWord]

lemma mem_extBoundarySet_iff {n k : ℕ} {V : Finset (ArrVertex n k)}
    {w : ArrVertex n k} :
    w ∈ extBoundarySet V ↔ w ∉ V ∧ ∃ v ∈ V, arr_adjacent v w := by
  simp [extBoundarySet]

lemma arr_adjacent_permCoord_iff (σ : Equiv.Perm (Fin 4))
    (u v : ArrVertex 9 4) :
    arr_adjacent (permCoordWord σ u) (permCoordWord σ v) ↔ arr_adjacent u v := by
  unfold arr_adjacent
  let A := Finset.univ.filter (fun i : Fin 4 => u.val i ≠ v.val i)
  let B := Finset.univ.filter (fun i : Fin 4 =>
    (permCoordWord σ u).val i ≠ (permCoordWord σ v).val i)
  have hB : B = A.image σ.symm := by
    ext i
    simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · intro hi
      refine ⟨σ i, ?_, by simp⟩
      simpa [permCoordWord] using hi
    · rintro ⟨j, hj, rfl⟩
      simpa [permCoordWord] using hj
  have hcard : B.card = A.card := by
    rw [hB, Finset.card_image_of_injective _ σ.symm.injective]
  change B.card = 1 ↔ A.card = 1
  rw [hcard]

lemma permCoordWord_symm_apply (σ : Equiv.Perm (Fin 4)) (v : ArrVertex 9 4) :
    permCoordWord σ (permCoordWord σ.symm v) = v := by
  apply Subtype.ext
  funext i
  simp [permCoordWord]

lemma permCoordWord_apply_symm (σ : Equiv.Perm (Fin 4)) (v : ArrVertex 9 4) :
    permCoordWord σ.symm (permCoordWord σ v) = v := by
  apply Subtype.ext
  funext i
  simp [permCoordWord]

lemma external_neighbors_image_permCoord (σ : Equiv.Perm (Fin 4))
    (S : Finset (ArrVertex 9 4)) :
    external_neighbors (S.image (permCoordWord σ)) = external_neighbors S := by
  classical
  rw [external_neighbors_eq_card_extBoundarySet, external_neighbors_eq_card_extBoundarySet]
  have hset : extBoundarySet (S.image (permCoordWord σ)) =
      (extBoundarySet S).image (permCoordWord σ) := by
    ext w
    constructor
    · intro hw
      rw [mem_extBoundarySet_iff] at hw
      obtain ⟨hwS, v, hvS, hadj⟩ := hw
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hvS
      rw [Finset.mem_image]
      refine ⟨permCoordWord σ.symm w, ?_, permCoordWord_symm_apply σ w⟩
      rw [mem_extBoundarySet_iff]
      refine ⟨?_, x, hxS, ?_⟩
      · intro hmem
        apply hwS
        rw [Finset.mem_image]
        exact ⟨permCoordWord σ.symm w, hmem, permCoordWord_symm_apply σ w⟩
      · have hleft : arr_adjacent (permCoordWord σ x)
            (permCoordWord σ (permCoordWord σ.symm w)) := by
          rw [permCoordWord_symm_apply]
          exact hadj
        exact (arr_adjacent_permCoord_iff σ x (permCoordWord σ.symm w)).mp hleft
    · intro hw
      rw [Finset.mem_image] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      rw [mem_extBoundarySet_iff] at hx ⊢
      obtain ⟨hxS, v, hvS, hadj⟩ := hx
      refine ⟨?_, permCoordWord σ v, ?_, ?_⟩
      · intro hmem
        obtain ⟨y, hyS, hyx⟩ := Finset.mem_image.mp hmem
        apply hxS
        have hy : y = x := (permCoordEquiv σ).injective hyx
        exact hy ▸ hyS
      · rw [Finset.mem_image]
        exact ⟨v, hvS, rfl⟩
      · exact (arr_adjacent_permCoord_iff σ v x).mpr hadj
  have hinj : Function.Injective (permCoordWord σ) := fun u v h =>
    (permCoordEquiv σ).injective h
  rw [hset, Finset.card_image_of_injective _ hinj]

/-- The last-coordinate symbol set of a permuted set is the corresponding
coordinate symbol set of the original set. -/
lemma coordSymbols_image_permCoord_last (σ : Equiv.Perm (Fin 4))
    (S : Finset (ArrVertex 9 4)) (p : Fin 4)
    (hσ : σ (Fin.last 3) = p) :
    coordSymbols (S.image (permCoordWord σ)) (Fin.last 3) = coordSymbols S p := by
  ext x
  unfold coordSymbols
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, ⟨v, hv, rfl⟩, hx⟩
    refine ⟨v, hv, ?_⟩
    rw [← hσ]
    exact hx
  · rintro ⟨v, hv, hx⟩
    refine ⟨permCoordWord σ v, ⟨v, hv, rfl⟩, ?_⟩
    change v.val (σ (Fin.last 3)) = x
    rw [hσ]
    exact hx

lemma sliceAt_pos_of_lastSym_mem {S : Finset (ArrVertex 9 4)}
    {s : Fin 9} {v : ArrVertex 9 4} (hv : v ∈ S) (hl : lastSym v = s) :
    0 < (sliceAt S s).card := by
  rw [sliceAt_card_eq_filter_card]
  apply Finset.card_pos.mpr
  refine ⟨v, ?_⟩
  rw [Finset.mem_filter]
  exact ⟨hv, hl⟩

lemma coordSymbols_last_subset_support (T : Finset (ArrVertex 9 4)) :
    coordSymbols T (Fin.last 3) ⊆
      Finset.univ.filter (fun s : Fin 9 =>
        (sliceAt T s).card ≠ 0) := by
  intro x hx
  unfold coordSymbols at hx
  rw [Finset.mem_image] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have hpos : 0 < (sliceAt T (v.val (Fin.last 3))).card :=
    sliceAt_pos_of_lastSym_mem hv rfl
  omega

lemma support_card_le_two_of_sorted_eq_target
    (a : Fin 9 → ℕ) (hl : sortedSliceList 8 a = targetList94)
    (hsum : (∑ s, a s) = 16) :
    (Finset.univ.filter (fun s : Fin 9 => a s ≠ 0)).card ≤ 2 := by
  let U := Finset.univ.filter (fun s : Fin 9 => a s ≠ 0)
  have hmem : ∀ s, a s ∈ targetList94 := by
    intro s
    have hx : a s ∈ sortedSliceList 8 a := by
      rw [mem_sortedSliceList_iff]
      exact ⟨s, rfl⟩
    rw [hl] at hx
    exact hx
  have hval : ∀ s ∈ U, a s = 8 := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have hmemt := hmem s
    simp only [targetList94, List.mem_cons, List.not_mem_nil, or_false] at hmemt
    omega
  have hsumU : (∑ s ∈ U, a s) = 16 := by
    calc
      (∑ s ∈ U, a s) = ∑ s : Fin 9, (if a s ≠ 0 then a s else 0) := by
        rw [Finset.sum_filter]
      _ = ∑ s : Fin 9, a s := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases h : a s = 0 <;> simp [h]
      _ = 16 := hsum
  have hsum8 : (∑ s ∈ U, a s) = 8 * U.card := by
    calc
      (∑ s ∈ U, a s) = ∑ _s ∈ U, 8 := Finset.sum_congr rfl hval
      _ = U.card * 8 := by simp
      _ = 8 * U.card := by ring
  have hEq : 8 * U.card = 16 := by
    rw [← hsum8, hsumU]
  change U.card ≤ 2
  omega

lemma coordSymbols_card_le_two_of_boundary_le131
    (S : Finset (ArrVertex 9 4)) (hS : S.card = 16)
    (hbd : external_neighbors S ≤ 131) :
    ∀ p : Fin 4, (coordSymbols S p).card ≤ 2 := by
  intro p
  let σ : Equiv.Perm (Fin 4) := Equiv.swap (Fin.last 3) p
  let T := S.image (permCoordWord σ)
  have hσ : σ (Fin.last 3) = p := by
    dsimp only [σ]
    by_cases hp : p = Fin.last 3
    · subst hp
      simp
    · rw [Equiv.swap_apply_left]
  have hTcard : T.card = 16 := by
    dsimp only [T]
    rw [Finset.card_image_of_injective]
    · exact hS
    · exact (permCoordEquiv σ).injective
  have hTbd : external_neighbors T ≤ 131 := by
    dsimp only [T]
    rw [external_neighbors_image_permCoord]
    exact hbd
  obtain ⟨hl, _⟩ := unique_a94_last T hTcard hTbd
  let a : Fin 9 → ℕ := fun s => (sliceAt T s).card
  have hsumA : (∑ s, a s) = 16 := by
    dsimp only [a]
    rw [sum_sliceAt_card, hTcard]
  have hsup : (Finset.univ.filter (fun s : Fin 9 => a s ≠ 0)).card ≤ 2 :=
    support_card_le_two_of_sorted_eq_target a hl hsumA
  have hcoordEq : coordSymbols T (Fin.last 3) = coordSymbols S p :=
    coordSymbols_image_permCoord_last σ S p hσ
  have hsub : coordSymbols T (Fin.last 3) ⊆
      Finset.univ.filter (fun s : Fin 9 => a s ≠ 0) :=
    coordSymbols_last_subset_support T
  rw [← hcoordEq]
  exact (Finset.card_le_card hsub).trans hsup

/-- The binary-box closure: any 16-set in `A(9,4)` with external boundary at
most 131 is a full pairwise-disjoint binary product box. -/
theorem binary_box_of_boundary_le131 (Q : Finset (ArrVertex 9 4))
    (hcard : Q.card = 16) (hbd : external_neighbors Q ≤ 131) :
    let S : Fin 4 → Finset (Fin 9) := fun p => coordSymbols Q p
    (∀ p, (S p).card = 2) ∧
      (∀ p q : Fin 4, p ≠ q → Disjoint (S p) (S q)) ∧
      (∀ v : ArrVertex 9 4, v ∈ Q ↔ ∀ p, v.val p ∈ S p) :=
  eq_symbolBox_of_coordSymbols_card_le_two Q hcard
    (coordSymbols_card_le_two_of_boundary_le131 Q hcard hbd)

end

end Arrangement
