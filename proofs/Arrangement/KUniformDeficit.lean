import Arrangement.AllKRigidBound
import Arrangement.XiTwoThirds
import Arrangement.ArrangementExtraconnectivity
import Arrangement.LevRudnevDeficit
import Arrangement.SliceBasic
import Arrangement.HullSliceRecurrence
import Arrangement.LevRudnevSlopeLinear

/-!
# The starred defect and Section 0 of the `K`-uniform slope proof

`starDefect S = E_seq |S| - (|S| K - U(S))` is the difference between the
cube isoperimetric maximum and the actual defect. This file develops its basic
properties from `docs/k-uniform-slope.md`: nonnegativity (`S1`), the marked
defect formula, the slice decomposition (`S3`), and the nonnegative slice
defect (`S4`).
-/

namespace Arrangement

open Finset Classical

noncomputable section

/-! ## The marked defect -/

/-- The starred deficit `D^*(S) = f(|S|) - e(S) = E_seq |S| - (|S| K - U(S))`. -/
def starDefect {n K : ℕ} (S : Finset (ArrVertex n K)) : ℕ :=
  E_seq S.card - Claims.PaperLevel.defect S

/-- The defect is at most the binary cube-edge function `f = E_seq`. -/
theorem defect_le_E_seq {n K : ℕ} (S : Finset (ArrVertex n K)) :
    Claims.PaperLevel.defect S ≤ E_seq S.card := by
  have h := sum_unique_roots_lower_bound S.card S (rfl : S.card = S.card)
  unfold Claims.PaperLevel.defect
  omega

theorem starDefect_nonneg {n K : ℕ} (S : Finset (ArrVertex n K)) :
    0 ≤ starDefect S := Nat.zero_le _

/-- Additive form of the starred defect. -/
theorem starDefect_add_defect {n K : ℕ} (S : Finset (ArrVertex n K)) :
    starDefect S + Claims.PaperLevel.defect S = E_seq S.card := by
  have h := defect_le_E_seq S
  unfold starDefect
  omega

/-- The same quantity with multiplication on the other side. -/
theorem starDefect_eq {n K : ℕ} (S : Finset (ArrVertex n K)) :
    starDefect S = E_seq S.card + sum_unique_roots S - S.card * K := by
  have h := defect_le_E_seq S
  have hU := sum_unique_roots_le S
  unfold starDefect Claims.PaperLevel.defect at h ⊢
  omega

/-- Starred deficit in terms of the `E_seq` function and the edge count. -/
theorem starDefect_nonneg' {n K : ℕ} (S : Finset (ArrVertex n K)) :
    Claims.PaperLevel.defect S ≤ E_seq S.card := defect_le_E_seq S

/-- The cube defect `cube K R = K R - sigma_K R` is at most `E_seq R`, i.e.
`K R - sigma_K R ≤ f(R)`, which is (S2) of the hand proof. -/
theorem cube_le_E_seq (K R : ℕ) : cube K R ≤ E_seq R := by
  by_cases hR : R = 0
  · subst hR
    simp [cube]
  by_cases hK : K = 0
  · subst hK
    simp [cube]
  have hK1 : 1 ≤ K := by omega
  have hR1 : 1 ≤ R := by omega
  -- A set in A(K·R, K) realises the cube defect.
  obtain ⟨Q, hc, hd, -, -, -⟩ :=
    Fam_all (n := K * R) hR1 K hK1 le_rfl
  have hcard : (Q R).card = R := hc R le_rfl
  have hdefect : Claims.PaperLevel.defect (Q R) = cube K R :=
    hd R le_rfl
  have hle := defect_le_E_seq (Q R)
  rw [hcard, hdefect] at hle
  exact hle

/-- (S2): the ordinary deficit is at most the starred deficit. -/
theorem delta_le_starDefect {n K : ℕ} (S : Finset (ArrVertex n K)) :
    sum_unique_roots S - sigma K S.card ≤ starDefect S := by
  have hcube := cube_le_E_seq K S.card
  have hsig : sigma K S.card ≤ sum_unique_roots S := sigma_le_sum_unique_roots S
  have hU := sum_unique_roots_le S
  have hdef := defect_le_E_seq S
  have hmul : S.card * K = K * S.card := Nat.mul_comm _ _
  unfold cube at hcube
  unfold starDefect Claims.PaperLevel.defect at hdef ⊢
  omega

/-- Equality of ordinary and starred deficits on the ternary band. -/
theorem delta_eq_starDefect_of_ternary {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n K)) (hR : 1 ≤ S.card)
    (hband : S.card ≤ 3 * 2 ^ (K - 1)) :
    sum_unique_roots S - sigma K S.card = starDefect S := by
  have h := (sigma_add_E_seq_eq_iff (K := K) (R := S.card) hK hR).2 hband
  have hsig : sigma K S.card ≤ sum_unique_roots S := sigma_le_sum_unique_roots S
  have hU := sum_unique_roots_le S
  have hdef := defect_le_E_seq S
  unfold starDefect Claims.PaperLevel.defect at hdef ⊢
  have hmul : S.card * K = K * S.card := Nat.mul_comm _ _
  omega

/-! ## Slicing the starred defect along the last coordinate -/

/-- The starred slice defect along the last coordinate:
`(P - M) + (E(R) - ((R - M) + sum_s E(a_s)))`, where `M` is the largest
slice and `P` the projection pool. -/
def starDeltaLast {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) : ℕ :=
  ((projectionPool S).card - maxSliceSize S) +
    (E_seq S.card -
      ((S.card - maxSliceSize S) + ∑ s : Fin n, E_seq (sliceAt S s).card))

/-- (S3): the starred defect of a set splits as the starred slice delta plus
the starred defects of its slices. -/
theorem starDefect_last_decomposition {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) :
    starDefect S = starDeltaLast S +
      ∑ s : Fin n, starDefect (sliceAt S s) := by
  have h := deficit_slice_decomposition S
  have hdef := defect_le_E_seq S
  unfold starDefect at hdef ⊢
  unfold starDeltaLast
  dsimp only [Claims.PaperLevel.defect] at hdef ⊢
  omega

/-- Starred slice delta in a form using only the pool size and the slice
`E_seq` values. -/
theorem starDeltaLast_eq {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) :
    starDeltaLast S =
      (projectionPool S).card + E_seq S.card -
        (S.card + ∑ s : Fin n, E_seq (sliceAt S s).card) := by
  have h := deficit_slice_decomposition S
  have hP : maxSliceSize S ≤ (projectionPool S).card := h.1
  have hE : (S.card - maxSliceSize S) +
      ∑ s : Fin n, E_seq (sliceAt S s).card ≤ E_seq S.card := h.2.1
  have hPR : (projectionPool S).card ≤ S.card := card_pool_le S
  have hM : maxSliceSize S ≤ S.card := hP.trans hPR
  unfold starDeltaLast
  omega

/-- The slice sizes of a set are all at most the projection pool. -/
theorem slice_card_le_pool {n K : ℕ} (S : Finset (ArrVertex n (K + 1)))
    (s : Fin n) : (sliceAt S s).card ≤ (projectionPool S).card :=
  card_sliceAt_le_pool S s

/-- The projection pool has at most `|S|` points. -/
theorem pool_card_le_card {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) :
    (projectionPool S).card ≤ S.card := card_pool_le S

/-! ## Nonnegative slice delta (`S4`) for a list of parts -/

/-- For a list of part sizes `l` with sum `R` and maximum at most `P`, the
quantity `P + E_seq R - R - sum E_seq l ~=~ P - R + f(R) - sum f(parts)`
is nonnegative. -/
theorem starDeltaList_nonneg (l : List ℕ) (P : ℕ)
    (hmax : l.foldr max 0 ≤ P) :
    (l.map E_seq).sum + l.sum ≤ P + E_seq l.sum := by
  have h := E_seq_list_sum_le l P hmax
  omega

/-- For the list of active slice sizes of a set, the starred slice delta is
nonnegative. -/
theorem starDeltaLast_nonneg {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) :
    0 ≤ starDeltaLast S := by
  have hE : (S.card - maxSliceSize S) +
      ∑ s : Fin n, E_seq (sliceAt S s).card ≤ E_seq S.card :=
    (deficit_slice_decomposition S).2.1
  have hP : maxSliceSize S ≤ (projectionPool S).card :=
    (deficit_slice_decomposition S).1
  unfold starDeltaLast
  omega

/-! ## Merging slices (`Lemma 2`, starred) -/

/-- The active last-coordinate slices of a set. -/
def activeSlices {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun s => 0 < (sliceAt S s).card)

lemma mem_activeSlices {n K : ℕ} {S : Finset (ArrVertex n (K + 1))} {s : Fin n} :
    s ∈ activeSlices S ↔ 0 < (sliceAt S s).card := by
  simp [activeSlices]

lemma sum_E_seq_slice_eq_active {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) :
    ∑ s ∈ activeSlices S, E_seq (sliceAt S s).card =
      ∑ s : Fin n, E_seq (sliceAt S s).card := by
  refine Finset.sum_subset (f := fun s => E_seq (sliceAt S s).card)
    (s₁ := activeSlices S) (s₂ := Finset.univ) (Finset.subset_univ _) ?_
  intro s _ hs
  simp only [activeSlices, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have h0 : (sliceAt S s).card = 0 := by omega
  rw [h0]
  rfl

lemma sum_slice_active {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) :
    ∑ s ∈ activeSlices S, (sliceAt S s).card = S.card := by
  rw [← sum_card_sliceAt S]
  refine Finset.sum_subset (f := fun s => (sliceAt S s).card)
    (s₁ := activeSlices S) (s₂ := Finset.univ) (Finset.subset_univ _) ?_
  intro s _ hs
  simp only [activeSlices, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  omega

/-- The slice delta written for a list of component sizes on an index set. -/
def compDelta {ι : Type*} (P R : ℕ) (w : ι → ℕ) (U : Finset ι) : ℕ :=
  (P + E_seq R) - (R + ∑ s ∈ U, E_seq (w s))

lemma starDeltaLast_eq_compDelta {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) :
    starDeltaLast S =
      compDelta (projectionPool S).card S.card (fun s => (sliceAt S s).card)
        (activeSlices S) := by
  rw [starDeltaLast_eq]
  unfold compDelta
  rw [sum_E_seq_slice_eq_active]

/-- Finset form of generalized subadditivity of `E_seq`. -/
lemma E_seq_finset_sum_le {ι : Type*} (U : Finset ι) (w : ι → ℕ) (P : ℕ)
    (hle : ∀ s ∈ U, w s ≤ P) :
    (∑ s ∈ U, E_seq (w s)) + (∑ s ∈ U, w s) - P ≤ E_seq (∑ s ∈ U, w s) := by
  classical
  let l : List ℕ := U.toList.map w
  have hlsum : l.sum = ∑ s ∈ U, w s := by
    dsimp [l]
    exact Finset.sum_map_toList U w
  have hfold : l.foldr max 0 ≤ P := by
    apply fz_foldr_max_le
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact hle s (Finset.mem_toList.mp hs)
  have h := E_seq_list_sum_le l P hfold
  have hmapE : (l.map E_seq).sum = ∑ s ∈ U, E_seq (w s) := by
    dsimp [l]
    rw [List.map_map]
    simp
  rw [hlsum] at h
  rw [hmapE] at h
  simpa [hlsum] using h

/-- Exact upper-bound form of the `E_seq` subadditivity for component sizes. -/
lemma compDelta_bound {ι : Type*} {P R : ℕ} {w : ι → ℕ} {U : Finset ι}
    (hsum : ∑ s ∈ U, w s = R) (hle : ∀ s ∈ U, w s ≤ P) :
    R + (∑ s ∈ U, E_seq (w s)) ≤ P + E_seq R := by
  have h := E_seq_finset_sum_le U w P hle
  rw [hsum] at h
  omega

/-- One merge step: merge the smaller component at `s` into the larger at `t`. -/
lemma merge_step_invariants {ι : Type*} [DecidableEq ι]
    (a : ι → ℕ) (P R : ℕ) (U D : Finset ι) (w : ι → ℕ) (s t : ι)
    (hs : s ∈ U) (ht : t ∈ U) (hst : s ≠ t)
    (hsmall : w s ≤ w t) (hmerge : w s + w t ≤ P)
    (hUD : Disjoint U D) (_hunion : U ∪ D = (U ∪ D))
    (hwpos : ∀ x ∈ U, 1 ≤ w x) (hwP : ∀ x ∈ U, w x ≤ P)
    (hsum : ∑ x ∈ U, w x = R) (hrep : ∀ x ∈ U, a x ≤ w x) :
    let U1 := U.erase s
    let D1 := insert s D
    let w1 := Function.update w t (w s + w t)
    Disjoint U1 D1 ∧ U1 ∪ D1 = U ∪ D ∧
    (∀ x ∈ U1, 1 ≤ w1 x) ∧ (∀ x ∈ U1, w1 x ≤ P) ∧
    (∑ x ∈ U1, w1 x = R) ∧ (∀ x ∈ U1, a x ≤ w1 x) ∧
    U1.card < U.card ∧
    (∑ x ∈ D1, a x) + compDelta P R w1 U1 ≤
      (∑ x ∈ D, a x) + compDelta P R w U := by
  intro U1 D1 w1
  have hsD : s ∉ D := by
    intro h
    have := Finset.disjoint_left.mp hUD hs
    exact this h
  have htU1 : t ∈ U1 := Finset.mem_erase.mpr ⟨hst.symm, ht⟩
  have hU1sub : U1 ⊆ U := Finset.erase_subset s U
  have hw1t : w1 t = w s + w t := by
    simp [w1]
  have hw1_ne : ∀ x, x ≠ t → w1 x = w x := by
    intro x hx
    simp [w1, hx]
  constructor
  · -- disjointness
    rw [Finset.disjoint_left]
    intro x hxU1 hxD1
    rw [Finset.mem_erase] at hxU1
    rw [Finset.mem_insert] at hxD1
    rcases hxD1 with rfl | hxD
    · exact hxU1.1 rfl
    · exact Finset.disjoint_left.mp hUD hxU1.2 hxD
  constructor
  · ext x
    simp only [U1, D1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    constructor
    · intro h
      rcases h with h | h | h
      · exact Or.inl h.2
      · rw [h]; exact Or.inl hs
      · exact Or.inr h
    · intro h
      rcases h with hU | hD
      · by_cases hxs : x = s
        · rw [hxs]; exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨hxs, hU⟩
      · exact Or.inr (Or.inr hD)
  constructor
  · intro x hx
    rw [Finset.mem_erase] at hx
    by_cases hxt : x = t
    · rw [hxt]
      rw [hw1t]
      have := hwpos t ht
      omega
    · rw [hw1_ne x hxt]
      exact hwpos x hx.2
  constructor
  · intro x hx
    rw [Finset.mem_erase] at hx
    by_cases hxt : x = t
    · rw [hxt]
      rw [hw1t]
      exact hmerge
    · rw [hw1_ne x hxt]
      exact hwP x hx.2
  constructor
  · -- sum of weights is preserved
    have h1 := Finset.add_sum_erase U1 w1 htU1
    have h2 := Finset.add_sum_erase U w hs
    have h3 := Finset.add_sum_erase (U.erase s) w htU1
    have hrest : ∑ x ∈ U1.erase t, w1 x = ∑ x ∈ (U.erase s).erase t, w x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_erase] at hx
      rw [hw1_ne x hx.1]
    rw [hrest] at h1
    have h1' : ∑ x ∈ U1, w1 x = w1 t + ∑ x ∈ (U.erase s).erase t, w x := h1.symm
    rw [h1', hw1t]
    calc (w s + w t) + ∑ x ∈ (U.erase s).erase t, w x
        = w s + (w t + ∑ x ∈ (U.erase s).erase t, w x) := by ring
      _ = w s + ∑ x ∈ U.erase s, w x := by rw [h3]
      _ = ∑ x ∈ U, w x := h2
      _ = R := hsum
  constructor
  · intro x hx
    rw [Finset.mem_erase] at hx
    by_cases hxt : x = t
    · rw [hxt]
      rw [hw1t]
      have := hrep t ht
      have := hrep s hs
      omega
    · rw [hw1_ne x hxt]
      exact hrep x hx.2
  constructor
  · exact Finset.card_erase_lt_of_mem hs
  · -- numerical budget
    have hcard_t : t ∈ U.erase s := htU1
    have hsumw_new : ∑ x ∈ U1, w1 x = R := by
      have h1 := Finset.add_sum_erase U1 w1 htU1
      have h2 := Finset.add_sum_erase U w hs
      have h3 := Finset.add_sum_erase (U.erase s) w htU1
      have hrest : ∑ x ∈ U1.erase t, w1 x = ∑ x ∈ (U.erase s).erase t, w x := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mem_erase] at hx
        rw [hw1_ne x hx.1]
      rw [hrest] at h1
      have h1' : ∑ x ∈ U1, w1 x = w1 t + ∑ x ∈ (U.erase s).erase t, w x := h1.symm
      rw [h1', hw1t]
      calc (w s + w t) + ∑ x ∈ (U.erase s).erase t, w x
          = w s + (w t + ∑ x ∈ (U.erase s).erase t, w x) := by ring
        _ = w s + ∑ x ∈ U.erase s, w x := by rw [h3]
        _ = ∑ x ∈ U, w x := h2
        _ = R := hsum
    have hNew_ge : (∑ x ∈ U1, E_seq (w1 x)) ≥
        (∑ x ∈ U, E_seq (w x)) + w s := by
      have h1 := Finset.add_sum_erase U1 (fun x => E_seq (w1 x)) htU1
      have h2 := Finset.add_sum_erase U (fun x => E_seq (w x)) hs
      have h3 := Finset.add_sum_erase (U.erase s) (fun x => E_seq (w x)) htU1
      have hrest : ∑ x ∈ U1.erase t, E_seq (w1 x) =
          ∑ x ∈ (U.erase s).erase t, E_seq (w x) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mem_erase] at hx
        rw [hw1_ne x hx.1]
      rw [hrest] at h1
      have h1' : ∑ x ∈ U1, E_seq (w1 x) =
          E_seq (w1 t) + ∑ x ∈ (U.erase s).erase t, E_seq (w x) := h1.symm
      rw [h1', hw1t]
      have hsuper : E_seq (w s) + E_seq (w t) + w s ≤ E_seq (w s + w t) := by
        have h := E_add_min_le (w s) (w t)
        have hmin : min (w s) (w t) = w s := min_eq_left hsmall
        rw [hmin] at h
        exact h
      have hsumE : ∑ x ∈ U, E_seq (w x) =
          E_seq (w s) + E_seq (w t) + ∑ x ∈ (U.erase s).erase t, E_seq (w x) := by
        rw [← h2, ← h3]
        ring
      omega
    have hw1P : ∀ x ∈ U1, w1 x ≤ P := by
      intro x hx
      rw [Finset.mem_erase] at hx
      by_cases hxt : x = t
      · subst hxt; rw [hw1t]; exact hmerge
      · rw [hw1_ne x hxt]; exact hwP x hx.2
    have hRold : R + (∑ x ∈ U, E_seq (w x)) ≤ P + E_seq R :=
      compDelta_bound hsum hwP
    have hRnew : R + (∑ x ∈ U1, E_seq (w1 x)) ≤ P + E_seq R :=
      compDelta_bound hsumw_new hw1P
    have hCDle : compDelta P R w1 U1 + w s ≤ compDelta P R w U := by
      have hEn : R + (∑ x ∈ U, E_seq (w x)) + w s ≤
          R + (∑ x ∈ U1, E_seq (w1 x)) := by omega
      unfold compDelta
      omega
    have hD1 : ∑ x ∈ D1, a x = a s + ∑ x ∈ D, a x := by
      dsimp [D1]
      rw [Finset.sum_insert hsD]
    have hasw : a s ≤ w s := hrep s hs
    rw [hD1]
    omega


/-- A finite sequence of merges produces a final partition into components with
no mergeable pair, while charging at most the initial component delta. -/
lemma merge_aux {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (a : ι → ℕ) (P R delta0 : ℕ) :
    ∀ (n : ℕ) (U D : Finset ι) (w : ι → ℕ), U.card = n →
      Disjoint U D → U ∪ D = T →
      (∀ x ∈ U, 1 ≤ w x) → (∀ x ∈ U, w x ≤ P) →
      (∑ x ∈ U, w x = R) → (∀ x ∈ U, a x ≤ w x) →
      (∑ x ∈ D, a x) + compDelta P R w U ≤ delta0 →
      ∃ (U' D' : Finset ι) (w' : ι → ℕ),
        Disjoint U' D' ∧ U' ∪ D' = T ∧
        (∀ x ∈ U', 1 ≤ w' x) ∧ (∀ x ∈ U', w' x ≤ P) ∧
        (∑ x ∈ U', w' x = R) ∧ (∀ x ∈ U', a x ≤ w' x) ∧
        (∀ x ∈ U', ∀ y ∈ U', x ≠ y → P < w' x + w' y) ∧
        (∑ x ∈ D', a x) ≤ delta0 ∧
        (∑ x ∈ D', a x) + compDelta P R w' U' ≤ delta0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U D w hcard hUD hunion hwpos hwP hsum hrep hbound
    by_cases hpair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → P < w x + w y
    · refine ⟨U, D, w, hUD, hunion, hwpos, hwP, hsum, hrep, hpair, ?_, hbound⟩
      exact le_trans (Nat.le_add_right _ _) hbound
    · push Not at hpair
      obtain ⟨s, hs, t, ht, hst, hnot⟩ := hpair
      have hleP : w s + w t ≤ P := by omega
      have go : ∀ (s t : ι), s ∈ U → t ∈ U → s ≠ t →
          w s ≤ w t → w s + w t ≤ P →
          ∃ (U' D' : Finset ι) (w' : ι → ℕ),
            Disjoint U' D' ∧ U' ∪ D' = T ∧
            (∀ x ∈ U', 1 ≤ w' x) ∧ (∀ x ∈ U', w' x ≤ P) ∧
            (∑ x ∈ U', w' x = R) ∧ (∀ x ∈ U', a x ≤ w' x) ∧
            (∀ x ∈ U', ∀ y ∈ U', x ≠ y → P < w' x + w' y) ∧
            (∑ x ∈ D', a x) ≤ delta0 ∧
            (∑ x ∈ D', a x) + compDelta P R w' U' ≤ delta0 := by
        intro s t hs ht hst hsmall hmerge
        let U1 : Finset ι := U.erase s
        let D1 : Finset ι := insert s D
        let w1 : ι → ℕ := Function.update w t (w s + w t)
        have hstep := merge_step_invariants a P R U D w s t hs ht hst hsmall
          hmerge hUD rfl hwpos hwP hsum hrep
        dsimp only at hstep
        obtain ⟨hUD1, hun1, hwp1, hwP1, hsum1, hrep1, hcard1, hbd1⟩ := hstep
        have hcard1' : U1.card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hs
        have hbd1' : (∑ x ∈ D1, a x) + compDelta P R w1 U1 ≤ delta0 :=
          le_trans hbd1 hbound
        exact ih U1.card hcard1' U1 D1 w1 rfl hUD1 (hun1.trans hunion)
          hwp1 hwP1 hsum1 hrep1 hbd1'
      by_cases hsmall : w s ≤ w t
      · exact go s t hs ht hst hsmall hleP
      · have hts : w t ≤ w s := by omega
        exact go t s ht hs (Ne.symm hst) hts (by omega)

/-- **Starred merging lemma (`Lemma 2`).** There is a set `D` of active slices
whose total size is at most the starred slice delta, and after merging the
remaining slices no two parts sum to at most the projection pool, so the
number `b'` of remaining parts satisfies `b' P < 2R`. -/
theorem starMergeLast {n K : ℕ} (S : Finset (ArrVertex n (K + 1)))
    (hS : 1 ≤ S.card) :
    ∃ D ⊆ activeSlices S,
      (∑ s ∈ D, (sliceAt S s).card) ≤ starDeltaLast S ∧
      ((activeSlices S).card - D.card) * (projectionPool S).card < 2 * S.card := by
  classical
  have hb := merge_aux (activeSlices S) (fun s => (sliceAt S s).card)
    (projectionPool S).card S.card (starDeltaLast S)
    (activeSlices S).card (activeSlices S) ∅ (fun s => (sliceAt S s).card) rfl
  have hres := hb (by simp) (by simp) (fun s hs => by
      have := (mem_activeSlices.mp hs); omega)
    (fun s _ => card_sliceAt_le_pool S s)
    (sum_slice_active S) (fun _ _ => le_rfl)
    (by
      rw [Finset.sum_empty, zero_add, ← starDeltaLast_eq_compDelta])
  obtain ⟨U', D', w', hUD', hun', hwp', hwP', hsum', -, hpair', hDsum, -⟩ := hres
  have hDsub : D' ⊆ activeSlices S := by
    intro x hx
    have hxT : x ∈ activeSlices S := by
      rw [← hun']
      exact Finset.mem_union_right _ hx
    exact hxT
  refine ⟨D', hDsub, hDsum, ?_⟩
  have hcardT : U'.card + D'.card = (activeSlices S).card := by
    have := congrArg Finset.card hun'
    rw [Finset.card_union_of_disjoint hUD'] at this
    exact this
  have hsubD : D' ⊆ activeSlices S := hDsub
  have hcarddiff : (activeSlices S).card - D'.card = U'.card := by
    have := Finset.card_le_card hsubD
    omega
  rw [hcarddiff]
  -- pairwise bound
  have hpair_bound : U'.card * (projectionPool S).card < 2 * S.card := by
    by_cases hU0 : U'.card = 0
    · have hsum0 : ∑ x ∈ U', w' x = 0 := by simp [Finset.card_eq_zero.mp hU0]
      rw [hsum'] at hsum0
      omega
    have hUpos : 0 < U'.card := Nat.pos_of_ne_zero hU0
    by_cases hU1 : U'.card = 1
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hU1
      subst hx
      have hsumx : w' x = S.card := by simpa using hsum'
      have hxle : w' x ≤ (projectionPool S).card := hwP' x (by simp)
      have hPR : (projectionPool S).card ≤ S.card := card_pool_le S
      rw [Finset.card_singleton, one_mul]
      omega
    have hU2 : 2 ≤ U'.card := by omega
    -- double counting over ordered distinct pairs
    set b := U'.card
    set P := (projectionPool S).card
    set R := S.card
    have hterm : ∀ x ∈ U', ∀ y ∈ U'.erase x,
        P + 1 ≤ w' x + w' y := by
      intro x hx y hy
      rw [Finset.mem_erase] at hy
      have := hpair' x hx y hy.2 (Ne.symm hy.1)
      omega
    have hge : ∑ x ∈ U', ∑ y ∈ U'.erase x, (P + 1) ≤
        ∑ x ∈ U', ∑ y ∈ U'.erase x, (w' x + w' y) := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      exact hterm x hx y hy
    have hL : ∑ x ∈ U', ∑ y ∈ U'.erase x, (P + 1) =
        b * (b - 1) * (P + 1) := by
      have hinner : ∀ x ∈ U', ∑ y ∈ U'.erase x, (P + 1) =
          (b - 1) * (P + 1) := by
        intro x hx
        rw [Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
      change b * ((b - 1) * (P + 1)) = b * (b - 1) * (P + 1)
      exact (Nat.mul_assoc b (b - 1) (P + 1)).symm
    have hRsum : ∑ x ∈ U', ∑ y ∈ U'.erase x, (w' x + w' y) =
        2 * (b - 1) * R := by
      have hinner : ∀ x ∈ U',
          ∑ y ∈ U'.erase x, (w' x + w' y) =
            (b - 1) * w' x + (R - w' x) := by
        intro x hx
        rw [Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_erase_of_mem hx, smul_eq_mul]
        have hle : w' x ≤ R := by
          rw [← hsum']
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
        congr 1
        have h := Finset.add_sum_erase U' w' hx
        rw [hsum'] at h
        omega
      rw [Finset.sum_congr rfl hinner]
      have h1 : ∑ x ∈ U', (b - 1) * w' x = (b - 1) * R := by
        rw [← Finset.mul_sum, hsum']
      have hle : ∀ x ∈ U', w' x ≤ R := by
        intro x hx
        rw [← hsum']
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
      have h2 : ∑ x ∈ U', (R - w' x) = (b - 1) * R := by
        rw [Finset.sum_tsub_distrib _ hle]
        rw [Finset.sum_const, smul_eq_mul, hsum']
        change b * R - R = (b - 1) * R
        exact (Nat.sub_one_mul b R).symm
      rw [Finset.sum_add_distrib, h1, h2]
      rw [← two_mul ((b - 1) * R), Nat.mul_assoc]
    have hineq : b * (b - 1) * (P + 1) ≤ 2 * (b - 1) * R := by
      rw [← hL, ← hRsum]
      exact hge
    have hb1pos : 0 < b - 1 := by omega
    have hineq' : (b - 1) * (b * (P + 1)) ≤ (b - 1) * (2 * R) := by
      have hl : (b - 1) * (b * (P + 1)) = b * (b - 1) * (P + 1) := by ac_rfl
      have hr : (b - 1) * (2 * R) = 2 * (b - 1) * R := by ac_rfl
      rw [hl, hr]
      exact hineq
    have hcancel : b * (P + 1) ≤ 2 * R := Nat.le_of_mul_le_mul_left hineq' hb1pos
    have : b * P < b * (P + 1) := by
      have hbpos : 0 < b := hUpos
      have := Nat.mul_lt_mul_of_pos_left (show P < P + 1 by omega) hbpos
      exact this
    omega
  exact hpair_bound


/-! ## The `b_q ≤ 3 + 4 δ*_q` bound (`Lemma 3`) -/

/-- Merging four sorted positive parts gains `b + c + 2d` beyond `Σ E`. -/
lemma four_gain {a b c d : ℕ} (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) :
    E_seq (a + b + c + d) ≥
      E_seq a + E_seq b + E_seq c + E_seq d + b + c + 2 * d := by
  have h1 := E_add_min_le a b
  have hmin1 : min a b = b := min_eq_right hab
  rw [hmin1] at h1
  have h2 := E_add_min_le c d
  have hmin2 : min c d = d := min_eq_right hcd
  rw [hmin2] at h2
  have hcd_ab : c + d ≤ a + b := by omega
  have h3 := E_add_min_le (a + b) (c + d)
  have hmin3 : min (a + b) (c + d) = c + d := min_eq_right hcd_ab
  rw [hmin3] at h3
  have hsum : a + b + c + d = (a + b) + (c + d) := by omega
  rw [hsum]
  omega

/-- Merging a sorted list into an accumulator `A ≥ 4 x` for all its entries. -/
lemma merge_groups_sorted :
    ∀ (A : ℕ) (r : List ℕ), r.Pairwise (· ≥ ·) →
      (∀ x ∈ r, 1 ≤ x) → (∀ x ∈ r, 4 * x ≤ A) →
      E_seq (A + r.sum) ≥
        E_seq A + (r.map E_seq).sum + r.sum + 4 * (r.length / 4) := by
  -- strong induction on the length of `r`
  have main : ∀ n, ∀ (A : ℕ) (r : List ℕ), r.length = n →
      r.Pairwise (· ≥ ·) → (∀ x ∈ r, 1 ≤ x) → (∀ x ∈ r, 4 * x ≤ A) →
      E_seq (A + r.sum) ≥
        E_seq A + (r.map E_seq).sum + r.sum + 4 * (r.length / 4) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A r hlen hpair hpos hcond
      rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
      · -- empty
        simp
      · -- length 1
        have ha1 : a ≤ A := by
          have := hcond a (by simp)
          have hpa : 1 ≤ a := hpos a (by simp)
          omega
        have h := E_add_min_le A a
        have hmin : min A a = a := min_eq_right ha1
        rw [hmin] at h
        simp
        omega
      · -- length 2
        have hp := hpair
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq, List.Pairwise.nil, and_true] at hp
        have hb1 : b ≤ A := by
          have := hcond b (by simp)
          have hpb : 1 ≤ b := hpos b (by simp)
          omega
        have ha1 : a ≤ A := by
          have := hcond a (by simp)
          have hpa : 1 ≤ a := hpos a (by simp)
          omega
        have h1 := E_add_min_le A a
        have hm1 : min A a = a := min_eq_right ha1
        rw [hm1] at h1
        have h2 := E_add_min_le (A + a) b
        have hm2 : min (A + a) b = b := min_eq_right (by omega)
        rw [hm2] at h2
        have hs : A + a + b = A + (a + b) := by omega
        rw [hs] at h2
        simp
        omega
      · -- length 3
        have hp := hpair
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq, List.Pairwise.nil, and_true] at hp
        have hall : a ≤ A ∧ b ≤ A ∧ c ≤ A := by
          refine ⟨?_, ?_, ?_⟩
          · have := hcond a (by simp); have := hpos a (by simp); omega
          · have := hcond b (by simp); have := hpos b (by simp); omega
          · have := hcond c (by simp); have := hpos c (by simp); omega
        have h1 := E_add_min_le A a
        have hm1 : min A a = a := min_eq_right hall.1
        rw [hm1] at h1
        have h2 := E_add_min_le (A + a) b
        have hm2 : min (A + a) b = b := min_eq_right (by omega)
        rw [hm2] at h2
        have h3 := E_add_min_le (A + a + b) c
        have hm3 : min (A + a + b) c = c := min_eq_right (by omega)
        rw [hm3] at h3
        have hs : A + a + b + c = A + (a + (b + c)) := by omega
        rw [hs] at h3
        simp
        omega
      · -- at least four elements: peel off a block of four
        have hp := hpair
        rw [List.pairwise_cons] at hp
        obtain ⟨ha_all, hp1⟩ := hp
        rw [List.pairwise_cons] at hp1
        obtain ⟨hb_all, hp2⟩ := hp1
        rw [List.pairwise_cons] at hp2
        obtain ⟨hc_all, hp3⟩ := hp2
        rw [List.pairwise_cons] at hp3
        obtain ⟨hd_all, hrest_pair⟩ := hp3
        have hab : b ≤ a := ha_all b (by simp)
        have hbc : c ≤ b := hb_all c (by simp)
        have hcd : d ≤ c := hc_all d (by simp)
        have hrest_le_d : ∀ x ∈ rest, x ≤ d := fun x hx => hd_all x hx
        have ha_pos : 1 ≤ a := hpos a (by simp)
        have hb_pos : 1 ≤ b := hpos b (by simp)
        have hc_pos : 1 ≤ c := hpos c (by simp)
        have hd_pos : 1 ≤ d := hpos d (by simp)
        have hrest_pos : ∀ x ∈ rest, 1 ≤ x := by
          intro x hx; exact hpos x (by simp [hx])
        have hs4A : a + b + c + d ≤ A := by
          have ha4 : 4 * a ≤ A := hcond a (by simp)
          omega
        have hcond_rest : ∀ x ∈ rest, 4 * x ≤ A + (a + b + c + d) := by
          intro x hx
          have hxA : 4 * x ≤ A := hcond x (by simp [hx])
          omega
        have hlen_rest : rest.length < n := by
          rw [← hlen]
          simp [List.length_cons]
          omega
        have hih := ih rest.length hlen_rest (A + (a + b + c + d)) rest rfl
          hrest_pair hrest_pos hcond_rest
        have hfour := four_gain hab hbc hcd
        have hmerge := E_add_min_le A (a + b + c + d)
        have hmmerge : min A (a + b + c + d) = a + b + c + d :=
          min_eq_right hs4A
        rw [hmmerge] at hmerge
        have h4plus : E_seq (a + b + c + d) ≥
            E_seq a + E_seq b + E_seq c + E_seq d + 4 := by omega
        have hmap : ((a :: b :: c :: d :: rest).map E_seq).sum =
            E_seq a + E_seq b + E_seq c + E_seq d + (rest.map E_seq).sum := by
          simp [List.map_cons, List.sum_cons, Nat.add_assoc]
        have hlen_eq : (a :: b :: c :: d :: rest).length = 4 + rest.length := by
          simp [List.length_cons]; omega
        have hdiv : (4 + rest.length) / 4 = 1 + rest.length / 4 := by omega
        have hsum_all : A + (a + (b + (c + (d + rest.sum)))) =
            (A + (a + b + c + d)) + rest.sum := by omega
        rw [hmap, hlen_eq, hdiv]
        rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons]
        rw [hsum_all]
        omega
  intro A r hpair hpos hcond
  exact main r.length A r rfl hpair hpos hcond

/-- Sum is invariant under permutation of lists. -/
lemma list_perm_sum_eq {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y l =>
    simp only [List.sum_cons]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A sorted list of four or more positive parts gains at least one per complete
group of four beyond the largest-part loss. -/
lemma sorted_four_head_bound {a b c d : ℕ} {rest : List ℕ}
    (hpair : (a :: b :: c :: d :: rest).Pairwise (· ≥ ·))
    (hpos : ∀ x ∈ a :: b :: c :: d :: rest, 1 ≤ x) :
    E_seq (a :: b :: c :: d :: rest).sum ≥
      ((a :: b :: c :: d :: rest).map E_seq).sum +
        ((a :: b :: c :: d :: rest).sum - a) +
        (a :: b :: c :: d :: rest).length / 4 := by
  have hp := hpair
  rw [List.pairwise_cons] at hp
  obtain ⟨ha_all, hp1⟩ := hp
  rw [List.pairwise_cons] at hp1
  obtain ⟨hb_all, hp2⟩ := hp1
  rw [List.pairwise_cons] at hp2
  obtain ⟨hc_all, hp3⟩ := hp2
  rw [List.pairwise_cons] at hp3
  obtain ⟨hd_all, hrest_pair⟩ := hp3
  have hab : b ≤ a := ha_all b (by simp)
  have hbc : c ≤ b := hb_all c (by simp)
  have hcd : d ≤ c := hc_all d (by simp)
  have hrest_le_d : ∀ x ∈ rest, x ≤ d := fun x hx => hd_all x hx
  have ha_pos : 1 ≤ a := hpos a (by simp)
  have hb_pos : 1 ≤ b := hpos b (by simp)
  have hc_pos : 1 ≤ c := hpos c (by simp)
  have hd_pos : 1 ≤ d := hpos d (by simp)
  have hrest_pos : ∀ x ∈ rest, 1 ≤ x := by
    intro x hx; exact hpos x (by simp [hx])
  have hfour := four_gain hab hbc hcd
  have hs4 : d ≤ a + b + c + d := by omega
  have hcond : ∀ x ∈ rest, 4 * x ≤ a + b + c + d := by
    intro x hx
    have hxd : x ≤ d := hrest_le_d x hx
    omega
  have hmerge := merge_groups_sorted (a + b + c + d) rest hrest_pair hrest_pos hcond
  have hmap : ((a :: b :: c :: d :: rest).map E_seq).sum =
      E_seq a + E_seq b + E_seq c + E_seq d + (rest.map E_seq).sum := by
    simp [List.map_cons, List.sum_cons, Nat.add_assoc]
  have hsum : (a :: b :: c :: d :: rest).sum = a + b + c + d + rest.sum := by
    simp [List.sum_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hlen : (a :: b :: c :: d :: rest).length = 4 + rest.length := by
    simp [List.length_cons]; omega
  have hdiv : (4 + rest.length) / 4 = 1 + rest.length / 4 := by omega
  have hsum_sub : (a + b + c + d + rest.sum) - a =
      (b + c + d) + rest.sum := by omega
  rw [hmap, hsum, hlen, hdiv, hsum_sub]
  -- hfour gives E_seq(s4) ≥ ΣE(first4) + b+c+2d, hmerge merges rest into s4
  have hmerge' : E_seq ((a + b + c + d) + rest.sum) ≥
      E_seq (a + b + c + d) + (rest.map E_seq).sum + rest.sum +
        4 * (rest.length / 4) := hmerge
  omega

/-- **Lemma 3, starred.** Every active slice count is bounded by
`3 + 4 δ*` where `δ* = starDeltaLast S`. -/
theorem activeSlices_card_le_starDeltaLast {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (_hS : 1 ≤ S.card) :
    (activeSlices S).card ≤ 3 + 4 * starDeltaLast S := by
  classical
  -- Obtaining the final merged components with the budget inequality exposed.
  have hb := merge_aux (activeSlices S) (fun s => (sliceAt S s).card)
    (projectionPool S).card S.card (starDeltaLast S)
    (activeSlices S).card (activeSlices S) ∅ (fun s => (sliceAt S s).card) rfl
  have hres := hb (by simp) (by simp) (fun s hs => by
      have := (mem_activeSlices.mp hs); omega)
    (fun s _ => card_sliceAt_le_pool S s)
    (sum_slice_active S) (fun _ _ => le_rfl)
    (by
      rw [Finset.sum_empty, zero_add, ← starDeltaLast_eq_compDelta])
  obtain ⟨U', D', w', hUD', hun', hwp', hwP', hsum', -, hpair', hbd, hbdplus⟩ := hres
  -- budget split
  have hDcard_le : D'.card ≤ ∑ s ∈ D', (sliceAt S s).card := by
    have hterm : ∀ s ∈ D', 1 ≤ (sliceAt S s).card := by
      intro s hs
      have hsT : s ∈ activeSlices S := by
        rw [← hun']; exact Finset.mem_union_right _ hs
      have := mem_activeSlices.mp hsT
      omega
    calc D'.card = ∑ _s ∈ D', 1 := by simp
      _ ≤ ∑ s ∈ D', (sliceAt S s).card := Finset.sum_le_sum hterm
  have hUh : U'.card / 4 ≤ compDelta (projectionPool S).card S.card w' U' := by
    by_cases hUsmall : U'.card < 4
    · -- Then the quotient is zero.
      have hq : U'.card / 4 = 0 := Nat.div_eq_of_lt hUsmall
      rw [hq]
      exact Nat.zero_le _
    · have hU4 : 4 ≤ U'.card := by omega
      -- sort the component weights in descending order
      let l0 : List ℕ := U'.toList.map w'
      let le : ℕ → ℕ → Bool := fun x y => decide (x ≥ y)
      let l : List ℕ := l0.mergeSort le
      have hperm0 : l.Perm l0 := List.mergeSort_perm l0 le
      have hpair_l : l.Pairwise (· ≥ ·) := by
        have h := List.pairwise_mergeSort (le := le)
          (trans := by intro x y z hxy hyz; simp [le] at hxy hyz ⊢; omega)
          (total := by
            intro x y
            dsimp [le]
            by_cases hxy : x ≥ y
            · simp [hxy]
            · have hyx : y ≥ x := by omega
              simp [hxy, hyx])
          l0
        dsimp [l]
        simpa [le] using h
      have hlen_l : l.length = U'.card := by
        dsimp [l]
        rw [List.length_mergeSort]
        dsimp [l0]
        simp
      have hsum_l : l.sum = S.card := by
        have hp := list_perm_sum_eq hperm0
        dsimp [l0] at hp
        rw [hp, Finset.sum_map_toList, hsum']
      have hmap_l : (l.map E_seq).sum = ∑ x ∈ U', E_seq (w' x) := by
        have hp := (hperm0.map E_seq)
        have hs := list_perm_sum_eq hp
        dsimp [l0] at hs
        rw [hs]
        rw [List.map_map]
        simp [Function.comp]
      have hpos_l : ∀ x ∈ l, 1 ≤ x := by
        intro x hx
        rw [List.mem_mergeSort] at hx
        dsimp [l0] at hx
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        exact hwp' s (Finset.mem_toList.mp hs)
      have hP_l : ∀ x ∈ l, x ≤ (projectionPool S).card := by
        intro x hx
        rw [List.mem_mergeSort] at hx
        dsimp [l0] at hx
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        exact hwP' s (Finset.mem_toList.mp hs)
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
      · simp at hlen_l; omega
      · simp at hlen_l; omega
      · simp at hlen_l; omega
      · simp at hlen_l; omega
      · have hl_sorted : (a :: b :: c :: d :: rest).Pairwise (· ≥ ·) := hpair_l
        have hl_pos : ∀ x ∈ a :: b :: c :: d :: rest, 1 ≤ x := hpos_l
        have hgain := sorted_four_head_bound hl_sorted hl_pos
        -- relate the sorted quantities to `compDelta`
        have hlen : (a :: b :: c :: d :: rest).length = U'.card := hlen_l
        have hsum : (a :: b :: c :: d :: rest).sum = S.card := hsum_l
        have hmap : ((a :: b :: c :: d :: rest).map E_seq).sum =
            ∑ x ∈ U', E_seq (w' x) := hmap_l
        -- the head `a` is at most the pool size
        have ha_pool : a ≤ (projectionPool S).card := hP_l a (by simp)
        unfold compDelta
        -- from hgain and ha_pool
        rw [hlen, hsum, hmap] at hgain
        -- prove S.card + ΣE ≤ P + E_seq S.card first (bound lemma), then arithmetic
        have hbound : S.card + (∑ x ∈ U', E_seq (w' x)) ≤
            (projectionPool S).card + E_seq S.card := by
          have hS' : ∑ x ∈ U', w' x = S.card := hsum'
          have hP' : ∀ x ∈ U', w' x ≤ (projectionPool S).card := hwP'
          -- direct from compDelta_bound, rewriting S.card
          have := compDelta_bound hS' hP'
          simpa [hS'] using this
        -- finally compare Nat subtractions
        omega
  -- combine U' and D'
  have hcardT : U'.card + D'.card = (activeSlices S).card := by
    have := congrArg Finset.card hun'
    rw [Finset.card_union_of_disjoint hUD'] at this
    exact this
  have hUhdelta : U'.card / 4 + D'.card ≤ starDeltaLast S := by
    omega
  have hUbound : U'.card ≤ 4 * (U'.card / 4) + 3 := by omega
  omega


end

end Arrangement
