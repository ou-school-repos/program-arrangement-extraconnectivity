import Arrangement.SliceIdentityResearch
import Arrangement.ArrangementExtraconnectivity
import Arrangement.PlainRecursionResearch
import Arrangement.AlphabetLocalization

/-!
# Exact last-coordinate slice recurrence for the defect

For `S ⊆ A(n, k+1)` slice by the last symbol: `Q_s = sliceAt S s ⊆ A(n,k)` and
`P = projectionPool S`.  Dropping the last coordinate has `|P|` distinct roots;
dropping coordinate `j < k` keeps roots of different slices apart (they differ
in the last symbol).  Hence

* `∑ₛ |Q_s| = |S|`,
* `unique_roots (last) S = |P|`,
* `unique_roots (castSucc j) S = ∑ₛ unique_roots j Q_s`,
* `sum_unique_roots S = |P| + ∑ₛ sum_unique_roots Q_s`, and in defect form
  `D(S) = (|S| − |P|) + ∑ₛ D(Q_s)`.

This is the exact recurrence behind the deficit decomposition (valid at every
multiplicity), tested by `scripts/check_last_coord_recurrence.py`.
-/

namespace Arrangement
open Finset

noncomputable section
open Classical

variable {n k : ℕ}

lemma projLast_injOn_slice (S : Finset (ArrVertex n (k + 1))) (s : Fin n) :
    Set.InjOn projLast
      ((S.filter (fun v => lastSym v = s) : Finset (ArrVertex n (k + 1))) :
        Set (ArrVertex n (k + 1))) := by
  intro u hu v hv h
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
  exact eq_of_projLast_eq_of_lastSym_eq h (hu.2.trans hv.2.symm)

lemma card_sliceAt (S : Finset (ArrVertex n (k + 1))) (s : Fin n) :
    (sliceAt S s).card = (S.filter (fun v => lastSym v = s)).card := by
  unfold sliceAt
  exact Finset.card_image_of_injOn (projLast_injOn_slice S s)

lemma sum_card_sliceAt (S : Finset (ArrVertex n (k + 1))) :
    ∑ s : Fin n, (sliceAt S s).card = S.card := by
  simp_rw [card_sliceAt]
  rw [← Finset.card_eq_sum_card_fiberwise (f := lastSym) (s := S) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]

/-- Roots of the `k`-vertex `projLast v` re-embedded as a root of `v` at the last
coordinate. -/
def liftRootLast (w : ArrVertex n k) :
    {x : Fin (k + 1) // x ≠ Fin.last k} → Fin n :=
  fun q => w.1 (q.1.castPred q.2)

lemma liftRootLast_injective :
    Function.Injective (liftRootLast : ArrVertex n k → _) := by
  intro w w' h
  apply Subtype.ext
  funext i
  have := congrFun h ⟨i.castSucc, Fin.castSucc_ne_last i⟩
  simpa [liftRootLast] using this

lemma drop_pos_last_eq (v : ArrVertex n (k + 1)) :
    drop_pos v (Fin.last k) = liftRootLast (projLast v) := by
  funext q
  simp [drop_pos, liftRootLast, projLast]

/-- Dropping the last coordinate has exactly `|P|` distinct roots. -/
theorem unique_roots_last_eq_card_pool (S : Finset (ArrVertex n (k + 1))) :
    unique_roots (Fin.last k) S = (projectionPool S).card := by
  unfold unique_roots projectionPool
  have : S.image (fun v => drop_pos v (Fin.last k)) =
      (S.image projLast).image liftRootLast := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun v _ => drop_pos_last_eq v)
  rw [this]
  exact Finset.card_image_of_injective _ liftRootLast_injective

/-- Embed a root of a slice (dropping `j`) into a root of `A(n,k+1)` (dropping
`j.castSucc`) by adjoining the last symbol `s`. -/
def liftRootCast (j : Fin k) (s : Fin n) (ρ : {x : Fin k // x ≠ j} → Fin n) :
    {x : Fin (k + 1) // x ≠ j.castSucc} → Fin n :=
  fun q =>
    if hq : q.1 = Fin.last k then s
    else ρ ⟨q.1.castPred hq, fun h => q.2 (by simpa using congrArg Fin.castSucc h)⟩

lemma liftRootCast_injective (j : Fin k) (s : Fin n) :
    Function.Injective (liftRootCast j s) := by
  intro ρ ρ' h
  funext q
  have hq : (q.1.castSucc : Fin (k + 1)) ≠ Fin.last k := Fin.castSucc_ne_last _
  have hne : q.1.castSucc ≠ j.castSucc := fun h' => q.2 (Fin.castSucc_injective _ h')
  have := congrFun h ⟨q.1.castSucc, hne⟩
  simpa [liftRootCast, hq] using this

lemma drop_pos_castSucc_eq (j : Fin k) (v : ArrVertex n (k + 1)) :
    drop_pos v j.castSucc =
      liftRootCast j (lastSym v) (drop_pos (projLast v) j) := by
  funext q
  by_cases hq : q.1 = Fin.last k
  · simp [drop_pos, liftRootCast, hq, lastSym]
  · simp [drop_pos, liftRootCast, hq, projLast]

/-- Dropping a non-last coordinate: roots of different slices never coincide, so
the root count is the sum of the slice root counts. -/
theorem unique_roots_castSucc_eq_sum (j : Fin k) (S : Finset (ArrVertex n (k + 1))) :
    unique_roots j.castSucc S = ∑ s : Fin n, unique_roots j (sliceAt S s) := by
  unfold unique_roots
  let T := S.image (fun v => drop_pos v j.castSucc)
  let g : ({x : Fin (k + 1) // x ≠ j.castSucc} → Fin n) → Fin n :=
    fun ρ => ρ ⟨Fin.last k, fun h => by
      have := congrArg Fin.val h
      simp at this; omega⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := g) (s := T) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [hfib]
  apply Finset.sum_congr rfl
  intro s _
  have hset : T.filter (fun ρ => g ρ = s) =
      ((sliceAt S s).image (fun w => drop_pos w j)).image (liftRootCast j s) := by
    ext ρ
    simp only [T, Finset.mem_filter, Finset.mem_image, sliceAt]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hg⟩
      refine ⟨drop_pos (projLast v) j, ⟨projLast v, ⟨v, ⟨hv, ?_⟩, rfl⟩, rfl⟩, ?_⟩
      · simpa [g, drop_pos, lastSym] using hg
      · rw [drop_pos_castSucc_eq]
        have : lastSym v = s := by simpa [g, drop_pos, lastSym] using hg
        rw [this]
    · rintro ⟨ρ0, ⟨w, ⟨v, ⟨hv, hvs⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨⟨v, hv, ?_⟩, ?_⟩
      · rw [drop_pos_castSucc_eq, hvs]
      · simp [g, liftRootCast]
  rw [hset]
  exact Finset.card_image_of_injective _ (liftRootCast_injective j s)

lemma sum_unique_roots_eq_sum (V : Finset (ArrVertex n k)) :
    sum_unique_roots V = ∑ p : Fin k, unique_roots p V := rfl

/-- Root count is at most the set size (any arity). -/
lemma unique_roots_le_card_gen {m : ℕ} (p : Fin m) (V : Finset (ArrVertex n m)) :
    unique_roots p V ≤ V.card := Finset.card_image_le

lemma sum_unique_roots_le_card_mul {m : ℕ} (V : Finset (ArrVertex n m)) :
    sum_unique_roots V ≤ V.card * m := by
  rw [sum_unique_roots_eq_sum]
  calc ∑ p : Fin m, unique_roots p V ≤ ∑ _p : Fin m, V.card :=
        Finset.sum_le_sum (fun p _ => unique_roots_le_card_gen p V)
    _ = V.card * m := by simp [mul_comm]

lemma card_pool_le (S : Finset (ArrVertex n (k + 1))) :
    (projectionPool S).card ≤ S.card := Finset.card_image_le

/-- **Exact slice recurrence for the root total.** -/
theorem sum_unique_roots_slice (S : Finset (ArrVertex n (k + 1))) :
    sum_unique_roots S =
      (projectionPool S).card + ∑ s : Fin n, sum_unique_roots (sliceAt S s) := by
  rw [sum_unique_roots_eq_sum, Fin.sum_univ_castSucc, unique_roots_last_eq_card_pool]
  simp_rw [unique_roots_castSucc_eq_sum, sum_unique_roots_eq_sum]
  rw [Finset.sum_comm]
  ring

/-- **Exact slice recurrence for the defect** (`D(W) = |W|·k − Σ_p |π_p W|`):
`D(S) = (|S| − |P|) + Σ_s D(Q_s)`. Valid at every multiplicity. -/
theorem defect_slice_recurrence (S : Finset (ArrVertex n (k + 1))) :
    S.card * (k + 1) - sum_unique_roots S =
      (S.card - (projectionPool S).card) +
        ∑ s : Fin n, ((sliceAt S s).card * k - sum_unique_roots (sliceAt S s)) := by
  have h4 : ∑ s : Fin n, sum_unique_roots (sliceAt S s) ≤ S.card * k := by
    rw [← sum_card_sliceAt S, Finset.sum_mul]
    exact Finset.sum_le_sum (fun s _ => sum_unique_roots_le_card_mul (sliceAt S s))
  rw [Finset.sum_tsub_distrib _ (fun s _ => sum_unique_roots_le_card_mul (sliceAt S s)),
    ← Finset.sum_mul, sum_card_sliceAt, sum_unique_roots_slice S]
  have h1 := card_pool_le S
  have h2 := sum_unique_roots_le_card_mul S
  rw [sum_unique_roots_slice S] at h2
  have h5 : S.card * (k + 1) = S.card * k + S.card := by ring
  omega

/-- The largest last-coordinate slice size. -/
def maxSliceSize (S : Finset (ArrVertex n (k + 1))) : ℕ :=
  ((List.finRange n).map (fun s => (sliceAt S s).card)).foldr max 0

lemma foldr_max_le_of_forall (l : List ℕ) (y : ℕ) (h : ∀ x ∈ l, x ≤ y) :
    l.foldr max 0 ≤ y := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr]
    exact max_le (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

lemma card_sliceAt_le_pool (S : Finset (ArrVertex n (k + 1))) (s : Fin n) :
    (sliceAt S s).card ≤ (projectionPool S).card :=
  Finset.card_le_card (sliceAt_subset_pool S s)

lemma maxSliceSize_le_pool (S : Finset (ArrVertex n (k + 1))) :
    maxSliceSize S ≤ (projectionPool S).card := by
  apply foldr_max_le_of_forall
  intro x hx
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx
  exact card_sliceAt_le_pool S s

lemma sum_E_seq_slice_le (S : Finset (ArrVertex n (k + 1))) :
    (S.card - maxSliceSize S) + ∑ s : Fin n, E_seq (sliceAt S s).card ≤
      E_seq S.card := by
  have hM : maxSliceSize S ≤ S.card :=
    (maxSliceSize_le_pool S).trans (card_pool_le S)
  have key := E_seq_list_sum_le
    ((List.finRange n).map (fun s => (sliceAt S s).card)) (maxSliceSize S) le_rfl
  have h1 : (((List.finRange n).map (fun s => (sliceAt S s).card)).map E_seq).sum =
      ∑ s : Fin n, E_seq (sliceAt S s).card := by
    rw [Fin.sum_univ_def, List.map_map]; rfl
  have h2 : ((List.finRange n).map (fun s => (sliceAt S s).card)).sum = S.card := by
    rw [← Fin.sum_univ_def]; exact sum_card_sliceAt S
  rw [h1, h2] at key
  omega

/-- **Deficit decomposition.** With `Δ(W) = E(|W|) − D(W)`, for `S ⊆ A(n,k+1)`:
`Δ(S) = (|P| − M) + Γ + Σ_s Δ(Q_s)` where `M` is the largest slice size and
`Γ = E(|S|) − ((|S| − M) + Σ_s E(|Q_s|))`; each of the three terms is a
natural-number difference of ordered quantities (so all are nonnegative). -/
theorem deficit_slice_decomposition (S : Finset (ArrVertex n (k + 1))) :
    maxSliceSize S ≤ (projectionPool S).card ∧
    (S.card - maxSliceSize S) + ∑ s : Fin n, E_seq (sliceAt S s).card ≤
      E_seq S.card ∧
    E_seq S.card - (S.card * (k + 1) - sum_unique_roots S) =
      ((projectionPool S).card - maxSliceSize S) +
      (E_seq S.card -
        ((S.card - maxSliceSize S) + ∑ s : Fin n, E_seq (sliceAt S s).card)) +
      ∑ s : Fin n, (E_seq (sliceAt S s).card -
        ((sliceAt S s).card * k - sum_unique_roots (sliceAt S s))) := by
  refine ⟨maxSliceSize_le_pool S, sum_E_seq_slice_le S, ?_⟩
  have hD : ∀ {m : ℕ} (W : Finset (ArrVertex n m)),
      W.card * m - sum_unique_roots W ≤ E_seq W.card := by
    intro m W
    have := sum_unique_roots_lower_bound W.card W rfl
    omega
  have hrec := defect_slice_recurrence S
  have hM := maxSliceSize_le_pool S
  have hP := card_pool_le S
  have hE := sum_E_seq_slice_le S
  have hDS := hD S
  have hsum : ∑ s : Fin n, ((sliceAt S s).card * k - sum_unique_roots (sliceAt S s)) ≤
      ∑ s : Fin n, E_seq (sliceAt S s).card :=
    Finset.sum_le_sum (fun s _ => hD (sliceAt S s))
  rw [Finset.sum_tsub_distrib _ (fun s _ => hD (sliceAt S s))]
  omega


/-! ## Exact slice recurrence for cross-collisions -/

section SliceCollisionRecurrence

variable {m : ℕ}

/-- Embed a child vertex of `A(m,k)` into the parent `A(m+1,k+1)` in the
last-coordinate slice `s` (using `addWord` to avoid `s` in the first `k`
coordinates). -/
def sliceLift (s : Fin (m + 1)) (q : ArrVertex m k) : ArrVertex (m + 1) (k + 1) :=
  appendLast (addWord s q) s (addWord_avoids s q)

@[simp] lemma sliceLift_projLast (s : Fin (m + 1)) (q : ArrVertex m k) :
    projLast (sliceLift s q) = addWord s q := by
  simp [sliceLift]

@[simp] lemma sliceLift_lastSym (s : Fin (m + 1)) (q : ArrVertex m k) :
    lastSym (sliceLift s q) = s := by
  simp [sliceLift]

@[simp] lemma sliceLift_castSucc (s : Fin (m + 1)) (q : ArrVertex m k) (i : Fin k) :
    (sliceLift s q).1 i.castSucc = addSym s (q.1 i) := by
  simp [sliceLift, appendLast, addWord, addSym]

@[simp] lemma sliceLift_last (s : Fin (m + 1)) (q : ArrVertex m k) :
    (sliceLift s q).1 (Fin.last k) = s := by
  simp [sliceLift, appendLast]

lemma sliceLift_injective (s : Fin (m + 1)) :
    Function.Injective (sliceLift (k := k) s) := by
  intro q q' h
  have hp := congrArg projLast h
  rw [sliceLift_projLast, sliceLift_projLast] at hp
  apply Subtype.ext
  funext i
  have hval := congrArg (fun v : ArrVertex (m + 1) k => v.1 i) hp
  simpa [addWord, addSym] using addSym_injective s hval

/-- The image of all child vertices under `sliceLift s` is exactly the parent
vertices with last symbol `s`. -/
lemma sliceLift_image_univ (s : Fin (m + 1)) :
    (Finset.univ.image (sliceLift (k := k) s) : Finset (ArrVertex (m + 1) (k + 1))) =
      Finset.univ.filter (fun v => lastSym v = s) := by
  ext v
  rw [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨q, -, rfl⟩
    exact ⟨Finset.mem_univ _, sliceLift_lastSym s q⟩
  · rintro ⟨-, hlast⟩
    have havoid : Avoids s (projLast v) := by
      rw [← hlast]
      exact avoids_iff_appendLast_projLast v
    let q := removeWord s (projLast v) havoid
    refine ⟨q, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    funext r
    induction r using Fin.lastCases with
    | last =>
        rw [sliceLift_last]
        exact hlast.symm
    | cast i =>
        have hq : addWord s q = projLast v := by
          dsimp [q]
          exact addWord_removeWord s (projLast v) havoid
        simp [sliceLift, appendLast, hq, projLast]

/-- The parent vertex `sliceLift s q` lies in `S` iff `q` lies in the
restricted slice. -/
lemma sliceLift_mem_S_iff (S : Finset (ArrVertex (m + 1) (k + 1)))
    (s : Fin (m + 1)) (q : ArrVertex m k) :
    sliceLift s q ∈ S ↔
      q ∈ restrictFinset s (sliceAt S s) (fun x hx => sliceAt_avoids S s hx) := by
  let hQ : ∀ x ∈ sliceAt S s, Avoids s x := fun x hx => sliceAt_avoids S s hx
  constructor
  · intro hmem
    have hslice : addWord s q ∈ sliceAt S s := by
      rw [mem_sliceAt]
      exact ⟨sliceLift s q, hmem, sliceLift_lastSym s q, sliceLift_projLast s q⟩
    have hmemR : removeWord s (addWord s q) (hQ _ hslice) ∈
        restrictFinset s (sliceAt S s) hQ := by
      unfold restrictFinset
      rw [Finset.mem_image]
      exact ⟨⟨addWord s q, hslice⟩, by simp, rfl⟩
    have hproof : hQ (addWord s q) hslice = addWord_avoids s q := Subsingleton.elim _ _
    have hrem : removeWord s (addWord s q) (hQ _ hslice) = q := by
      rw [hproof]
      exact removeWord_addWord s q
    simpa [hrem] using hmemR
  · intro hmemR
    unfold restrictFinset at hmemR
    rw [Finset.mem_image] at hmemR
    obtain ⟨x, hx, hxq⟩ := hmemR
    have hxslice : x.1 ∈ sliceAt S s := x.2
    obtain ⟨v, hvS, hvlast, hvproj⟩ := mem_sliceAt.mp hxslice
    have havoid : Avoids s x.1 := hQ x.1 hxslice
    have hxeq : addWord s q = x.1 := by
      have h := congrArg (addWord s) hxq
      rw [addWord_removeWord s x.1 havoid] at h
      exact h.symm
    have hvproj' : projLast v = addWord s q := by rw [hvproj, hxeq]
    have hv_eq : sliceLift s q = v := by
      apply eq_of_projLast_eq_of_lastSym_eq
      · rw [sliceLift_projLast, hvproj']
      · rw [sliceLift_lastSym, hvlast]
    rwa [hv_eq]

lemma drop_pos_addWord_eq_iff (s : Fin (m + 1)) (q q' : ArrVertex m k) (p : Fin k) :
    drop_pos (addWord s q) p = drop_pos (addWord s q') p ↔
      drop_pos q p = drop_pos q' p := by
  constructor
  · intro h
    funext x
    have hx := congrFun h x
    simp only [drop_pos, addWord, addSym] at hx ⊢
    exact addSym_injective s hx
  · intro h
    funext x
    simp only [drop_pos, addWord, addSym]
    exact congrArg (addSym s) (congrFun h x)

/-- Comparison of roots in non-last coordinates between `sliceLift s q` and
`sliceLift s q'`. -/
lemma drop_pos_sliceLift_castSucc_eq_iff (s : Fin (m + 1))
    (q q' : ArrVertex m k) (p : Fin k) :
    drop_pos (sliceLift s q) p.castSucc =
        drop_pos (sliceLift s q') p.castSucc ↔
      drop_pos (addWord s q) p = drop_pos (addWord s q') p := by
  constructor
  · intro h
    funext x
    have hx : (x.1.castSucc : Fin (k + 1)) ≠ p.castSucc := by
      intro heq
      exact x.2 (Fin.castSucc_injective _ heq)
    have hval := congrFun h ⟨x.1.castSucc, hx⟩
    simp only [drop_pos, sliceLift_castSucc] at hval
    change addSym s (q.1 x.1) = addSym s (q'.1 x.1)
    exact hval
  · intro h
    funext x
    by_cases hlast : x.1 = Fin.last k
    · simp only [drop_pos]
      change (sliceLift s q).1 x.1 = (sliceLift s q').1 x.1
      rw [hlast, sliceLift_last, sliceLift_last]
    · let i : Fin k := ⟨x.1.1, by
        have := x.1.isLt
        have hne : x.1.1 ≠ k := fun h' => hlast (Fin.ext h')
        omega⟩
      have hxi : i.castSucc = x.1 := by apply Fin.ext; simp [i]
      have hi : i ≠ p := by
        intro hip
        apply x.2
        rw [← hxi, hip]
      have hx := congrFun h ⟨i, hi⟩
      simp only [drop_pos] at hx
      simp only [drop_pos]
      change (sliceLift s q).1 x.1 = (sliceLift s q').1 x.1
      rw [← hxi, sliceLift_castSucc, sliceLift_castSucc]
      simp only [addSym] at hx ⊢
      exact hx

/-- Membership in a non-last coordinate boundary transfers between parent and
restricted slice. -/
lemma sliceLift_mem_coord_boundary_castSucc_iff
    (S : Finset (ArrVertex (m + 1) (k + 1))) (s : Fin (m + 1))
    (q : ArrVertex m k) (p : Fin k) :
    sliceLift s q ∈ coord_boundary S p.castSucc ↔
      q ∈ coord_boundary (restrictFinset s (sliceAt S s)
        (fun x hx => sliceAt_avoids S s hx)) p := by
  let hQ : ∀ x ∈ sliceAt S s, Avoids s x := fun x hx => sliceAt_avoids S s hx
  let Q := restrictFinset s (sliceAt S s) hQ
  have hQmem : sliceLift s q ∈ S ↔ q ∈ Q := sliceLift_mem_S_iff S s q
  simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hnotS, v, hvS, hdrop⟩
    have hxlast : ((Fin.last k : Fin (k + 1)) ≠ p.castSucc) := by
      intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
    have hlastval := congrFun hdrop ⟨Fin.last k, hxlast⟩
    simp only [drop_pos, sliceLift_last, lastSym] at hlastval
    have hvlast : lastSym v = s := hlastval.symm
    have hvslice : projLast v ∈ sliceAt S s := by
      rw [mem_sliceAt]
      exact ⟨v, hvS, hvlast, rfl⟩
    have havoid : Avoids s (projLast v) := sliceAt_avoids S s hvslice
    let qv := removeWord s (projLast v) havoid
    have hqv : sliceLift s qv = v := by
      apply eq_of_projLast_eq_of_lastSym_eq
      · rw [sliceLift_projLast]
        dsimp [qv]
        exact addWord_removeWord s (projLast v) havoid
      · rw [sliceLift_lastSym, hvlast]
    have hqvS : qv ∈ Q := (sliceLift_mem_S_iff S s qv).mp (by rw [hqv]; exact hvS)
    refine ⟨?_, qv, hqvS, ?_⟩
    · intro hqQ
      exact hnotS (hQmem.mpr hqQ)
    · have hdrop' : drop_pos (sliceLift s q) p.castSucc =
          drop_pos (sliceLift s qv) p.castSucc := by
        rw [hqv]
        exact hdrop
      have hadd := (drop_pos_sliceLift_castSucc_eq_iff s q qv p).mp hdrop'
      exact (drop_pos_addWord_eq_iff s q qv p).mp hadd
  · rintro ⟨hnotQ, qv, hqvQ, hdropQ⟩
    have hvS : sliceLift s qv ∈ S :=
      (sliceLift_mem_S_iff S s qv).mpr hqvQ
    refine ⟨?_, sliceLift s qv, hvS, ?_⟩
    · intro hqS
      exact hnotQ (hQmem.mp hqS)
    · have hadd := (drop_pos_addWord_eq_iff s q qv p).mpr hdropQ
      exact (drop_pos_sliceLift_castSucc_eq_iff s q qv p).mpr hadd

/-- Membership in the last-coordinate boundary corresponds to a projection
word in the pool, outside the slice. -/
lemma sliceLift_mem_coord_boundary_last_iff
    (S : Finset (ArrVertex (m + 1) (k + 1))) (s : Fin (m + 1))
    (q : ArrVertex m k) :
    sliceLift s q ∈ coord_boundary S (Fin.last k) ↔
      sliceLift s q ∉ S ∧ addWord s q ∈ projectionPool S := by
  simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hnotS, v, hvS, hdrop⟩
    refine ⟨hnotS, ?_⟩
    rw [mem_projectionPool]
    refine ⟨v, hvS, ?_⟩
    apply Subtype.ext
    funext i
    have hx : (i.castSucc : Fin (k + 1)) ≠ Fin.last k := Fin.castSucc_ne_last i
    have hval := congrFun hdrop ⟨i.castSucc, hx⟩
    simp only [drop_pos] at hval
    have hl : (sliceLift s q).1 i.castSucc = (addWord s q).1 i := by
      simp [sliceLift, appendLast, projLast]
    have hr : v.1 i.castSucc = (projLast v).1 i := rfl
    rw [hl, hr] at hval
    exact hval.symm
  · rintro ⟨hnotS, hpool⟩
    refine ⟨hnotS, ?_⟩
    obtain ⟨v, hvS, hvproj⟩ := mem_projectionPool.mp hpool
    refine ⟨v, hvS, ?_⟩
    funext x
    have hxlt : x.1.1 < k := by
      have hlt := x.1.isLt
      have hne : x.1 ≠ Fin.last k := x.2
      have hneval : x.1.1 ≠ k := fun h' => hne (Fin.ext h')
      omega
    let i : Fin k := ⟨x.1.1, hxlt⟩
    have hxi : i.castSucc = x.1 := by apply Fin.ext; simp [i]
    simp only [drop_pos]
    change (sliceLift s q).1 x.1 = v.1 x.1
    rw [← hxi, sliceLift_castSucc]
    have hvi := congrArg (fun w : ArrVertex (m + 1) k => w.1 i) hvproj
    change addSym s (q.1 i) = v.1 i.castSucc
    rw [show v.1 i.castSucc = (projLast v).1 i from rfl, hvi]
    rfl


/-- `addWord s q` lies in the slice boundary of `Q_s` exactly when `q` has
positive multiplicity in the restricted slice. -/
lemma addWord_mem_sliceBoundary_iff_mult_pos
    (S : Finset (ArrVertex (m + 1) (k + 1))) (s : Fin (m + 1))
    (q : ArrVertex m k) :
    addWord s q ∈ sliceBoundary s (sliceAt S s) ↔
      1 ≤ mult (restrictFinset s (sliceAt S s)
        (fun x hx => sliceAt_avoids S s hx)) q := by
  let hQ : ∀ x ∈ sliceAt S s, Avoids s x := fun x hx => sliceAt_avoids S s hx
  let Q := restrictFinset s (sliceAt S s) hQ
  have hliftQ : sliceLift s q ∈ S ↔ q ∈ Q := sliceLift_mem_S_iff S s q
  have hslice_not : addWord s q ∉ sliceAt S s ↔ q ∉ Q := by
    constructor
    · intro hnot hqQ
      have hS : sliceLift s q ∈ S := hliftQ.mpr hqQ
      have hmem : addWord s q ∈ sliceAt S s := by
        rw [mem_sliceAt]
        exact ⟨sliceLift s q, hS, sliceLift_lastSym s q, sliceLift_projLast s q⟩
      exact hnot hmem
    · intro hnot hmem
      have hS : sliceLift s q ∈ S := by
        obtain ⟨v, hvS, hvlast, hvproj⟩ := mem_sliceAt.mp hmem
        have hv_eq : sliceLift s q = v := by
          apply eq_of_projLast_eq_of_lastSym_eq
          · rw [sliceLift_projLast, hvproj]
          · rw [sliceLift_lastSym, hvlast]
        rwa [hv_eq]
      exact hnot (hliftQ.mp hS)
  constructor
  · intro hB
    have hb := mem_sliceBoundary_iff.mp hB
    obtain ⟨havoid, hnotSlice, q0, hq0slice, hadj⟩ := hb
    have hq0avoid : Avoids s q0 := sliceAt_avoids S s hq0slice
    let q0c := removeWord s q0 hq0avoid
    have hq0cQ : q0c ∈ Q := by
      unfold Q restrictFinset
      rw [Finset.mem_image]
      exact ⟨⟨q0, hq0slice⟩, by simp, by rfl⟩
    have hnotQ : q ∉ Q := hslice_not.mp hnotSlice
    have hadjC : arr_adjacent q0c q := by
      have hleft := (arr_adjacent_avoidEquiv s q0 (addWord s q) hq0avoid (addWord_avoids s q)).mpr hadj
      have hqrem : removeWord s (addWord s q) (addWord_avoids s q) = q := removeWord_addWord s q
      simpa [q0c, hqrem] using hleft
    unfold arr_adjacent at hadjC
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hadjC
    have hp_mem : p ∈ Finset.univ.filter (fun r : Fin k => q0c.1 r ≠ q.1 r) := by
      rw [hp]; simp
    have hp_ne : q0c.1 p ≠ q.1 p := (Finset.mem_filter.mp hp_mem).2
    have hagree : ∀ r : Fin k, r ≠ p → q0c.1 r = q.1 r := by
      intro r hrp
      by_contra hne
      have hr_mem : r ∈ Finset.univ.filter (fun t : Fin k => q0c.1 t ≠ q.1 t) := by
        simp [hne]
      rw [hp] at hr_mem
      exact hrp (Finset.mem_singleton.mp hr_mem)
    have hdrop : drop_pos q p = drop_pos q0c p := by
      funext x
      have hx := hagree x.1 x.2
      simp only [drop_pos]
      exact hx.symm
    have hqcoord : q ∈ coord_boundary Q p := by
      simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hnotQ, q0c, hq0cQ, hdrop⟩
    have hpos : 0 < (Finset.univ.filter (fun r : Fin k => q ∈ coord_boundary Q r)).card := by
      apply Finset.card_pos.mpr
      exact ⟨p, by simp [hqcoord]⟩
    simpa [mult] using hpos
  · intro hpos
    have hne : (Finset.univ.filter (fun r : Fin k =>
        q ∈ coord_boundary Q r)).Nonempty := Finset.card_pos.mp (by simpa [mult] using hpos)
    obtain ⟨p, hp⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hnotQ, q0c, hq0cQ, hdrop⟩ := hp
    have hq0slice : addWord s q0c ∈ sliceAt S s := by
      unfold Q restrictFinset at hq0cQ
      rw [Finset.mem_image] at hq0cQ
      obtain ⟨x, hx, hxq⟩ := hq0cQ
      have hxslice : x.1 ∈ sliceAt S s := x.2
      have havoid : Avoids s x.1 := hQ x.1 hxslice
      have hxeq : addWord s q0c = x.1 := by
        have := congrArg (addWord s) hxq
        rw [addWord_removeWord s x.1 havoid] at this
        exact this.symm
      simpa [hxeq] using hxslice
    have hadjC : arr_adjacent q0c q := by
      have hne : q0c ≠ q := by
        intro heq
        exact hnotQ (heq ▸ hq0cQ)
      have hsame : ∀ r : Fin k, r ≠ p → q0c.1 r = q.1 r := by
        intro r hrp
        have hx := congrFun hdrop ⟨r, hrp⟩
        simp only [drop_pos] at hx
        exact hx.symm
      have hp_ne : q0c.1 p ≠ q.1 p := by
        intro heq
        apply hne
        apply Subtype.ext
        funext r
        by_cases hrp : r = p
        · subst r; exact heq
        · exact hsame r hrp
      unfold arr_adjacent
      have hfilt : Finset.univ.filter (fun r : Fin k => q0c.1 r ≠ q.1 r) = {p} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hne
          by_contra hrp
          exact hne (hsame r hrp)
        · intro hrp
          subst r
          exact hp_ne
      rw [hfilt]
      simp
    have hadjP : arr_adjacent (addWord s q0c) (addWord s q) := by
      have hleft : arr_adjacent
          (removeWord s (addWord s q0c) (addWord_avoids s q0c))
          (removeWord s (addWord s q) (addWord_avoids s q)) := by
        simpa [removeWord_addWord] using hadjC
      exact (arr_adjacent_avoidEquiv s (addWord s q0c) (addWord s q)
        (addWord_avoids s q0c) (addWord_avoids s q)).mp hleft
    rw [sliceBoundary]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨addWord_avoids s q, ?_, addWord s q0c, hq0slice, hadjP⟩
    exact hslice_not.mpr hnotQ

lemma card_filter_fin_succ (P : Fin (k + 1) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun p : Fin k => P p.castSucc)).card +
        (if P (Fin.last k) then 1 else 0) := by
  classical
  rw [Finset.card_filter, Finset.card_filter]
  rw [Fin.sum_univ_castSucc]

/-- Multiplicity of a lifted slice vertex splits into the restricted-slice
multiplicity plus the possible last-coordinate incidence. -/
lemma mult_sliceLift_eq (S : Finset (ArrVertex (m + 1) (k + 1)))
    (s : Fin (m + 1)) (q : ArrVertex m k) :
    mult S (sliceLift s q) =
      mult (restrictFinset s (sliceAt S s)
        (fun x hx => sliceAt_avoids S s hx)) q +
        (if sliceLift s q ∈ coord_boundary S (Fin.last k) then 1 else 0) := by
  let Q := restrictFinset s (sliceAt S s) (fun x hx => sliceAt_avoids S s hx)
  change (Finset.univ.filter (fun p : Fin (k + 1) =>
      sliceLift s q ∈ coord_boundary S p)).card = _
  rw [card_filter_fin_succ]
  have hset : (Finset.univ.filter (fun p : Fin k =>
        sliceLift s q ∈ coord_boundary S p.castSucc)) =
      (Finset.univ.filter (fun p : Fin k =>
        q ∈ coord_boundary Q p)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact sliceLift_mem_coord_boundary_castSucc_iff S s q p
  rw [hset]
  rfl


lemma mult_eq_zero_of_mem {n m : ℕ} (V : Finset (ArrVertex n m))
    {w : ArrVertex n m} (hw : w ∈ V) : mult V w = 0 := by
  unfold mult
  have hempty : (Finset.univ.filter (fun p : Fin m => w ∈ coord_boundary V p)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro p _
    simp [coord_boundary, hw]
  rw [hempty]
  simp

/-- Pointwise identity for the collision contribution of a lifted slice
vertex. -/
lemma mult_sliceLift_sub_one_eq (S : Finset (ArrVertex (m + 1) (k + 1)))
    (s : Fin (m + 1)) (q : ArrVertex m k) :
    mult S (sliceLift s q) - 1 =
      (mult (restrictFinset s (sliceAt S s)
        (fun x hx => sliceAt_avoids S s hx)) q - 1) +
        (if addWord s q ∈ sliceBoundary s (sliceAt S s) ∩ projectionPool S
          then 1 else 0) := by
  have hm := mult_sliceLift_eq S s q
  have hlast := sliceLift_mem_coord_boundary_last_iff S s q
  have hB := addWord_mem_sliceBoundary_iff_mult_pos S s q
  have hliftQ : q ∈ restrictFinset s (sliceAt S s)
        (fun x hx => sliceAt_avoids S s hx) ↔ sliceLift s q ∈ S :=
    (sliceLift_mem_S_iff S s q).symm
  by_cases hq : q ∈ restrictFinset s (sliceAt S s)
        (fun x hx => sliceAt_avoids S s hx)
  · have hS : sliceLift s q ∈ S := hliftQ.mp hq
    have hQzero : mult (restrictFinset s (sliceAt S s)
        (fun x hx => sliceAt_avoids S s hx)) q = 0 :=
      mult_eq_zero_of_mem _ hq
    have hSzero : mult S (sliceLift s q) = 0 := mult_eq_zero_of_mem S hS
    have hnotlast : ¬ sliceLift s q ∈ coord_boundary S (Fin.last k) := by
      intro h
      exact (hlast.mp h).1 hS
    have hIlast : (if sliceLift s q ∈ coord_boundary S (Fin.last k) then (1 : ℕ) else 0) = 0 := by
      simp [hnotlast]
    have hBfalse : ¬ addWord s q ∈ sliceBoundary s (sliceAt S s) := by
      intro hmem
      have hpos := hB.mp hmem
      omega
    have hIfalse : (if addWord s q ∈ sliceBoundary s (sliceAt S s) ∩
        projectionPool S then (1 : ℕ) else 0) = 0 := by
      have : addWord s q ∉ sliceBoundary s (sliceAt S s) ∩ projectionPool S := by
        simp [hBfalse]
      simp [this]
    rw [hSzero, hQzero, hIfalse]
  · have hSnot : sliceLift s q ∉ S := by
      intro hS
      exact hq (hliftQ.mpr hS)
    have hlast_iff : sliceLift s q ∈ coord_boundary S (Fin.last k) ↔
        addWord s q ∈ projectionPool S := by
      rw [hlast]
      simp [hSnot]
    by_cases hP : addWord s q ∈ projectionPool S
    · have hIlast : (if sliceLift s q ∈ coord_boundary S (Fin.last k) then (1 : ℕ) else 0) = 1 := by
        simp [hlast_iff, hP]
      have hIinter : (if addWord s q ∈ sliceBoundary s (sliceAt S s) ∩
          projectionPool S then (1 : ℕ) else 0) =
          if addWord s q ∈ sliceBoundary s (sliceAt S s) then 1 else 0 := by
        by_cases hb : addWord s q ∈ sliceBoundary s (sliceAt S s)
        · simp [hb, hP]
        · simp [hb]
      rw [hm, hIlast, hIinter]
      by_cases hb : addWord s q ∈ sliceBoundary s (sliceAt S s)
      · have hpos : 1 ≤ mult (restrictFinset s (sliceAt S s)
          (fun x hx => sliceAt_avoids S s hx)) q := hB.mp hb
        simp [hb]
        omega
      · have hzero : mult (restrictFinset s (sliceAt S s)
            (fun x hx => sliceAt_avoids S s hx)) q = 0 := by
          have : ¬ 1 ≤ mult (restrictFinset s (sliceAt S s)
              (fun x hx => sliceAt_avoids S s hx)) q := fun h => hb (hB.mpr h)
          omega
        simp [hb, hzero]
    · have hIlast : (if sliceLift s q ∈ coord_boundary S (Fin.last k) then (1 : ℕ) else 0) = 0 := by
        simp [hlast_iff, hP]
      have hIinter : (if addWord s q ∈ sliceBoundary s (sliceAt S s) ∩
          projectionPool S then (1 : ℕ) else 0) = 0 := by
        have : addWord s q ∉ sliceBoundary s (sliceAt S s) ∩ projectionPool S := by
          simp [hP]
        simp [this]
      rw [hm, hIlast, hIinter]
      simp


lemma addWord_injective_local (s : Fin (m + 1)) :
    Function.Injective (addWord (k := k) s) := by
  intro q q' h
  apply Subtype.ext
  funext i
  have hval := congrArg (fun v : ArrVertex (m + 1) k => v.1 i) h
  simpa [addWord, addSym] using addSym_injective s hval

/-- Summing an indicator over child vertices counts the corresponding set of
parent projection words avoiding `s`. -/
lemma sum_indicator_addWord_mem (s : Fin (m + 1))
    (B : Finset (ArrVertex (m + 1) k))
    (hB : ∀ w ∈ B, Avoids s w) :
    (∑ q : ArrVertex m k, if addWord s q ∈ B then (1 : ℕ) else 0) = B.card := by
  let F := Finset.univ.filter (fun q : ArrVertex m k => addWord s q ∈ B)
  have hsum : (∑ q : ArrVertex m k,
      if addWord s q ∈ B then (1 : ℕ) else 0) = F.card := by
    rw [Finset.card_filter]
  rw [hsum]
  have himg : F.image (addWord s) = B := by
    ext w
    rw [Finset.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (Finset.mem_filter.mp hq).2
    · intro hw
      have havoid : Avoids s w := hB w hw
      let q := removeWord s w havoid
      refine ⟨q, ?_, addWord_removeWord s w havoid⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp [q]
      rwa [addWord_removeWord s w havoid]
  rw [← himg, Finset.card_image_of_injective _ (addWord_injective_local s)]

/-- **Exact last-coordinate slice recurrence for cross-collisions.**
For `S ⊆ A(m+1, k+1)`, with restricted slices `Q_s` and projection pool `P`,
`X(S) = Σ_s X(Q_s) + Σ_s |∂Q_s ∩ P|`. -/
theorem cross_collisions_slice_recurrence
    (S : Finset (ArrVertex (m + 1) (k + 1))) :
    cross_collisions S =
      (∑ s : Fin (m + 1), cross_collisions
        (restrictFinset s (sliceAt S s) (fun x hx => sliceAt_avoids S s hx))) +
      (∑ s : Fin (m + 1),
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) := by
  let f : ArrVertex (m + 1) (k + 1) → ℕ := fun w => mult S w - 1
  have hsplit : (∑ w : ArrVertex (m + 1) (k + 1), f w) =
      ∑ s : Fin (m + 1), ∑ q : ArrVertex m k, f (sliceLift s q) := by
    rw [← Finset.sum_fiberwise Finset.univ lastSym f]
    apply Finset.sum_congr rfl
    intro s _
    have hfilter : Finset.univ.filter (fun w : ArrVertex (m + 1) (k + 1) =>
        lastSym w = s) = Finset.univ.image (sliceLift (k := k) s) :=
      (sliceLift_image_univ s).symm
    rw [hfilter, Finset.sum_image]
    intro q _ q' _ h
    exact sliceLift_injective s h
  have hterm : ∀ s : Fin (m + 1),
      (∑ q : ArrVertex m k, f (sliceLift s q)) =
        cross_collisions (restrictFinset s (sliceAt S s)
          (fun x hx => sliceAt_avoids S s hx)) +
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card := by
    intro s
    have hcongr : (∑ q : ArrVertex m k, f (sliceLift s q)) =
        ∑ q : ArrVertex m k,
          ((mult (restrictFinset s (sliceAt S s)
              (fun x hx => sliceAt_avoids S s hx)) q - 1) +
            (if addWord s q ∈ sliceBoundary s (sliceAt S s) ∩ projectionPool S
              then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro q _
      exact mult_sliceLift_sub_one_eq S s q
    rw [hcongr, Finset.sum_add_distrib]
    have hX : (∑ q : ArrVertex m k,
        (mult (restrictFinset s (sliceAt S s)
          (fun x hx => sliceAt_avoids S s hx)) q - 1)) =
        cross_collisions (restrictFinset s (sliceAt S s)
          (fun x hx => sliceAt_avoids S s hx)) :=
      (cross_collisions_eq_sum _).symm
    have hI : (∑ q : ArrVertex m k,
        if addWord s q ∈ sliceBoundary s (sliceAt S s) ∩ projectionPool S
          then (1 : ℕ) else 0) =
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card := by
      apply sum_indicator_addWord_mem
      intro w hw
      exact (mem_sliceBoundary_iff.mp (Finset.mem_inter.mp hw).1).1
    rw [hX, hI]
  calc
    cross_collisions S = ∑ w : ArrVertex (m + 1) (k + 1), f w :=
      cross_collisions_eq_sum S
    _ = ∑ s : Fin (m + 1), ∑ q : ArrVertex m k, f (sliceLift s q) := hsplit
    _ = ∑ s : Fin (m + 1),
        (cross_collisions (restrictFinset s (sliceAt S s)
            (fun x hx => sliceAt_avoids S s hx)) +
          (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) := by
        apply Finset.sum_congr rfl
        intro s _
        exact hterm s
    _ = (∑ s : Fin (m + 1), cross_collisions
          (restrictFinset s (sliceAt S s) (fun x hx => sliceAt_avoids S s hx))) +
        (∑ s : Fin (m + 1),
          (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) :=
      Finset.sum_add_distrib

end SliceCollisionRecurrence

end

end Arrangement
