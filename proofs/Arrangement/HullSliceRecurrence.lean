import Arrangement.SliceIdentityResearch
import Arrangement.ArrangementExtraconnectivity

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

lemma sliceAt_subset_pool (S : Finset (ArrVertex n (k + 1))) (s : Fin n) :
    sliceAt S s ⊆ projectionPool S := by
  intro q hq
  obtain ⟨v, hv, -, hp⟩ := mem_sliceAt.mp hq
  exact mem_projectionPool.mpr ⟨v, hv, hp⟩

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

end

end Arrangement
