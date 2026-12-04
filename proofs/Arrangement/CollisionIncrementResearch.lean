import Arrangement.ArrangementExtraconnectivity
import Arrangement.CrossCollisionsResearch

/-!
# One-step cross-collision increment research

This file records the exact Lean interface for the local inequality needed to
prove Hamming collision-maximality. The equivalent natural-number form avoids
subtracting the target when it is negative:

    X(child) + 2 * popcount(t) ≤ X(parent) + 1 + bit_length(t).

The finite-host enumerator is `src/collision_step_exhaustive.cpp`; this research
statement is not part of the capstone dependency chain.

The intended proof will need a structural analysis of how the added vertex's
coordinate roots are covered by the parent, rather than more finite search.
-/

/-- Defect in a fixed arrangement host. -/
def arrangementDefect {n k : ℕ} (S : Finset (ArrVertex n k)) : ℕ :=
  S.card * k - sum_unique_roots S

/-- Vertices adjacent to `S` but outside it: the external vertex boundary. -/
noncomputable def externalBoundary {n k : ℕ} (S : Finset (ArrVertex n k)) :
    Finset (ArrVertex n k) := by
  classical
  exact Finset.univ.filter (fun w => w ∉ S ∧ ∃ u ∈ S, arr_adjacent u w)

/-- The `q`-line through `v`: vertices with the same deleted `q`-root. -/
noncomputable def rootLine {n k : ℕ} (v : ArrVertex n k) (q : Fin k) :
    Finset (ArrVertex n k) := by
  classical
  exact Finset.univ.filter (fun w => drop_pos w q = drop_pos v q)

/-- Number of coordinates at which `v`'s deleted root already occurs in `S`. -/
noncomputable def sharedRoots {n k : ℕ} (S : Finset (ArrVertex n k))
    (v : ArrVertex n k) : ℕ := by
  classical
  exact (Finset.univ.filter (fun q : Fin k =>
    drop_pos v q ∈ S.image (fun w => drop_pos w q))).card

/-- Vertices on `v`'s new coordinate lines that already lie in the external
    boundary of `S`, summed over the coordinates with a new root. -/
noncomputable def newLineHits {n k : ℕ} (S : Finset (ArrVertex n k))
    (v : ArrVertex n k) : ℕ := by
  classical
  exact (Finset.univ : Finset (Fin k)).sum (fun q =>
    if drop_pos v q ∈ S.image (fun w => drop_pos w q) then 0
    else ((externalBoundary S) ∩ (rootLine v q \ {v})).card)

/-- Inserting `v` raises the defect by exactly the number of covered roots. -/
def DefectIncrementIdentity : Prop :=
  ∀ (n k : ℕ) (S : Finset (ArrVertex n k)) (v : ArrVertex n k),
    v ∉ S →
    arrangementDefect (insert v S) = arrangementDefect S + sharedRoots S v

/-- The defect-increment identity, proved from the root-count identity. -/
theorem defectIncrementIdentity : DefectIncrementIdentity := by
  intro n k S v hv
  have hcard : (insert v S).card = S.card + 1 :=
    Finset.card_insert_of_notMem hv
  have hU := sum_unique_roots_insert S v
  have hleS : sum_unique_roots S ≤ S.card * k :=
    sum_unique_roots_le_rk S.card S rfl
  have hleI : sum_unique_roots (insert v S) ≤ (insert v S).card * k :=
    sum_unique_roots_le_rk (insert v S).card (insert v S) rfl
  have hshared : sharedRoots S v =
      (Finset.univ.filter (fun p : Fin k =>
        drop_pos v p ∈ S.image (fun w => drop_pos w p))).card := by
    simp [sharedRoots]
  rw [← hshared] at hU
  have hcardZ : ((insert v S).card : ℤ) = (S.card : ℤ) + 1 := by
    exact_mod_cast hcard
  have hUZ : (sum_unique_roots (insert v S) : ℤ) + (sharedRoots S v : ℤ) =
      (sum_unique_roots S : ℤ) + (k : ℤ) := by
    exact_mod_cast hU
  have hDZ : (arrangementDefect (insert v S) : ℤ) =
      (arrangementDefect S : ℤ) + (sharedRoots S v : ℤ) := by
    unfold arrangementDefect
    rw [Nat.cast_sub hleI, Nat.cast_sub hleS]
    push_cast
    rw [hcardZ]
    nlinarith [hUZ]
  exact_mod_cast hDZ

/-- Exact per-coordinate split of the collision increment, as checked by
    `src/collision_step_exhaustive.cpp --split`. The split is unconditional
    apart from `v ∉ S`; it does not use maximum defect. -/
def CollisionSplitIdentity : Prop :=
  ∀ (n k : ℕ) (S : Finset (ArrVertex n k)) (v : ArrVertex n k),
    v ∉ S →
    (cross_collisions (insert v S) : ℤ) - (cross_collisions S : ℤ) =
      (if 1 ≤ sharedRoots S v then (1 : ℤ) else 0) -
        (sharedRoots S v : ℤ) + (newLineHits S v : ℤ)

/-- Counting form of the local bound: the new coordinate lines meet the
    parent's external boundary at most `bit_length t - popcount t` times. -/
def ReducedCollisionBound : Prop :=
  ∀ (n k t : ℕ) (S : Finset (ArrVertex n k)) (v : ArrVertex n k),
    S.card = t → v ∉ S →
    arrangementDefect S = E_seq t →
    arrangementDefect (insert v S) = E_seq (t + 1) →
    newLineHits S v ≤ bit_length t - popcount t

/-- The proposed local collision increment bound for every maximum-defect
    parent and every one-vertex extension that is also maximum-defect. Here
    `t` is the parent size `R−1`; the `t=0` case corresponds to `R=1`. -/
def CollisionIncrementBound : Prop :=
  ∀ (n k t : ℕ) (S : Finset (ArrVertex n k)) (v : ArrVertex n k),
    S.card = t → v ∉ S →
    arrangementDefect S = E_seq t →
    arrangementDefect (insert v S) = E_seq (t + 1) →
    cross_collisions (insert v S) + 2 * popcount t ≤
      cross_collisions S + 1 + bit_length t

/-- At `t=0`, the displayed target is `1`, as expected for the singleton step. -/
theorem collision_increment_target_zero :
    1 + bit_length 0 - 2 * popcount 0 = 1 := by
  simp [bit_length, popcount]

/-- The displayed natural-number statement is equivalent over integers to
    `ΔX ≤ 1 + bit_length(t) − 2*popcount(t)`. -/
theorem collision_increment_bound_as_int (xChild xParent t : ℕ) :
    (xChild + 2 * popcount t ≤ xParent + 1 + bit_length t) ↔
      ((xChild : ℤ) - xParent ≤
        (1 : ℤ) + bit_length t - 2 * popcount t) := by
  omega

/-! ## Exact bookkeeping identity for a one-vertex step

The next step is to rewrite this global collision increment in terms of the
new coordinate lines and their overlap with the old external boundary. This
lemma records the first exact identity, directly from the definitions of
`cross_collisions` and `total_coord_edges`.
-/

/-- Integer change in the external boundary in one coordinate. -/
def coordBoundaryChange {n k : ℕ} (S : Finset (ArrVertex n k))
    (v : ArrVertex n k) (q : Fin k) : ℤ :=
  ((coord_boundary (insert v S) q).card : ℤ) -
    ((coord_boundary S q).card : ℤ)

/-- Integer change in the external-boundary union in one step. -/
def externalBoundaryChange {n k : ℕ} (S : Finset (ArrVertex n k))
    (v : ArrVertex n k) : ℤ :=
  (external_neighbors (insert v S) : ℤ) - external_neighbors S

/-- The change in `cross_collisions` is the sum of the per-coordinate boundary
    changes minus the change in the external-boundary union. This identity is
    unconditional; it does not assume maximum defect or `v ∉ S`. -/
theorem cross_collision_step_boundary_identity {n k : ℕ}
    (S : Finset (ArrVertex n k)) (v : ArrVertex n k) :
    ((cross_collisions (insert v S) : ℤ) - cross_collisions S) =
      (∑ q : Fin k, coordBoundaryChange S v q) -
        externalBoundaryChange S v := by
  have hinc (T : Finset (ArrVertex n k)) :
      external_neighbors T + cross_collisions T = total_coord_edges T := by
    have hdecomp := external_neighbors_decomp T (external_neighbors_le_total_coord T)
    unfold cross_collisions at hdecomp ⊢
    omega
  have hsum :
      ((total_coord_edges (insert v S) : ℕ) : ℤ) - total_coord_edges S =
        ∑ q : Fin k, coordBoundaryChange S v q := by
    simp [total_coord_edges, coordBoundaryChange, Finset.sum_sub_distrib]
  have hchild := congrArg (fun x : ℕ => (x : ℤ)) (hinc (insert v S))
  have hparent := congrArg (fun x : ℕ => (x : ℤ)) (hinc S)
  push_cast at hchild hparent
  dsimp [externalBoundaryChange]
  omega

/-- The split identity and the counting bound imply the local collision
    increment bound. -/
theorem collisionIncrementBound_of_split
    (hsplit : CollisionSplitIdentity)
    (hred : ReducedCollisionBound) :
    CollisionIncrementBound := by
  intro n k t S v hS hv hdefS hdefC
  have hshared : sharedRoots S v = popcount t := by
    have h := defectIncrementIdentity n k S v hv
    have hE : E_seq (t + 1) = E_seq t + popcount t := rfl
    omega
  have hs := hsplit n k S v hv
  rw [hshared] at hs
  have hr := hred n k t S v hS hv hdefS hdefC
  have hp_le : popcount t ≤ bit_length t := Arrangement.popcount_le_bit_length t
  have hc : (newLineHits S v : ℤ) ≤ (bit_length t : ℤ) - (popcount t : ℤ) := by
    have hcast :
        (newLineHits S v : ℤ) ≤ ((bit_length t - popcount t : ℕ) : ℤ) := by
      exact_mod_cast hr
    have hsub : ((bit_length t - popcount t : ℕ) : ℤ) =
        (bit_length t : ℤ) - (popcount t : ℤ) := Nat.cast_sub hp_le
    omega
  have hInt : (cross_collisions (insert v S) : ℤ) + 2 * (popcount t : ℤ) ≤
      (cross_collisions S : ℤ) + 1 + (bit_length t : ℤ) := by
    by_cases hp : 1 ≤ popcount t
    · have hif : (if 1 ≤ popcount t then (1 : ℤ) else 0) = 1 := if_pos hp
      rw [hif] at hs
      omega
    · have hp0 : popcount t = 0 := by omega
      have hif : (if 1 ≤ popcount t then (1 : ℤ) else 0) = 0 := if_neg hp
      rw [hif, hp0] at hs
      rw [hp0] at hc
      norm_num at hc ⊢
      omega
  exact_mod_cast hInt
