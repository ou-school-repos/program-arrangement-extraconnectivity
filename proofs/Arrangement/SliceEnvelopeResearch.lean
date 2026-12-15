import Arrangement.PlainRecursionResearch
import Mathlib.Tactic

/-!
# Analytic slice-envelope bounds for `plainBound`

These results separate the partition-independent arithmetic of the plain
recursion from any finite enumeration.  The main identity rewrites
`plainBound` in terms of

* the number `t` of nonempty slices,
* the total child-profile value `S` on nonempty slices,
* the total useful absorption `U` on nonempty slices.

From that identity, a pointwise lower envelope for the child profile gives a
parent lower bound in closed form.  No partition or pool is enumerated.
-/

namespace Arrangement
open Finset

/-- Indices of nonempty slices of a slice-size vector `a`. -/
def occupiedSlices {m : ℕ} (a : Fin m → ℕ) : Finset (Fin m) :=
  univ.filter (fun s => a s ≠ 0)

/-- Number of slices of exact size `q`. -/
def sliceCount {m : ℕ} (a : Fin m → ℕ) (q : ℕ) : ℕ :=
  (univ.filter (fun s => a s = q)).card

lemma mem_occupiedSlices {m : ℕ} {a : Fin m → ℕ} {s : Fin m} :
    s ∈ occupiedSlices a ↔ a s ≠ 0 := by
  simp [occupiedSlices]

lemma card_emptySlices {m : ℕ} (a : Fin m → ℕ) :
    (univ.filter (fun s : Fin m => a s = 0)).card =
      m - (occupiedSlices a).card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin m))) (p := fun s : Fin m => a s ≠ 0)
  have hc : (univ : Finset (Fin m)).card = m := by simp
  rw [hc] at h
  have hfilter : (univ.filter (fun s : Fin m => ¬ a s ≠ 0)) =
      univ.filter (fun s : Fin m => a s = 0) := by
    ext x
    simp
  rw [hfilter] at h
  have hocc : (univ.filter (fun s : Fin m => a s ≠ 0)) = occupiedSlices a := rfl
  rw [hocc] at h
  omega

lemma sum_univ_eq_occupied_add_empty {m : ℕ} {M : Type*}
    [AddCommMonoid M] (a : Fin m → ℕ) (f : Fin m → M) :
    (∑ s : Fin m, f s) =
      (∑ s ∈ occupiedSlices a, f s) +
        (∑ s ∈ univ.filter (fun s : Fin m => a s = 0), f s) := by
  have h := Finset.sum_filter_add_sum_filter_not
    (s := (univ : Finset (Fin m))) (p := fun s => a s = 0) (f := f)
  have h' : (univ.filter (fun s : Fin m => ¬ a s = 0)) =
      occupiedSlices a := by
    ext x
    simp [occupiedSlices]
  calc
    (∑ s : Fin m, f s)
        = (∑ s ∈ univ.filter (fun s : Fin m => a s = 0), f s) +
            (∑ s ∈ univ.filter (fun s : Fin m => ¬ a s = 0), f s) := h.symm
    _ = _ := by rw [h', add_comm]

/-- Capping the absorption at the pool size makes the base residual equal to
`max 0 (φ + a - P)`. -/
lemma slice_residual_base_eq_pool (φ P a : ℕ) :
    slice_residual_base φ P a P = max 0 (φ + a - P) := by
  unfold slice_residual_base
  omega

/-- Under the same cap, the useful absorption equals
`max 0 (P - a - φ)`. -/
lemma slice_residual_useful_eq_pool (φ P a : ℕ) :
    slice_residual_useful φ P a (slice_residual_base φ P a P)
      = max 0 (P - a - φ) := by
  unfold slice_residual_useful slice_residual_base
  omega

/-- Pointwise relation between base residual and useful absorption. -/
lemma slice_envelope_relation (φ P a : ℕ) :
    max 0 (φ + a - P) + P = max 0 (P - a - φ) + φ + a := by
  omega

lemma sum_base_slices {m : ℕ} (a : Fin m → ℕ) (φ : ℕ → ℕ) (P : ℕ) :
    (∑ s : Fin m,
        slice_residual_base (if a s = 0 then 0 else φ (a s)) P (a s) P)
      = ∑ s ∈ occupiedSlices a, max 0 (φ (a s) + a s - P) := by
  rw [← Finset.sum_subset (Finset.subset_univ (occupiedSlices a))]
  · apply Finset.sum_congr rfl
    intro s hs
    have hne : a s ≠ 0 := mem_occupiedSlices.mp hs
    rw [ite_eq_right (by omega : ¬ a s = 0), slice_residual_base_eq_pool]
  · intro s _ hs
    have hzero : a s = 0 := by
      by_contra hne
      exact hs (mem_occupiedSlices.mpr hne)
    simp [hzero, slice_residual_base]

lemma sum_useful_slices {m : ℕ} (a : Fin m → ℕ) (φ : ℕ → ℕ) (P : ℕ) :
    (∑ s : Fin m,
        slice_residual_useful (if a s = 0 then 0 else φ (a s)) P (a s)
          (slice_residual_base (if a s = 0 then 0 else φ (a s)) P (a s) P))
      = (∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s))) +
          (m - (occupiedSlices a).card) * P := by
  rw [sum_univ_eq_occupied_add_empty a]
  have hocc :
      (∑ s ∈ occupiedSlices a,
          slice_residual_useful (if a s = 0 then 0 else φ (a s)) P (a s)
            (slice_residual_base (if a s = 0 then 0 else φ (a s)) P (a s) P))
        = ∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s)) := by
    apply Finset.sum_congr rfl
    intro s hs
    have hne : a s ≠ 0 := mem_occupiedSlices.mp hs
    rw [ite_eq_right (by omega : ¬ a s = 0), slice_residual_useful_eq_pool]
  have hemp :
      (∑ s ∈ univ.filter (fun s : Fin m => a s = 0),
          slice_residual_useful (if a s = 0 then 0 else φ (a s)) P (a s)
            (slice_residual_base (if a s = 0 then 0 else φ (a s)) P (a s) P))
        = (univ.filter (fun s : Fin m => a s = 0)).card * P := by
    calc
      (∑ s ∈ univ.filter (fun s : Fin m => a s = 0),
          slice_residual_useful (if a s = 0 then 0 else φ (a s)) P (a s)
            (slice_residual_base (if a s = 0 then 0 else φ (a s)) P (a s) P))
          = ∑ _s ∈ univ.filter (fun s : Fin m => a s = 0), P := by
            apply Finset.sum_congr rfl
            intro s hs
            have hzero : a s = 0 := (Finset.mem_filter.mp hs).2
            simp [hzero, slice_residual_base, slice_residual_useful]
      _ = (univ.filter (fun s : Fin m => a s = 0)).card * P := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp
  rw [hocc, hemp, card_emptySlices]

lemma sum_occupied_slices_eq_sum {m : ℕ} (a : Fin m → ℕ) :
    (∑ s ∈ occupiedSlices a, a s) = ∑ s : Fin m, a s := by
  apply Finset.sum_subset (Finset.subset_univ (occupiedSlices a))
  intro s _ hs
  by_contra hne
  exact hs (mem_occupiedSlices.mpr hne)

lemma sum_base_add_card_mul {m : ℕ} (a : Fin m → ℕ) (φ : ℕ → ℕ) (P : ℕ) :
    (∑ s ∈ occupiedSlices a, max 0 (φ (a s) + a s - P)) +
        (occupiedSlices a).card * P
      = (∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s))) +
          (∑ s ∈ occupiedSlices a, φ (a s)) +
          (∑ s ∈ occupiedSlices a, a s) := by
  have hsumP :
      (∑ s ∈ occupiedSlices a, P) = (occupiedSlices a).card * P := by
    rw [Finset.sum_const, nsmul_eq_mul]
    simp
  rw [← hsumP, ← Finset.sum_add_distrib]
  calc
    (∑ s ∈ occupiedSlices a, (max 0 (φ (a s) + a s - P) + P))
        = ∑ s ∈ occupiedSlices a,
            (max 0 (P - a s - φ (a s)) + φ (a s) + a s) := by
          apply Finset.sum_congr rfl
          intro s _
          exact slice_envelope_relation (φ (a s)) P (a s)
    _ = _ := by
          simp only [Finset.sum_add_distrib]

lemma nat_cast_max_zero_sub (x y : ℕ) :
    ((max 0 (x - y) : ℕ) : ℤ) = max 0 ((x : ℤ) - (y : ℤ)) := by
  omega

/-- Exact occupied-slice form of `plainBound`: only the occupied slices carry
profile values, while empty slices contribute one full pool of useful
absorption. -/
theorem plainBound_eq_occupied {N K : ℕ} (hK : K ≤ N + 1) (R P : ℕ)
    (a : Fin (N + 1) → ℕ) (φ : ℕ → ℕ)
    (hR : R = ∑ s, a s)
    (hPool : R ≤ (N + 1 - K) * P) :
    (plainBound N K R P a φ : ℤ) =
      (((N + 1 : ℕ) : ℤ) - (K : ℤ) -
          ((occupiedSlices a).card : ℕ)) * (P : ℤ)
        + ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ)
        + max ((∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s)) : ℕ) : ℤ)
            (((K : ℤ) - ((N + 1 : ℕ) : ℤ) +
              ((occupiedSlices a).card : ℕ)) * (P : ℤ)) := by
  let ψ : Fin (N + 1) → ℕ := fun s => if a s = 0 then 0 else φ (a s)
  let occ := occupiedSlices a
  let B : ℕ := ∑ s : Fin (N + 1),
    slice_residual_base (ψ s) P (a s) P
  let U' : ℕ := ∑ s : Fin (N + 1),
    slice_residual_useful (ψ s) P (a s)
      (slice_residual_base (ψ s) P (a s) P)
  let S : ℕ := ∑ s ∈ occ, φ (a s)
  let U : ℕ := ∑ s ∈ occ, max 0 (P - a s - φ (a s))
  have hbase : B = ∑ s ∈ occ, max 0 (φ (a s) + a s - P) := by
    simpa [B, ψ, occ] using sum_base_slices a φ P
  have huse : U' = U + (N + 1 - occ.card) * P := by
    simpa [U', U, ψ, occ] using sum_useful_slices a φ P
  have hrel : B + occ.card * P = U + S + R := by
    have h := sum_base_add_card_mul a φ P
    have hsum : (∑ s ∈ occ, a s) = R := by
      rw [show occ = occupiedSlices a from rfl, sum_occupied_slices_eq_sum]
      exact hR.symm
    rw [hsum] at h
    simpa [hbase, U, S] using h
  have htle : occ.card ≤ N + 1 := by
    have h := Finset.card_le_univ occ
    simpa using h
  have hB_int : (B : ℤ) =
      (U : ℤ) + (S : ℤ) + (R : ℤ) - (occ.card : ℕ) * (P : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hrel
    have h' : ((B : ℕ) : ℤ) + ((occ.card * P : ℕ) : ℤ) =
        (U : ℤ) + (S : ℤ) + (R : ℤ) := by
      simpa using h
    have hcast : ((occ.card * P : ℕ) : ℤ) =
        ((occ.card : ℕ) : ℤ) * (P : ℤ) := by push_cast; rfl
    rw [hcast] at h'
    linarith
  have hU'_int : (U' : ℤ) =
      (U : ℤ) + (((N + 1 : ℕ) : ℤ) - ((occ.card : ℕ) : ℤ)) * (P : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) huse
    have h' : (U' : ℤ) = (U : ℤ) +
        (((N + 1 - occ.card : ℕ) : ℤ)) * (P : ℤ) := by
      simpa using h
    rw [Nat.cast_sub htle] at h'
    exact h'
  have hpb : (plainBound N K R P a φ : ℤ) =
      (((N + 1 : ℕ) : ℤ) - (K : ℤ)) * (P : ℤ) - (R : ℤ) +
        (B : ℤ) + max 0 ((K : ℤ) * (P : ℤ) - (U' : ℤ)) := by
    unfold plainBound
    simp only [Nat.cast_add]
    change (((N + 1 - K) * P - R : ℕ) : ℤ) + (B : ℤ) +
        ((max 0 (K * P - U') : ℕ) : ℤ) =
      (((N + 1 : ℕ) : ℤ) - (K : ℤ)) * (P : ℤ) - (R : ℤ) +
        (B : ℤ) + max 0 ((K : ℤ) * (P : ℤ) - (U' : ℤ))
    have hfirst : (((N + 1 - K) * P - R : ℕ) : ℤ) =
        ((((N + 1 : ℕ) : ℤ) - (K : ℤ)) * (P : ℤ)) - (R : ℤ) := by
      rw [Nat.cast_sub hPool, Nat.cast_mul, Nat.cast_sub hK]
    have hlast : ((max 0 (K * P - U') : ℕ) : ℤ) =
        max 0 ((K : ℤ) * (P : ℤ) - (U' : ℤ)) := by
      have := nat_cast_max_zero_sub (K * P) U'
      simpa [Nat.cast_mul] using this
    rw [hfirst, hlast]
  have hmaxeq : (U : ℤ) + max 0
      ((((K : ℤ) - ((N + 1 : ℕ) : ℤ) + (occ.card : ℕ)) * (P : ℤ)) - (U : ℤ))
      = max (U : ℤ) (((K : ℤ) - ((N + 1 : ℕ) : ℤ) +
          (occ.card : ℕ)) * (P : ℤ)) := by
    omega
  have hmain : (plainBound N K R P a φ : ℤ) =
      (((N + 1 : ℕ) : ℤ) - (K : ℤ) - (occ.card : ℕ)) * (P : ℤ) +
        (S : ℤ) + max (U : ℤ) (((K : ℤ) - ((N + 1 : ℕ) : ℤ) +
          (occ.card : ℕ)) * (P : ℤ)) := by
    rw [hpb, hB_int, hU'_int]
    set X : ℤ := (((K : ℤ) - ((N + 1 : ℕ) : ℤ) +
      (occ.card : ℕ)) * (P : ℤ))
    have hX : (K : ℤ) * (P : ℤ) -
        ((U : ℤ) + (((N + 1 : ℕ) : ℤ) - (occ.card : ℕ)) * (P : ℤ)) = X - U := by
      simp only [X]
      ring
    rw [hX]
    calc
      (((N + 1 : ℕ) : ℤ) - (K : ℤ)) * (P : ℤ) - (R : ℤ) +
          ((U : ℤ) + (S : ℤ) + (R : ℤ) - (occ.card : ℕ) * (P : ℤ)) +
          max 0 (X - (U : ℤ))
          = ((((N + 1 : ℕ) : ℤ) - (K : ℤ) - (occ.card : ℕ)) * (P : ℤ) +
              (S : ℤ)) + ((U : ℤ) + max 0 (X - (U : ℤ))) := by ring
      _ = _ := by
        rw [hmaxeq]
  simpa [occ, S, U] using hmain

/-- When the number of occupied slices is at most the empty-slice threshold
`N+1-K`, the exact occupied-slice formula has a nonnegative pool coefficient
and no max term. -/
theorem plainBound_eq_few_occupied_slices {N K : ℕ} (hK : K ≤ N + 1)
    (R P : ℕ) (a : Fin (N + 1) → ℕ) (φ : ℕ → ℕ)
    (hR : R = ∑ s, a s)
    (hPool : R ≤ (N + 1 - K) * P)
    (ht : (occupiedSlices a).card ≤ N + 1 - K) :
    (plainBound N K R P a φ : ℤ) =
      ((((N + 1 - K - (occupiedSlices a).card) * P +
        (∑ s ∈ occupiedSlices a, φ (a s)) +
        (∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s))) : ℕ) : ℤ)) := by
  rw [plainBound_eq_occupied hK R P a φ hR hPool]
  have hcoeff : (((N + 1 : ℕ) : ℤ) - (K : ℤ) -
      ((occupiedSlices a).card : ℕ)) =
      ((N + 1 - K - (occupiedSlices a).card : ℕ) : ℤ) := by omega
  have hmax : max
      ((∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s)) : ℕ) : ℤ)
      (((K : ℤ) - ((N + 1 : ℕ) : ℤ) +
        ((occupiedSlices a).card : ℤ)) * (P : ℤ)) =
      ((∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s)) : ℕ) : ℤ) := by
    apply max_eq_left
    have hKcard : K + (occupiedSlices a).card ≤ N + 1 := by omega
    have harg : (K : ℤ) - ((N + 1 : ℕ) : ℤ) +
        ((occupiedSlices a).card : ℤ) ≤ 0 := by
      have h : (K : ℤ) + ((occupiedSlices a).card : ℤ) ≤
          ((N + 1 : ℕ) : ℤ) := by exact_mod_cast hKcard
      linarith
    have hargprod : ((K : ℤ) - ((N + 1 : ℕ) : ℤ) +
        ((occupiedSlices a).card : ℤ)) * (P : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg harg (by positivity)
    exact le_trans hargprod (Int.natCast_nonneg _)
  rw [hcoeff, hmax]
  push_cast
  ring

/-- When more than `N+1-K` slices are occupied, the negative pool
coefficient is absorbed by the useful-capacity max. This is the exact
many-slice branch, with all subtraction kept in `ℕ` inside the final max. -/
theorem plainBound_eq_many_occupied_slices {N K : ℕ} (hK : K ≤ N + 1)
    (R P : ℕ) (a : Fin (N + 1) → ℕ) (φ : ℕ → ℕ)
    (hR : R = ∑ s, a s)
    (hPool : R ≤ (N + 1 - K) * P)
    (ht : N + 1 - K < (occupiedSlices a).card) :
    (plainBound N K R P a φ : ℤ) =
      (((∑ s ∈ occupiedSlices a, φ (a s)) +
        max 0 ((∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s))) -
          ((occupiedSlices a).card - (N + 1 - K)) * P) : ℕ) : ℤ) := by
  rw [plainBound_eq_occupied hK R P a φ hR hPool]
  have hcoeff : (((N + 1 : ℕ) : ℤ) - (K : ℤ) -
      ((occupiedSlices a).card : ℕ)) =
      -(((occupiedSlices a).card - (N + 1 - K) : ℕ) : ℤ) := by omega
  have hmaxarg : ((K : ℤ) - ((N + 1 : ℕ) : ℤ) +
      ((occupiedSlices a).card : ℤ)) =
      ((occupiedSlices a).card - (N + 1 - K) : ℕ) := by omega
  rw [hcoeff, hmaxarg]
  set U := ∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s))
  set d := (occupiedSlices a).card - (N + 1 - K)
  push_cast
  rw [show (((occupiedSlices a).card - (N + 1 - K) : ℕ) : ℤ) = d by rfl]
  by_cases hUD : U ≤ d * P
  · have hsub : U - d * P = 0 := Nat.sub_eq_zero_of_le hUD
    rw [hsub]
    have hcmp : (U : ℤ) ≤ (d : ℤ) * (P : ℤ) := by exact_mod_cast hUD
    rw [max_eq_right hcmp]
    simp
  · have hle : d * P ≤ U := by omega
    have hsub : ((U - d * P : ℕ) : ℤ) =
        (U : ℤ) - (d : ℤ) * (P : ℤ) := by
      rw [Nat.cast_sub hle]
      simp [Nat.cast_mul]
    rw [hsub]
    have hcmp : max (U : ℤ) ((d : ℤ) * (P : ℤ)) = (U : ℤ) :=
      max_eq_left (by exact_mod_cast hle)
    rw [hcmp]
    simp only [max_eq_right (by omega : (0 : ℤ) ≤
      (U : ℤ) - (d : ℤ) * (P : ℤ))]
    ring


lemma nat_cast_sub_le (x y : ℕ) :
    (x : ℤ) - (y : ℤ) ≤ ((x - y : ℕ) : ℤ) := by
  omega

/-- The occupied-slice expression from `plainBound_eq_occupied` is always a
lower bound in `ℤ`, even when `R > (N+1-K)P` and the natural subtraction in
`plainBound` truncates. -/
theorem plainBound_ge_occupied {N K : ℕ} (hK : K ≤ N + 1) (R P : ℕ)
    (a : Fin (N + 1) → ℕ) (φ : ℕ → ℕ)
    (hR : R = ∑ s, a s) :
    (((N + 1 : ℕ) : ℤ) - (K : ℤ) -
        ((occupiedSlices a).card : ℕ)) * (P : ℤ)
      + ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ)
      + max ((∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s)) : ℕ) : ℤ)
          (((K : ℤ) - ((N + 1 : ℕ) : ℤ) +
            ((occupiedSlices a).card : ℕ)) * (P : ℤ))
      ≤ (plainBound N K R P a φ : ℤ) := by
  let ψ : Fin (N + 1) → ℕ := fun s => if a s = 0 then 0 else φ (a s)
  let occ := occupiedSlices a
  let B : ℕ := ∑ s : Fin (N + 1),
    slice_residual_base (ψ s) P (a s) P
  let U' : ℕ := ∑ s : Fin (N + 1),
    slice_residual_useful (ψ s) P (a s)
      (slice_residual_base (ψ s) P (a s) P)
  let S : ℕ := ∑ s ∈ occ, φ (a s)
  let U : ℕ := ∑ s ∈ occ, max 0 (P - a s - φ (a s))
  have hbase : B = ∑ s ∈ occ, max 0 (φ (a s) + a s - P) := by
    simpa [B, ψ, occ] using sum_base_slices a φ P
  have huse : U' = U + (N + 1 - occ.card) * P := by
    simpa [U', U, ψ, occ] using sum_useful_slices a φ P
  have hrel : B + occ.card * P = U + S + R := by
    have h := sum_base_add_card_mul a φ P
    have hsum : (∑ s ∈ occ, a s) = R := by
      rw [show occ = occupiedSlices a from rfl, sum_occupied_slices_eq_sum]
      exact hR.symm
    rw [hsum] at h
    simpa [hbase, U, S] using h
  have htle : occ.card ≤ N + 1 := by
    have h := Finset.card_le_univ occ
    simpa using h
  have hB_int : (B : ℤ) =
      (U : ℤ) + (S : ℤ) + (R : ℤ) - (occ.card : ℕ) * (P : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hrel
    have h' : ((B : ℕ) : ℤ) + ((occ.card * P : ℕ) : ℤ) =
        (U : ℤ) + (S : ℤ) + (R : ℤ) := by
      simpa using h
    have hcast : ((occ.card * P : ℕ) : ℤ) =
        ((occ.card : ℕ) : ℤ) * (P : ℤ) := by push_cast; rfl
    rw [hcast] at h'
    linarith
  have hU'_int : (U' : ℤ) =
      (U : ℤ) + (((N + 1 : ℕ) : ℤ) - ((occ.card : ℕ) : ℤ)) * (P : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) huse
    have h' : (U' : ℤ) = (U : ℤ) +
        (((N + 1 - occ.card : ℕ) : ℤ)) * (P : ℤ) := by
      simpa using h
    rw [Nat.cast_sub htle] at h'
    exact h'
  have hpb : (((N + 1 : ℕ) : ℤ) - (K : ℤ)) * (P : ℤ) - (R : ℤ) +
        (B : ℤ) + max 0 ((K : ℤ) * (P : ℤ) - (U' : ℤ)) ≤
      (plainBound N K R P a φ : ℤ) := by
    unfold plainBound
    simp only [Nat.cast_add]
    change ((((N + 1 : ℕ) : ℤ) - (K : ℤ)) * (P : ℤ) - (R : ℤ) +
        (B : ℤ) + max 0 ((K : ℤ) * (P : ℤ) - (U' : ℤ))) ≤
      ((((N + 1 - K) * P - R : ℕ) : ℤ) + (B : ℤ) +
        ((max 0 (K * P - U') : ℕ) : ℤ))
    have hfirst : (((N + 1 : ℕ) : ℤ) - (K : ℤ)) * (P : ℤ) - (R : ℤ) ≤
        (((N + 1 - K) * P - R : ℕ) : ℤ) := by
      have hx : (((N + 1 - K : ℕ) : ℤ)) * (P : ℤ) =
          (((N + 1 : ℕ) : ℤ) - (K : ℤ)) * (P : ℤ) := by
        rw [Nat.cast_sub hK]
      rw [← hx]
      exact nat_cast_sub_le ((N + 1 - K) * P) R
    have hlast : max 0 ((K : ℤ) * (P : ℤ) - (U' : ℤ)) =
        ((max 0 (K * P - U') : ℕ) : ℤ) := by
      have := nat_cast_max_zero_sub (K * P) U'
      simpa [Nat.cast_mul] using this.symm
    rw [hlast]
    linarith
  have hmaxeq : (U : ℤ) + max 0
      ((((K : ℤ) - ((N + 1 : ℕ) : ℤ) + (occ.card : ℕ)) * (P : ℤ)) - (U : ℤ))
      = max (U : ℤ) (((K : ℤ) - ((N + 1 : ℕ) : ℤ) +
          (occ.card : ℕ)) * (P : ℤ)) := by
    omega
  have hmain : (((N + 1 : ℕ) : ℤ) - (K : ℤ) - (occ.card : ℕ)) * (P : ℤ) +
        (S : ℤ) + max (U : ℤ) (((K : ℤ) - ((N + 1 : ℕ) : ℤ) +
          (occ.card : ℕ)) * (P : ℤ))
      ≤ (plainBound N K R P a φ : ℤ) := by
    refine le_trans ?_ hpb
    rw [hB_int, hU'_int]
    set X : ℤ := (((K : ℤ) - ((N + 1 : ℕ) : ℤ) +
      (occ.card : ℕ)) * (P : ℤ))
    have hX : (K : ℤ) * (P : ℤ) -
        ((U : ℤ) + (((N + 1 : ℕ) : ℤ) - (occ.card : ℕ)) * (P : ℤ)) = X - U := by
      simp only [X]
      ring
    rw [hX]
    have hmaxeq' := hmaxeq
    calc
      (((N + 1 : ℕ) : ℤ) - (K : ℤ) - (occ.card : ℕ)) * (P : ℤ) +
            (S : ℤ) + max (U : ℤ) X
          ≤ (((N + 1 : ℕ) : ℤ) - (K : ℤ)) * (P : ℤ) - (R : ℤ) +
              ((U : ℤ) + (S : ℤ) + (R : ℤ) -
                (occ.card : ℕ) * (P : ℤ)) +
              max 0 (X - (U : ℤ)) := by
            rw [← hmaxeq]
            ring_nf
            exact le_rfl
      _ = _ := by ring
  simpa [occ, S, U] using hmain

lemma sum_ite_indicator {m : ℕ} (a : Fin m → ℕ) (q δ : ℕ) :
    (∑ s : Fin m, if a s = q then δ else 0) = sliceCount a q * δ := by
  rw [sliceCount, ← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  simp [mul_comm]

lemma sum_phi_envelope {m : ℕ} (a : Fin m → ℕ) (φ : ℕ → ℕ)
    {α β δ1 δ2 : ℕ}
    (hφ : ∀ q, 0 < q →
      α * q + β + (if q = 1 then δ1 else if q = 2 then δ2 else 0) ≤ φ q) :
    α * (∑ s, a s) + β * (occupiedSlices a).card +
        δ1 * sliceCount a 1 + δ2 * sliceCount a 2
      ≤ ∑ s ∈ occupiedSlices a, φ (a s) := by
  have hsum_occ :
      (∑ s ∈ occupiedSlices a,
          (α * a s + β +
            (if a s = 1 then δ1 else if a s = 2 then δ2 else 0)))
        ≤ ∑ s ∈ occupiedSlices a, φ (a s) := by
    apply Finset.sum_le_sum
    intro s hs
    have hne : a s ≠ 0 := mem_occupiedSlices.mp hs
    exact hφ (a s) (Nat.pos_of_ne_zero hne)
  have hsplit :
      (∑ s ∈ occupiedSlices a,
          (α * a s + β +
            (if a s = 1 then δ1 else if a s = 2 then δ2 else 0)))
        = α * (∑ s, a s) + β * (occupiedSlices a).card +
            δ1 * sliceCount a 1 + δ2 * sliceCount a 2 := by
    have halpha : (∑ s ∈ occupiedSlices a, α * a s) =
        α * (∑ s, a s) := by
      rw [← Finset.mul_sum, sum_occupied_slices_eq_sum a]
    have hbeta : (∑ s ∈ occupiedSlices a, β) =
        β * (occupiedSlices a).card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp [mul_comm]
    have hind :
        (∑ s ∈ occupiedSlices a,
            (if a s = 1 then δ1 else if a s = 2 then δ2 else 0))
          = δ1 * sliceCount a 1 + δ2 * sliceCount a 2 := by
      have houtside :
          (∑ s ∈ univ.filter (fun s : Fin m => a s = 0),
              (if a s = 1 then δ1 else if a s = 2 then δ2 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro s hs
        have hz : a s = 0 := (Finset.mem_filter.mp hs).2
        simp [hz]
      have htot :
          (∑ s : Fin m,
              (if a s = 1 then δ1 else if a s = 2 then δ2 else 0))
            = (∑ s ∈ occupiedSlices a,
                (if a s = 1 then δ1 else if a s = 2 then δ2 else 0)) := by
        rw [sum_univ_eq_occupied_add_empty a]
        rw [houtside, add_zero]
      rw [← htot]
      have hpoint : ∀ s : Fin m,
          (if a s = 1 then δ1 else if a s = 2 then δ2 else 0)
            = (if a s = 1 then δ1 else 0) +
              (if a s = 2 then δ2 else 0) := by
        intro s
        by_cases h1 : a s = 1
        · simp [h1]
        · by_cases h2 : a s = 2
          · simp [h2]
          · simp [h1, h2]
      simp_rw [hpoint]
      rw [Finset.sum_add_distrib]
      rw [sum_ite_indicator a 1 δ1, sum_ite_indicator a 2 δ2]
      ring
    calc
      (∑ s ∈ occupiedSlices a,
          (α * a s + β +
            (if a s = 1 then δ1 else if a s = 2 then δ2 else 0)))
          = (∑ s ∈ occupiedSlices a, α * a s) +
              (∑ s ∈ occupiedSlices a, β) +
              (∑ s ∈ occupiedSlices a,
                (if a s = 1 then δ1 else if a s = 2 then δ2 else 0)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = α * (∑ s, a s) + β * (occupiedSlices a).card +
            δ1 * sliceCount a 1 + δ2 * sliceCount a 2 := by
            rw [halpha, hbeta, hind]
            omega
  rw [← hsplit]
  exact hsum_occ


/-- General analytic child-envelope theorem.

If the child profile dominates a linear baseline `α*q+β` on positive slice
sizes, with possible extra bonuses `δ1, δ2` at sizes `1` and `2`, then
`plainBound` dominates the resulting closed-form expression.  The proof uses
only the occupied-slice identity and a pointwise sum inequality; no partition
or pool is enumerated. -/
theorem envelope_le_plainBound {N K : ℕ} (hK : K ≤ N + 1)
    (R P : ℕ) (a : Fin (N + 1) → ℕ) (φ : ℕ → ℕ)
    {α β δ1 δ2 : ℕ}
    (hR : R = ∑ s, a s)
    (hφ : ∀ q, 0 < q →
      α * q + β + (if q = 1 then δ1 else if q = 2 then δ2 else 0) ≤ φ q) :
    ((α * R + β * (occupiedSlices a).card +
        δ1 * sliceCount a 1 + δ2 * sliceCount a 2 : ℕ) : ℤ)
      ≤ (plainBound N K R P a φ : ℤ) := by
  have hocc := plainBound_ge_occupied (N := N) (K := K) hK R P a φ hR
  have hsum := sum_phi_envelope a φ hφ
  rw [← hR] at hsum
  have hsumInt : ((α * R + β * (occupiedSlices a).card +
        δ1 * sliceCount a 1 + δ2 * sliceCount a 2 : ℕ) : ℤ)
      ≤ ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ) := by
    exact_mod_cast hsum
  let Y : ℤ := (((N + 1 : ℕ) : ℤ) - (K : ℤ) -
    ((occupiedSlices a).card : ℕ)) * (P : ℤ)
  let X : ℤ := (((K : ℤ) - ((N + 1 : ℕ) : ℤ) +
    ((occupiedSlices a).card : ℕ)) * (P : ℤ))
  have hzero : (0 : ℤ) ≤ Y + max
      ((∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s)) : ℕ) : ℤ) X := by
    have hmax : X ≤ max
        ((∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s)) : ℕ) : ℤ) X :=
      le_max_right _ _
    have hYX : Y + X = 0 := by
      simp only [Y, X]
      ring
    linarith
  have hocc' : Y + ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ) +
      max ((∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s)) : ℕ) : ℤ) X
      ≤ (plainBound N K R P a φ : ℤ) := by
    simpa [Y, X] using hocc
  linarith

/-- Pool-shifted form of the analytic child-envelope theorem: when there are
at least `K` empty slices, the plain recursion gains the extra term
`(N+1-K-t)P` for the empty slices. -/
theorem envelope_pool_le_plainBound {N K : ℕ} (hK : K ≤ N + 1)
    (R P : ℕ) (a : Fin (N + 1) → ℕ) (φ : ℕ → ℕ)
    {α β δ1 δ2 : ℕ}
    (hR : R = ∑ s, a s)
    (hKt : K + (occupiedSlices a).card ≤ N + 1)
    (hφ : ∀ q, 0 < q →
      α * q + β + (if q = 1 then δ1 else if q = 2 then δ2 else 0) ≤ φ q) :
    ((((N + 1 - K - (occupiedSlices a).card) * P) +
        (α * R + β * (occupiedSlices a).card +
          δ1 * sliceCount a 1 + δ2 * sliceCount a 2) : ℕ) : ℤ)
      ≤ (plainBound N K R P a φ : ℤ) := by
  have hbase := envelope_le_plainBound hK R P a φ hR hφ
  have hocc := plainBound_ge_occupied (N := N) (K := K) hK R P a φ hR
  have hsum := sum_phi_envelope a φ hφ
  rw [← hR] at hsum
  have hsumInt : ((α * R + β * (occupiedSlices a).card +
        δ1 * sliceCount a 1 + δ2 * sliceCount a 2 : ℕ) : ℤ)
      ≤ ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ) := by
    exact_mod_cast hsum
  let t : ℕ := (occupiedSlices a).card
  let L : ℕ := α * R + β * (occupiedSlices a).card +
    δ1 * sliceCount a 1 + δ2 * sliceCount a 2
  have htle : t ≤ N + 1 - K := by omega
  have hcast : (((N + 1 - K - t) * P : ℕ) : ℤ) =
      (((N + 1 : ℕ) : ℤ) - (K : ℤ) - (t : ℕ)) * (P : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub htle, Nat.cast_sub hK]
  have hL : (L : ℤ) ≤ ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ) := by
    simpa [L] using hsumInt
  have hmax0 : (0 : ℤ) ≤ max ((∑ s ∈ occupiedSlices a,
        max 0 (P - a s - φ (a s)) : ℕ) : ℤ)
      (((K : ℤ) - ((N + 1 : ℕ) : ℤ) + (t : ℕ)) * (P : ℤ)) := by
    exact le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hocc' : (((N + 1 : ℕ) : ℤ) - (K : ℤ) - (t : ℕ)) * (P : ℤ) +
      ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ) +
      max ((∑ s ∈ occupiedSlices a,
          max 0 (P - a s - φ (a s)) : ℕ) : ℤ)
        (((K : ℤ) - ((N + 1 : ℕ) : ℤ) + (t : ℕ)) * (P : ℤ))
      ≤ (plainBound N K R P a φ : ℤ) := by
    have ht : t = (occupiedSlices a).card := rfl
    simpa [t] using hocc
  have hgoal : ((((N + 1 - K - t) * P) + L : ℕ) : ℤ) =
      (((N + 1 - K - t) * P : ℕ) : ℤ) + (L : ℤ) := by push_cast; rfl
  rw [hgoal, hcast]
  linarith


lemma sum_phi_envelope_deficit {m : ℕ} (a : Fin m → ℕ) (φ : ℕ → ℕ)
    {α β δ1 δ2 : ℕ}
    (hφ : ∀ q, 0 < q →
      ((α * q + β : ℕ) : ℤ) -
          (if q = 1 then (δ1 : ℤ) else if q = 2 then (δ2 : ℤ) else 0)
        ≤ (φ q : ℤ)) :
    ((α * (∑ s, a s) + β * (occupiedSlices a).card : ℕ) : ℤ)
        - (δ1 : ℤ) * (sliceCount a 1 : ℤ)
        - (δ2 : ℤ) * (sliceCount a 2 : ℤ)
      ≤ ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ) := by
  have hsum_occ :
      (∑ s ∈ occupiedSlices a,
          (((α * a s + β : ℕ) : ℤ) -
            (if a s = 1 then (δ1 : ℤ) else if a s = 2 then (δ2 : ℤ) else 0)))
        ≤ ∑ s ∈ occupiedSlices a, (φ (a s) : ℤ) := by
    apply Finset.sum_le_sum
    intro s hs
    have hne : a s ≠ 0 := mem_occupiedSlices.mp hs
    exact hφ (a s) (Nat.pos_of_ne_zero hne)
  have hsplit :
      (∑ s ∈ occupiedSlices a,
          (((α * a s + β : ℕ) : ℤ) -
            (if a s = 1 then (δ1 : ℤ) else if a s = 2 then (δ2 : ℤ) else 0)))
        = ((α * (∑ s, a s) + β * (occupiedSlices a).card : ℕ) : ℤ)
            - (δ1 : ℤ) * (sliceCount a 1 : ℤ)
            - (δ2 : ℤ) * (sliceCount a 2 : ℤ) := by
    have hnat :
        (∑ s ∈ occupiedSlices a, (α * a s + β : ℕ))
          = α * (∑ s, a s) + β * (occupiedSlices a).card := by
      have halpha : (∑ s ∈ occupiedSlices a, α * a s) =
          α * (∑ s, a s) := by
        rw [← Finset.mul_sum, sum_occupied_slices_eq_sum a]
      have hbeta : (∑ s ∈ occupiedSlices a, β) =
          β * (occupiedSlices a).card := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [mul_comm]
      calc
        (∑ s ∈ occupiedSlices a, (α * a s + β : ℕ))
            = (∑ s ∈ occupiedSlices a, α * a s) +
                (∑ s ∈ occupiedSlices a, β) := by
              rw [Finset.sum_add_distrib]
        _ = _ := by rw [halpha, hbeta]
    have hind :
        (∑ s ∈ occupiedSlices a,
            (if a s = 1 then (δ1 : ℤ) else if a s = 2 then (δ2 : ℤ) else 0))
          = (δ1 : ℤ) * (sliceCount a 1 : ℤ) +
            (δ2 : ℤ) * (sliceCount a 2 : ℤ) := by
      have houtside :
          (∑ s ∈ univ.filter (fun s : Fin m => a s = 0),
              (if a s = 1 then (δ1 : ℤ) else
                if a s = 2 then (δ2 : ℤ) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro s hs
        have hz : a s = 0 := (Finset.mem_filter.mp hs).2
        simp [hz]
      have htot :
          (∑ s : Fin m,
              (if a s = 1 then (δ1 : ℤ) else
                if a s = 2 then (δ2 : ℤ) else 0))
            = (∑ s ∈ occupiedSlices a,
                (if a s = 1 then (δ1 : ℤ) else
                  if a s = 2 then (δ2 : ℤ) else 0)) := by
        rw [sum_univ_eq_occupied_add_empty a]
        rw [houtside, add_zero]
      rw [← htot]
      have hpoint : ∀ s : Fin m,
          (if a s = 1 then (δ1 : ℤ) else if a s = 2 then (δ2 : ℤ) else 0)
            = (if a s = 1 then (δ1 : ℤ) else 0) +
              (if a s = 2 then (δ2 : ℤ) else 0) := by
        intro s
        by_cases h1 : a s = 1
        · simp [h1]
        · by_cases h2 : a s = 2
          · simp [h2]
          · simp [h1, h2]
      simp_rw [hpoint]
      rw [Finset.sum_add_distrib]
      have h1sum :
          (∑ s : Fin m, if a s = 1 then (δ1 : ℤ) else 0)
            = (δ1 : ℤ) * (sliceCount a 1 : ℤ) := by
        rw [sliceCount, ← Finset.sum_filter]
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [mul_comm]
      have h2sum :
          (∑ s : Fin m, if a s = 2 then (δ2 : ℤ) else 0)
            = (δ2 : ℤ) * (sliceCount a 2 : ℤ) := by
        rw [sliceCount, ← Finset.sum_filter]
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [mul_comm]
      rw [h1sum, h2sum]
    calc
      (∑ s ∈ occupiedSlices a,
          (((α * a s + β : ℕ) : ℤ) -
            (if a s = 1 then (δ1 : ℤ) else if a s = 2 then (δ2 : ℤ) else 0)))
          = (∑ s ∈ occupiedSlices a, ((α * a s + β : ℕ) : ℤ)) -
              (∑ s ∈ occupiedSlices a,
                (if a s = 1 then (δ1 : ℤ) else
                  if a s = 2 then (δ2 : ℤ) else 0)) := by
            rw [Finset.sum_sub_distrib]
      _ = ((α * (∑ s, a s) + β * (occupiedSlices a).card : ℕ) : ℤ) -
              ((δ1 : ℤ) * (sliceCount a 1 : ℤ) +
                (δ2 : ℤ) * (sliceCount a 2 : ℤ)) := by
            rw [← hnat, hind]
            push_cast
            rfl
      _ = _ := by ring
  have hcast :
      (∑ s ∈ occupiedSlices a, (φ (a s) : ℤ))
        = ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [hcast] at hsum_occ
  rw [← hsplit]
  exact hsum_occ

/-- Analytic envelope theorem with small-slice deficits (for piecewise-linear
lower envelopes that exceed the linear baseline on large slices but fall
slightly below it at sizes `1` and `2`). -/
theorem envelope_deficit_le_plainBound {N K : ℕ} (hK : K ≤ N + 1)
    (R P : ℕ) (a : Fin (N + 1) → ℕ) (φ : ℕ → ℕ)
    {α β δ1 δ2 : ℕ}
    (hR : R = ∑ s, a s)
    (hφ : ∀ q, 0 < q →
      ((α * q + β : ℕ) : ℤ) -
          (if q = 1 then (δ1 : ℤ) else if q = 2 then (δ2 : ℤ) else 0)
        ≤ (φ q : ℤ)) :
    ((α * R + β * (occupiedSlices a).card : ℕ) : ℤ)
        - (δ1 : ℤ) * (sliceCount a 1 : ℤ)
        - (δ2 : ℤ) * (sliceCount a 2 : ℤ)
      ≤ (plainBound N K R P a φ : ℤ) := by
  have hocc := plainBound_ge_occupied (N := N) (K := K) hK R P a φ hR
  have hsum := sum_phi_envelope_deficit a φ hφ
  rw [← hR] at hsum
  let Y : ℤ := (((N + 1 : ℕ) : ℤ) - (K : ℤ) -
    ((occupiedSlices a).card : ℕ)) * (P : ℤ)
  let X : ℤ := (((K : ℤ) - ((N + 1 : ℕ) : ℤ) +
    ((occupiedSlices a).card : ℕ)) * (P : ℤ))
  have hmax0 : (0 : ℤ) ≤ max
      ((∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s)) : ℕ) : ℤ) X :=
    le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hzero : (0 : ℤ) ≤ Y + max
      ((∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s)) : ℕ) : ℤ) X := by
    have hmax : X ≤ max
        ((∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s)) : ℕ) : ℤ) X :=
      le_max_right _ _
    have hYX : Y + X = 0 := by
      simp only [Y, X]
      ring
    linarith
  have hocc' : Y + ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ) +
      max ((∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s)) : ℕ) : ℤ) X
      ≤ (plainBound N K R P a φ : ℤ) := by
    simpa [Y, X] using hocc
  linarith

/-- Combine the occupied-slice lower bound with a lower bound on the useful
absorption term.  This is the form used when some slice sizes have explicit
absorption estimates. -/
theorem plainBound_lower_of_envelope_and_absorption {N K : ℕ} (hK : K ≤ N + 1)
    (R P : ℕ) (a : Fin (N + 1) → ℕ) (φ : ℕ → ℕ)
    (hR : R = ∑ s, a s)
    (L Ulb : ℤ)
    (hL : L ≤ ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ))
    (hUlb : Ulb ≤
      ((∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s)) : ℕ) : ℤ)) :
    (((N + 1 : ℕ) : ℤ) - (K : ℤ) -
        ((occupiedSlices a).card : ℕ)) * (P : ℤ)
      + L + max Ulb (((K : ℤ) - ((N + 1 : ℕ) : ℤ) +
        ((occupiedSlices a).card : ℕ)) * (P : ℤ))
      ≤ (plainBound N K R P a φ : ℤ) := by
  have hocc := plainBound_ge_occupied (N := N) (K := K) hK R P a φ hR
  have hmax : max Ulb (((K : ℤ) - ((N + 1 : ℕ) : ℤ) +
      ((occupiedSlices a).card : ℕ)) * (P : ℤ))
      ≤ max ((∑ s ∈ occupiedSlices a,
          max 0 (P - a s - φ (a s)) : ℕ) : ℤ)
        (((K : ℤ) - ((N + 1 : ℕ) : ℤ) +
          ((occupiedSlices a).card : ℕ)) * (P : ℤ)) := by
    exact max_le (le_trans hUlb (le_max_left _ _)) (le_max_right _ _)
  linarith


/-- Monotone two-branch form of `plainBound_ge_occupied`: merging `S` and `U`
via `φ q + (P - q - φ q) = max (φ q) (P - q)` eliminates any upper-bound
requirement on `φ`. -/
theorem plainBound_ge_max_occupied_and_pool {N K : ℕ} (hK : K ≤ N + 1)
    (R P : ℕ) (a : Fin (N + 1) → ℕ) (φ : ℕ → ℕ)
    (hR : R = ∑ s, a s) :
    max ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ)
        ((((N + 1 : ℕ) : ℤ) - (K : ℤ) - ((occupiedSlices a).card : ℕ)) * (P : ℤ) +
          ((∑ s ∈ occupiedSlices a, max (φ (a s)) (P - a s) : ℕ) : ℤ))
      ≤ (plainBound N K R P a φ : ℤ) := by
  have hocc := plainBound_ge_occupied (N := N) (K := K) hK R P a φ hR
  have hmerge :
      (∑ s ∈ occupiedSlices a, φ (a s)) +
        (∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s))) =
      ∑ s ∈ occupiedSlices a, max (φ (a s)) (P - a s) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    omega
  have hmergeZ :
      ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ) +
        ((∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s)) : ℕ) : ℤ) =
      ((∑ s ∈ occupiedSlices a, max (φ (a s)) (P - a s) : ℕ) : ℤ) := by
    exact_mod_cast hmerge
  have hleft : ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ) ≤
      (plainBound N K R P a φ : ℤ) := by
    have hrm := le_max_right
      ((∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s)) : ℕ) : ℤ)
      (((K : ℤ) - ((N + 1 : ℕ) : ℤ) + ((occupiedSlices a).card : ℕ)) * (P : ℤ))
    linarith
  have hright :
      (((N + 1 : ℕ) : ℤ) - (K : ℤ) - ((occupiedSlices a).card : ℕ)) * (P : ℤ) +
        ((∑ s ∈ occupiedSlices a, max (φ (a s)) (P - a s) : ℕ) : ℤ) ≤
      (plainBound N K R P a φ : ℤ) := by
    have hlm := le_max_left
      ((∑ s ∈ occupiedSlices a, max 0 (P - a s - φ (a s)) : ℕ) : ℤ)
      (((K : ℤ) - ((N + 1 : ℕ) : ℤ) + ((occupiedSlices a).card : ℕ)) * (P : ℤ))
    linarith
  exact max_le hleft hright

/-- Pure arithmetic core for the `A(9,4)` piecewise envelope:
holds for all `R ≥ 27` and all `P : ℕ` (no `P ≥ 5`, `P ≤ 31`, or `R ≤ 38` cap). -/
lemma a94_envelope_arith (R P c1 c2 c3 X : ℕ)
    (hR : 27 ≤ R) (hsum : R = c1 + 2 * c2 + X)
    (ht : c1 + c2 + c3 ≤ 9) (hX22 : X ≤ 22 * c3) (hXP : X ≤ P * c3) :
    (157 : ℤ) ≤ max
      ((15 * c1 + 24 * c2 + 2 * X + 26 * c3 : ℕ) : ℤ)
      (((6 : ℤ) - ((c1 + c2 + c3 : ℕ) : ℤ)) * (P : ℤ) +
        ((15 * c1 + 24 * c2 + 2 * X + 26 * c3 : ℕ) : ℤ) +
        (c1 : ℤ) * max 0 ((P : ℤ) - 16)) := by
  by_cases hc3 : 4 ≤ c3
  · exact le_trans (by omega) (le_max_left _ _)
  · interval_cases c3
    · omega
    · by_cases ht' : 6 ≤ c1 + c2
      · exact le_trans (by omega) (le_max_left _ _)
      · have hc1 : c1 ≤ 5 := by omega
        have hc2 : c2 ≤ 5 := by omega
        interval_cases c1 <;> interval_cases c2 <;> omega
    · by_cases ht' : 4 ≤ c1 + c2
      · exact le_trans (by omega) (le_max_left _ _)
      · have hc1 : c1 ≤ 3 := by omega
        have hc2 : c2 ≤ 3 := by omega
        interval_cases c1 <;> interval_cases c2 <;> omega
    · by_cases ht' : 2 ≤ c1 + c2
      · exact le_trans (by omega) (le_max_left _ _)
      · have hc1 : c1 ≤ 1 := by omega
        have hc2 : c2 ≤ 1 := by omega
        interval_cases c1 <;> interval_cases c2 <;> omega


lemma sum_indicator_one {m : ℕ} (p : Fin m → Prop) [DecidablePred p] :
    (∑ s : Fin m, if p s then (1 : ℕ) else 0) =
      (univ.filter p).card := by
  rw [← Finset.sum_filter]
  simp

lemma sum_indicator_const {m : ℕ} (p : Fin m → Prop) [DecidablePred p] (δ : ℕ) :
    (∑ s : Fin m, if p s then δ else 0) =
      δ * (univ.filter p).card := by
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  exact Nat.mul_comm _ _

lemma card_occupied_eq_counts {m : ℕ} (a : Fin m → ℕ) :
    (occupiedSlices a).card =
      sliceCount a 1 + sliceCount a 2 +
        (univ.filter (fun s : Fin m => 3 ≤ a s)).card := by
  have hcard := sum_indicator_one (m := m) (fun s : Fin m => a s ≠ 0)
  have hocc : (univ.filter (fun s : Fin m => a s ≠ 0)) = occupiedSlices a := rfl
  rw [hocc] at hcard
  have hpoint : ∀ s : Fin m,
      (if a s ≠ 0 then (1 : ℕ) else 0) =
        (if a s = 1 then 1 else 0) + (if a s = 2 then 1 else 0) +
          (if 3 ≤ a s then 1 else 0) := by
    intro s
    by_cases h0 : a s = 0
    · simp [h0]
    · by_cases h1 : a s = 1
      · simp [h1]
      · by_cases h2 : a s = 2
        · simp [h2]
        · have h3 : 3 ≤ a s := by omega
          simp [h0, h1, h2, h3]
  calc
    (occupiedSlices a).card
        = (∑ s : Fin m, if a s ≠ 0 then (1 : ℕ) else 0) := hcard.symm
    _ = ∑ s : Fin m, ((if a s = 1 then 1 else 0) +
          (if a s = 2 then 1 else 0) + (if 3 ≤ a s then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro s _
          exact hpoint s
    _ = sliceCount a 1 + sliceCount a 2 +
          (univ.filter (fun s : Fin m => 3 ≤ a s)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            sum_indicator_one, sum_indicator_one, sum_indicator_one]
          rfl

lemma sum_eq_counts {m : ℕ} (a : Fin m → ℕ) :
    (∑ s : Fin m, a s) =
      sliceCount a 1 + 2 * sliceCount a 2 +
        ∑ s ∈ univ.filter (fun s : Fin m => 3 ≤ a s), a s := by
  have hpoint : ∀ s : Fin m,
      a s = (if a s = 1 then 1 else 0) +
        (if a s = 2 then 2 else 0) +
        (if 3 ≤ a s then a s else 0) := by
    intro s
    by_cases h0 : a s = 0
    · simp [h0]
    · by_cases h1 : a s = 1
      · simp [h1]
      · by_cases h2 : a s = 2
        · simp [h2]
        · have h3 : 3 ≤ a s := by omega
          simp [h1, h2, h3]
  calc
    (∑ s : Fin m, a s)
        = ∑ s : Fin m, ((if a s = 1 then 1 else 0) +
            (if a s = 2 then 2 else 0) +
            (if 3 ≤ a s then a s else 0)) := by
          apply Finset.sum_congr rfl
          intro s _
          exact hpoint s
    _ = (∑ s : Fin m, (if a s = 1 then (1 : ℕ) else 0)) +
          (∑ s : Fin m, (if a s = 2 then (2 : ℕ) else 0)) +
          (∑ s : Fin m, (if 3 ≤ a s then a s else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = sliceCount a 1 + 2 * sliceCount a 2 +
          ∑ s ∈ univ.filter (fun s : Fin m => 3 ≤ a s), a s := by
          have h1 : (∑ s : Fin m, (if a s = 1 then (1 : ℕ) else 0)) =
              sliceCount a 1 := by
            rw [sum_indicator_one]
            rfl
          have h2 : (∑ s : Fin m, (if a s = 2 then (2 : ℕ) else 0)) =
              2 * sliceCount a 2 := by
            rw [sum_indicator_const (fun s : Fin m => a s = 2) 2]
            rfl
          have h3 : (∑ s : Fin m, (if 3 ≤ a s then a s else 0)) =
              ∑ s ∈ univ.filter (fun s : Fin m => 3 ≤ a s), a s := by
            rw [Finset.sum_filter]
          rw [h1, h2, h3]

lemma sum_big_le_mul_card {m : ℕ} (a : Fin m → ℕ) (bound : ℕ)
    (h : ∀ s : Fin m, 3 ≤ a s → a s ≤ bound) :
    (∑ s ∈ univ.filter (fun s : Fin m => 3 ≤ a s), a s) ≤
      bound * (univ.filter (fun s : Fin m => 3 ≤ a s)).card := by
  calc
    (∑ s ∈ univ.filter (fun s : Fin m => 3 ≤ a s), a s)
        ≤ ∑ _s ∈ univ.filter (fun s : Fin m => 3 ≤ a s), bound := by
          apply Finset.sum_le_sum
          intro s hs
          exact h s (Finset.mem_filter.mp hs).2
    _ = bound * (univ.filter (fun s : Fin m => 3 ≤ a s)).card := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact Nat.mul_comm _ _

lemma a94_env_sum_eq {m : ℕ} (a : Fin m → ℕ) :
    (∑ s : Fin m,
      ((if a s = 1 then 15 else 0) + (if a s = 2 then 24 else 0) +
        (if 3 ≤ a s then 2 * a s + 26 else 0))) =
    15 * sliceCount a 1 + 24 * sliceCount a 2 +
      2 * (∑ s ∈ univ.filter (fun s : Fin m => 3 ≤ a s), a s) +
        26 * (univ.filter (fun s : Fin m => 3 ≤ a s)).card := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : (∑ s : Fin m, (if a s = 1 then 15 else 0)) =
      15 * sliceCount a 1 := by
    rw [sum_indicator_const (fun s : Fin m => a s = 1) 15]
    rfl
  have h2 : (∑ s : Fin m, (if a s = 2 then 24 else 0)) =
      24 * sliceCount a 2 := by
    rw [sum_indicator_const (fun s : Fin m => a s = 2) 24]
    rfl
  have h3 : (∑ s : Fin m, (if 3 ≤ a s then 2 * a s + 26 else 0)) =
      2 * (∑ s ∈ univ.filter (fun s : Fin m => 3 ≤ a s), a s) +
        26 * (univ.filter (fun s : Fin m => 3 ≤ a s)).card := by
    have hp : ∀ s : Fin m,
        (if 3 ≤ a s then 2 * a s + 26 else 0) =
          (if 3 ≤ a s then 2 * a s else 0) +
            (if 3 ≤ a s then 26 else 0) := by
      intro s
      by_cases h : 3 ≤ a s <;> simp [h]
    calc
      (∑ s : Fin m, (if 3 ≤ a s then 2 * a s + 26 else 0))
          = ∑ s : Fin m, ((if 3 ≤ a s then 2 * a s else 0) +
              (if 3 ≤ a s then 26 else 0)) := by
            apply Finset.sum_congr rfl
            intro s _
            exact hp s
      _ = (∑ s : Fin m, (if 3 ≤ a s then 2 * a s else 0)) +
            (∑ s : Fin m, (if 3 ≤ a s then 26 else 0)) := by
            rw [Finset.sum_add_distrib]
      _ = 2 * (∑ s ∈ univ.filter (fun s : Fin m => 3 ≤ a s), a s) +
            26 * (univ.filter (fun s : Fin m => 3 ≤ a s)).card := by
            have ha : (∑ s : Fin m, (if 3 ≤ a s then 2 * a s else 0)) =
                2 * (∑ s ∈ univ.filter (fun s : Fin m => 3 ≤ a s), a s) := by
              have hpt : ∀ s : Fin m,
                  (if 3 ≤ a s then 2 * a s else 0) =
                    2 * (if 3 ≤ a s then a s else 0) := by
                intro s
                by_cases h : 3 ≤ a s <;> simp [h]
              calc
                (∑ s : Fin m, (if 3 ≤ a s then 2 * a s else 0))
                    = ∑ s : Fin m, 2 * (if 3 ≤ a s then a s else 0) := by
                      apply Finset.sum_congr rfl
                      intro s _
                      exact hpt s
                _ = 2 * (∑ s : Fin m, if 3 ≤ a s then a s else 0) := by
                      rw [Finset.mul_sum]
                _ = 2 * (∑ s ∈ univ.filter (fun s : Fin m => 3 ≤ a s), a s) := by
                      rw [Finset.sum_filter]
            have hb : (∑ s : Fin m, (if 3 ≤ a s then 26 else 0)) =
                26 * (univ.filter (fun s : Fin m => 3 ≤ a s)).card := by
              exact sum_indicator_const (fun s : Fin m => 3 ≤ a s) 26
            rw [ha, hb]
  rw [h1, h2, h3]
  ring


lemma a94_one_slice_abs_bound (φ : ℕ → ℕ) (P : ℕ) (hφ1 : 15 ≤ φ 1) :
    15 + max 0 (P - 16) ≤ max (φ 1) (P - 1) := by
  by_cases hP : P ≤ 16
  · have hz : max 0 (P - 16) = 0 := by omega
    rw [hz]
    exact le_trans hφ1 (le_max_left _ _)
  · have hP16 : 16 ≤ P := by omega
    have hpe : P - 1 = (P - 16) + 15 := by omega
    have hm : max 0 (P - 16) = P - 16 := by omega
    rw [hpe, hm, Nat.add_comm 15 (P - 16)]
    exact le_max_right _ _

theorem plainBound_8_3_ge_157 (R P : ℕ) (a : Fin 9 → ℕ) (φ : ℕ → ℕ)
    (hR : R = ∑ s, a s) (hR27 : 27 ≤ R)
    (hcap22 : ∀ s, a s ≤ 22) (hcapP : ∀ s, a s ≤ P)
    (hφ1 : 15 ≤ φ 1) (hφ2 : 24 ≤ φ 2)
    (hφ3 : ∀ q, 3 ≤ q → q ≤ 22 → 2 * q + 26 ≤ φ q) :
    (157 : ℤ) ≤ (plainBound 8 3 R P a φ : ℤ) := by
  let c1 := sliceCount a 1
  let c2 := sliceCount a 2
  let big := univ.filter (fun s : Fin 9 => 3 ≤ a s)
  let c3 := big.card
  let X := ∑ s ∈ big, a s
  have hcount : (occupiedSlices a).card = c1 + c2 + c3 :=
    card_occupied_eq_counts (m := 9) a
  have hsumR : R = c1 + 2 * c2 + X := by
    rw [hR, sum_eq_counts (m := 9) a]
  have ht : c1 + c2 + c3 ≤ 9 := by
    rw [← hcount]
    have := Finset.card_le_univ (occupiedSlices a)
    simpa using this
  have hX22 : X ≤ 22 * c3 := by
    simpa [X, big, c3] using
      sum_big_le_mul_card (m := 9) a 22 (fun s _ => hcap22 s)
  have hXP : X ≤ P * c3 := by
    simpa [X, big, c3] using
      sum_big_le_mul_card (m := 9) a P (fun s _ => hcapP s)
  have harith := a94_envelope_arith R P c1 c2 c3 X hR27 hsumR ht hX22 hXP
  have hEeq : (∑ s : Fin 9,
      ((if a s = 1 then 15 else 0) + (if a s = 2 then 24 else 0) +
        (if 3 ≤ a s then 2 * a s + 26 else 0))) =
      15 * c1 + 24 * c2 + 2 * X + 26 * c3 := by
    rw [a94_env_sum_eq (m := 9) a]
  have hphi_occ :
      ((15 * c1 + 24 * c2 + 2 * X + 26 * c3 : ℕ) : ℤ) ≤
        ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ) := by
    have hsum_occ :
        (∑ s ∈ occupiedSlices a, φ (a s)) =
          ∑ s : Fin 9, if a s ≠ 0 then φ (a s) else 0 := by
      rw [occupiedSlices, Finset.sum_filter]
    have hlow : (∑ s : Fin 9,
        ((if a s = 1 then 15 else 0) + (if a s = 2 then 24 else 0) +
          (if 3 ≤ a s then 2 * a s + 26 else 0))) ≤
        ∑ s : Fin 9, if a s ≠ 0 then φ (a s) else 0 := by
      apply Finset.sum_le_sum
      intro s _
      by_cases h0 : a s = 0
      · simp [h0]
      · by_cases h1 : a s = 1
        · have h := hφ1
          simp [h1] at h ⊢
          omega
        · by_cases h2 : a s = 2
          · have h := hφ2
            simp [h2] at h ⊢
            omega
          · have hge3 : 3 ≤ a s := by omega
            have hle22 : a s ≤ 22 := hcap22 s
            have h := hφ3 (a s) hge3 hle22
            simp [h0, h1, h2, hge3]
            omega
    calc
      ((15 * c1 + 24 * c2 + 2 * X + 26 * c3 : ℕ) : ℤ)
          = ((∑ s : Fin 9,
              ((if a s = 1 then 15 else 0) + (if a s = 2 then 24 else 0) +
                (if 3 ≤ a s then 2 * a s + 26 else 0))) : ℕ) := by rw [hEeq]
      _ ≤ ((∑ s : Fin 9, if a s ≠ 0 then φ (a s) else 0) : ℕ) := by
            exact_mod_cast hlow
      _ = (∑ s ∈ occupiedSlices a, φ (a s)) := by rw [hsum_occ]
  have hmax_sum :
      ((15 * c1 + 24 * c2 + 2 * X + 26 * c3 : ℕ) : ℤ) +
          (c1 : ℤ) * ((max 0 (P - 16) : ℕ) : ℤ) ≤
        ((∑ s ∈ occupiedSlices a, max (φ (a s)) (P - a s) : ℕ) : ℤ) := by
    have hsum_occ :
        (∑ s ∈ occupiedSlices a, max (φ (a s)) (P - a s)) =
          ∑ s : Fin 9,
            if a s ≠ 0 then max (φ (a s)) (P - a s) else 0 := by
      rw [occupiedSlices, Finset.sum_filter]
    have hlow : (∑ s : Fin 9,
        ((if a s = 1 then 15 + max 0 (P - 16) else 0) +
          (if a s = 2 then 24 else 0) +
          (if 3 ≤ a s then 2 * a s + 26 else 0))) ≤
        ∑ s : Fin 9,
          if a s ≠ 0 then max (φ (a s)) (P - a s) else 0 := by
      apply Finset.sum_le_sum
      intro s _
      by_cases h0 : a s = 0
      · simp [h0]
      · by_cases h1 : a s = 1
        · have h := a94_one_slice_abs_bound (φ := φ) (P := P) hφ1
          simp [h1]
          omega
        · by_cases h2 : a s = 2
          · have h := hφ2
            simp [h2] at h ⊢
            omega
          · have hge3 : 3 ≤ a s := by omega
            have hle22 : a s ≤ 22 := hcap22 s
            have h := hφ3 (a s) hge3 hle22
            simp [h0, h1, h2, hge3]
            omega
    have hsplit :
        (∑ s : Fin 9,
          ((if a s = 1 then 15 + max 0 (P - 16) else 0) +
            (if a s = 2 then 24 else 0) +
            (if 3 ≤ a s then 2 * a s + 26 else 0))) =
        (15 * c1 + 24 * c2 + 2 * X + 26 * c3) +
          c1 * max 0 (P - 16) := by
      have hp : ∀ s : Fin 9,
          (if a s = 1 then 15 + max 0 (P - 16) else 0) =
            (if a s = 1 then 15 else 0) +
              (if a s = 1 then max 0 (P - 16) else 0) := by
        intro s
        by_cases h : a s = 1 <;> simp [h]
      calc
        (∑ s : Fin 9,
          ((if a s = 1 then 15 + max 0 (P - 16) else 0) +
            (if a s = 2 then 24 else 0) +
            (if 3 ≤ a s then 2 * a s + 26 else 0)))
            = (∑ s : Fin 9,
                ((if a s = 1 then 15 else 0) +
                  (if a s = 2 then 24 else 0) +
                  (if 3 ≤ a s then 2 * a s + 26 else 0))) +
              (∑ s : Fin 9, if a s = 1 then max 0 (P - 16) else 0) := by
              have hpt : ∀ s : Fin 9,
                  ((if a s = 1 then 15 + max 0 (P - 16) else 0) +
                    (if a s = 2 then 24 else 0) +
                    (if 3 ≤ a s then 2 * a s + 26 else 0)) =
                  ((if a s = 1 then 15 else 0) +
                    (if a s = 2 then 24 else 0) +
                    (if 3 ≤ a s then 2 * a s + 26 else 0)) +
                    (if a s = 1 then max 0 (P - 16) else 0) := by
                intro s
                by_cases h : a s = 1 <;> simp [h]
              calc
                (∑ s : Fin 9, _) = ∑ s : Fin 9, _ := by
                  exact Finset.sum_congr rfl (fun s _ => hpt s)
                _ = (∑ s : Fin 9, _) + (∑ s : Fin 9, _) := by
                  rw [Finset.sum_add_distrib]
        _ = (15 * c1 + 24 * c2 + 2 * X + 26 * c3) +
              c1 * max 0 (P - 16) := by
              rw [hEeq]
              have hc1 : (∑ s : Fin 9,
                  if a s = 1 then max 0 (P - 16) else 0) =
                  max 0 (P - 16) * c1 := by
                rw [sum_indicator_const (fun s : Fin 9 => a s = 1)
                  (max 0 (P - 16))]
                rfl
              rw [hc1, Nat.mul_comm (max 0 (P - 16)) c1]
    calc
      ((15 * c1 + 24 * c2 + 2 * X + 26 * c3 : ℕ) : ℤ) +
          (c1 : ℤ) * ((max 0 (P - 16) : ℕ) : ℤ)
          = ((15 * c1 + 24 * c2 + 2 * X + 26 * c3 +
              c1 * max 0 (P - 16) : ℕ) : ℤ) := by push_cast; ring
      _ = ((∑ s : Fin 9,
            ((if a s = 1 then 15 + max 0 (P - 16) else 0) +
              (if a s = 2 then 24 else 0) +
              (if 3 ≤ a s then 2 * a s + 26 else 0))) : ℕ) := by
            rw [hsplit]
      _ ≤ ((∑ s : Fin 9,
            if a s ≠ 0 then max (φ (a s)) (P - a s) else 0) : ℕ) := by
            exact_mod_cast hlow
      _ = (∑ s ∈ occupiedSlices a, max (φ (a s)) (P - a s)) := by
            rw [hsum_occ]
  have hpb := plainBound_ge_max_occupied_and_pool (N := 8) (K := 3)
    (by omega) R P a φ hR
  let L : ℤ := ((15 * c1 + 24 * c2 + 2 * X + 26 * c3 : ℕ) : ℤ)
  let humanAbs : ℤ := (c1 : ℤ) * max 0 ((P : ℤ) - 16)
  have habs_eq : humanAbs = (c1 : ℤ) * ((max 0 (P - 16) : ℕ) : ℤ) := by
    unfold humanAbs
    rw [nat_cast_max_zero_sub P 16]
    norm_num
  have hleft : L ≤ ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ) := hphi_occ
  have hright :
      (((8 + 1 : ℕ) : ℤ) - (3 : ℤ) - ((occupiedSlices a).card : ℕ)) * (P : ℤ) +
        L + humanAbs ≤
      ((((8 + 1 : ℕ) : ℤ) - (3 : ℤ) -
          ((occupiedSlices a).card : ℕ)) * (P : ℤ) +
        ((∑ s ∈ occupiedSlices a, max (φ (a s)) (P - a s) : ℕ) : ℤ)) := by
    rw [habs_eq]
    have := hmax_sum
    linarith
  have hmax_le :
      max L (((6 : ℤ) - ((c1 + c2 + c3 : ℕ) : ℤ)) * (P : ℤ) +
        L + humanAbs) ≤
      max ((∑ s ∈ occupiedSlices a, φ (a s) : ℕ) : ℤ)
        ((((8 + 1 : ℕ) : ℤ) - (3 : ℤ) -
            ((occupiedSlices a).card : ℕ)) * (P : ℤ) +
          ((∑ s ∈ occupiedSlices a, max (φ (a s)) (P - a s) : ℕ) : ℤ)) := by
    have hB : (((6 : ℤ) - ((c1 + c2 + c3 : ℕ) : ℤ)) * (P : ℤ) +
        L + humanAbs) ≤
        ((((8 + 1 : ℕ) : ℤ) - (3 : ℤ) -
            ((occupiedSlices a).card : ℕ)) * (P : ℤ) +
          ((∑ s ∈ occupiedSlices a, max (φ (a s)) (P - a s) : ℕ) : ℤ)) := by
      have hcoeff : (6 : ℤ) - ((c1 + c2 + c3 : ℕ) : ℤ) =
          (((8 + 1 : ℕ) : ℤ) - (3 : ℤ) -
            ((occupiedSlices a).card : ℕ)) := by
        rw [hcount]
        push_cast
        ring
      rw [hcoeff]
      linarith
    apply max_le
    · exact le_trans hleft (le_max_left _ _)
    · exact le_trans hB (le_max_right _ _)
  have hmain : max L (((6 : ℤ) - ((c1 + c2 + c3 : ℕ) : ℤ)) * (P : ℤ) +
        L + humanAbs) ≤ (plainBound 8 3 R P a φ : ℤ) :=
    le_trans hmax_le hpb
  have harith' : (157 : ℤ) ≤ max L (((6 : ℤ) - ((c1 + c2 + c3 : ℕ) : ℤ)) * (P : ℤ) +
        L + humanAbs) := by
    simpa [L, humanAbs] using harith
  exact le_trans harith' hmain


end Arrangement
