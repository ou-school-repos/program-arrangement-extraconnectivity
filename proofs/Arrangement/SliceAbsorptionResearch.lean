import Arrangement.PlainRecursionResearch
import Mathlib.Tactic

namespace Arrangement
open Finset

noncomputable section
open Classical

variable {n k : ℕ}

/-- Slice residual lower bound when at most `cap` boundary points of the slice
lie inside the projection pool. -/
lemma slice_residual_le_sliceBdryOutside_of_cap {s : Fin n}
    {S : Finset (ArrVertex n (k + 1))} {P phi_s cap : ℕ}
    (hP : P = (projectionPool S).card)
    (hphi : phi_s ≤ (sliceBoundary s (sliceAt S s)).card)
    (hcap : (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card ≤ cap) :
    slice_residual phi_s P (sliceAt S s).card (symbolIncidence S s) cap ≤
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
      rfl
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
  have hBphi : phi_s ≤ B.card := by
    simpa only [B, Q] using hphi
  have hcap' : (B ∩ Pset).card ≤ cap := by
    simpa only [B, Pset, Q] using hcap
  have hphi_le : phi_s ≤ (sliceBdryOutside S s).card + (B ∩ Pset).card := by
    omega
  have hAle : A ≤ (projectionPool S).card := by
    dsimp only [A, Q]
    exact Finset.card_le_card (sliceAt_subset_pool S s)
  have hfA : f + A ≤ (projectionPool S).card := by
    omega
  have h1 : max 0 (phi_s + A + f - (projectionPool S).card) ≤
      (sliceBdryOutside S s).card := by
    apply max_le <;> omega
  have h2 : max 0 (phi_s - cap) ≤ (sliceBdryOutside S s).card := by
    apply max_le <;> omega
  unfold slice_residual
  exact max_le h1 h2

/-- Closed-form slice-recursion bound with arbitrary per-slice absorption caps. -/
def cappedBound (N K R P : ℕ) (a : Fin (N + 1) → ℕ) (φ cap : ℕ → ℕ) : ℕ :=
  let phi : Fin (N + 1) → ℕ := fun s => if a s = 0 then 0 else φ (a s)
  (N + 1 - K) * P - R +
    (∑ s : Fin (N + 1), slice_residual_base (phi s) P (a s) (cap (a s))) +
    max 0 (K * P -
      ∑ s : Fin (N + 1), slice_residual_useful (phi s) P (a s)
        (slice_residual_base (phi s) P (a s) (cap (a s))))

/-- Soundness of the capped slice recursion: if `φ` bounds the slice profiles and
`cap b` bounds the number of slice-boundary words absorbed by the projection
pool for every slice of size `b`, then `cappedBound` bounds the external
neighbourhood. -/
theorem cappedBound_le_external_neighbors {N K R P : ℕ}
    (S : Finset (ArrVertex (N + 1) (K + 1)))
    (hS : S.card = R)
    (hP : P = (projectionPool S).card)
    (φ : ℕ → ℕ)
    (hφ : ∀ a, 0 < a → φ a ≤ boundary_profile a N K)
    (cap : ℕ → ℕ)
    (hcap : ∀ s : Fin (N + 1),
      (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card ≤
        cap (sliceAt S s).card) :
    cappedBound N K R P (fun s => (sliceAt S s).card) φ cap ≤
      external_neighbors S := by
  subst P
  let a : Fin (N + 1) → ℕ := fun s => (sliceAt S s).card
  let f : Fin (N + 1) → ℕ := fun s => symbolIncidence S s
  let phi : Fin (N + 1) → ℕ := fun s => if a s = 0 then 0 else φ (a s)
  let ccap : Fin (N + 1) → ℕ := fun s => cap (a s)
  have hf : ∀ s, f s ≤ (projectionPool S).card - a s := by
    intro s
    exact incidence_le_avoidCapacity S s
  have hquota : K * (projectionPool S).card ≤ ∑ s, f s := by
    rw [sum_symbolIncidence S]
  have hsum_res := sum_slice_residual_lower_bound
    (phi := phi) (P := fun _ => (projectionPool S).card)
    (a := a) (f := f) (cap := ccap)
    (q := K * (projectionPool S).card) hf hquota
  have hsum_le :
      (∑ s : Fin (N + 1),
        slice_residual (phi s) (projectionPool S).card (a s) (f s)
          (ccap s)) ≤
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
    exact slice_residual_le_sliceBdryOutside_of_cap (s := s) (S := S)
      (phi_s := phi s) (cap := ccap s) rfl hphi_s (hcap s)
  have hid := slice_identity S
  rw [hS] at hid
  dsimp only [cappedBound]
  change (N + 1 - K) * (projectionPool S).card - R +
      (∑ s : Fin (N + 1),
        slice_residual_base (phi s) (projectionPool S).card (a s)
          (ccap s)) +
      max 0 (K * (projectionPool S).card -
        ∑ s : Fin (N + 1),
          slice_residual_useful (phi s) (projectionPool S).card (a s)
            (slice_residual_base (phi s) (projectionPool S).card (a s)
              (ccap s))) ≤ external_neighbors S
  omega


lemma cappedBound_const_P_eq_plainBound (N K R P : ℕ)
    (a : Fin (N + 1) → ℕ) (φ : ℕ → ℕ) :
    cappedBound N K R P a φ (fun _ => P) = plainBound N K R P a φ := rfl

/-- Label-dependent capped slice bound, allowing the absorption cap to depend on
the slice label as well as its size. -/
def cappedBoundLabel (N K R P : ℕ) (a : Fin (N + 1) → ℕ) (φ : ℕ → ℕ)
    (cap : Fin (N + 1) → ℕ) : ℕ :=
  let phi : Fin (N + 1) → ℕ := fun s => if a s = 0 then 0 else φ (a s)
  (N + 1 - K) * P - R +
    (∑ s : Fin (N + 1), slice_residual_base (phi s) P (a s) (cap s)) +
    max 0 (K * P -
      ∑ s : Fin (N + 1), slice_residual_useful (phi s) P (a s)
        (slice_residual_base (phi s) P (a s) (cap s)))

theorem cappedBoundLabel_le_external_neighbors {N K R P : ℕ}
    (S : Finset (ArrVertex (N + 1) (K + 1)))
    (hS : S.card = R)
    (hP : P = (projectionPool S).card)
    (φ : ℕ → ℕ)
    (hφ : ∀ a, 0 < a → φ a ≤ boundary_profile a N K)
    (cap : Fin (N + 1) → ℕ)
    (hcap : ∀ s : Fin (N + 1),
      (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card ≤ cap s) :
    cappedBoundLabel N K R P (fun s => (sliceAt S s).card) φ cap ≤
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
    (a := a) (f := f) (cap := cap)
    (q := K * (projectionPool S).card) hf hquota
  have hsum_le :
      (∑ s : Fin (N + 1),
        slice_residual (phi s) (projectionPool S).card (a s) (f s)
          (cap s)) ≤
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
    exact slice_residual_le_sliceBdryOutside_of_cap (s := s) (S := S)
      (phi_s := phi s) (cap := cap s) rfl hphi_s (hcap s)
  have hid := slice_identity S
  rw [hS] at hid
  dsimp only [cappedBoundLabel]
  change (N + 1 - K) * (projectionPool S).card - R +
      (∑ s : Fin (N + 1),
        slice_residual_base (phi s) (projectionPool S).card (a s)
          (cap s)) +
      max 0 (K * (projectionPool S).card -
        ∑ s : Fin (N + 1),
          slice_residual_useful (phi s) (projectionPool S).card (a s)
            (slice_residual_base (phi s) (projectionPool S).card (a s)
              (cap s))) ≤ external_neighbors S
  omega



/-- Label-dependent capped recursion whose profile hypothesis is supplied
directly on each actual slice boundary, allowing slice-specific improvements
(for example, a degree-forced boundary lower bound). -/
theorem cappedBoundLabel_le_external_neighbors_of_slice_bound {N K R P : ℕ}
    (S : Finset (ArrVertex (N + 1) (K + 1)))
    (hS : S.card = R)
    (hP : P = (projectionPool S).card)
    (φ : ℕ → ℕ)
    (hφ : ∀ s : Fin (N + 1), 0 < (sliceAt S s).card →
      φ (sliceAt S s).card ≤ (sliceBoundary s (sliceAt S s)).card)
    (cap : Fin (N + 1) → ℕ)
    (hcap : ∀ s : Fin (N + 1),
      (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card ≤ cap s) :
    cappedBoundLabel N K R P (fun s => (sliceAt S s).card) φ cap ≤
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
    (a := a) (f := f) (cap := cap)
    (q := K * (projectionPool S).card) hf hquota
  have hsum_le :
      (∑ s : Fin (N + 1),
        slice_residual (phi s) (projectionPool S).card (a s) (f s)
          (cap s)) ≤
      ∑ s : Fin (N + 1), (sliceBdryOutside S s).card := by
    apply Finset.sum_le_sum
    intro s _
    have hphi_s : phi s ≤ (sliceBoundary s (sliceAt S s)).card := by
      dsimp only [phi, a]
      by_cases ha0 : (sliceAt S s).card = 0
      · simp [ha0]
      · simp only [ha0, ↓reduceIte]
        exact hφ s (Nat.pos_of_ne_zero ha0)
    exact slice_residual_le_sliceBdryOutside_of_cap (s := s) (S := S)
      (phi_s := phi s) (cap := cap s) rfl hphi_s (hcap s)
  have hid := slice_identity S
  rw [hS] at hid
  dsimp only [cappedBoundLabel]
  change (N + 1 - K) * (projectionPool S).card - R +
      (∑ s : Fin (N + 1),
        slice_residual_base (phi s) (projectionPool S).card (a s)
          (cap s)) +
      max 0 (K * (projectionPool S).card -
        ∑ s : Fin (N + 1),
          slice_residual_useful (phi s) (projectionPool S).card (a s)
            (slice_residual_base (phi s) (projectionPool S).card (a s)
              (cap s))) ≤ external_neighbors S
  omega

end

end Arrangement
