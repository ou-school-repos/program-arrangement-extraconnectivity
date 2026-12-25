import Mathlib.Tactic

/-!
# Arithmetic lemmas for the slice-bound relaxation

These small lemmas isolate the natural-number arithmetic used when a slice
boundary loses points to a projection pool.  The combinatorial absorption
claims are documented separately; this file only formalizes their arithmetic
consequences.
-/

namespace Arrangement

/-- Rewrite the residual after at most `f` projection incidences have been
used. The hypothesis says that the slice's `a` words and its `f` pool words
fit inside the pool of size `P`. -/
theorem slice_residual_rewrite (phi P a f : ℕ) (h : f + a ≤ P) :
    max 0 (phi - (P - f - a)) = max 0 (phi + a + f - P) := by
  omega

/-- The zero-incidence residual forced by both the projection pool and an
absorption cap. -/
def slice_residual_base (phi P a cap : ℕ) : ℕ :=
  max (max 0 (phi + a - P)) (max 0 (phi - cap))

/-- Number of incidences that can be assigned before the raw pool residual
exceeds the zero-incidence floor, capped by the slice's total capacity. -/
def slice_residual_useful (phi P a base : ℕ) : ℕ :=
  min (P - a) (P + base - phi - a)

/-- Residual after `f` incidences, including the independent absorption cap. -/
def slice_residual (phi P a f cap : ℕ) : ℕ :=
  max (max 0 (phi + a + f - P)) (max 0 (phi - cap))

/-- Exact piecewise-linear form of the residual used by the incidence
allocation relaxation. -/
theorem slice_residual_allocation_identity
    (phi P a f cap : ℕ) (hf : f ≤ P - a) :
    slice_residual phi P a f cap =
      slice_residual_base phi P a cap +
        max 0 (f - slice_residual_useful phi P a
          (slice_residual_base phi P a cap)) := by
  unfold slice_residual slice_residual_base slice_residual_useful
  omega

/-- Any incidence allocation meeting quota `q` pays at least the quota in
excess of the total per-slice useful capacities. This is the global
`max(0, quota - freecap)` step in the slice relaxation. -/
theorem sum_incidence_excess_lower_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f u : ι → ℕ) (q : ℕ)
    (hquota : q ≤ ∑ i, f i) :
    max 0 (q - ∑ i, u i) ≤ ∑ i, max 0 (f i - u i) := by
  have hpoint : ∀ i, f i ≤ u i + max 0 (f i - u i) := by
    intro i
    omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpoint i
  rw [Finset.sum_add_distrib] at hsum
  omega

/-- Summing the exact per-slice allocation identity yields the global
base-residual plus quota-overflow lower bound used in the slice relaxation. -/
theorem sum_slice_residual_lower_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (phi P a f cap : ι → ℕ) (q : ℕ)
    (hf : ∀ i, f i ≤ P i - a i)
    (hquota : q ≤ ∑ i, f i) :
    (∑ i, slice_residual (phi i) (P i) (a i) (f i) (cap i)) ≥
      (∑ i, slice_residual_base (phi i) (P i) (a i) (cap i)) +
        max 0 (q - ∑ i, slice_residual_useful (phi i) (P i) (a i)
          (slice_residual_base (phi i) (P i) (a i) (cap i))) := by
  have hsum :
      (∑ i, slice_residual (phi i) (P i) (a i) (f i) (cap i)) =
        (∑ i, slice_residual_base (phi i) (P i) (a i) (cap i)) +
          ∑ i, max 0 (f i - slice_residual_useful (phi i) (P i) (a i)
            (slice_residual_base (phi i) (P i) (a i) (cap i))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact slice_residual_allocation_identity (phi i) (P i) (a i) (f i)
      (cap i) (hf i)
  have hexcess := sum_incidence_excess_lower_bound f
    (fun i => slice_residual_useful (phi i) (P i) (a i)
      (slice_residual_base (phi i) (P i) (a i) (cap i))) q hquota
  rw [hsum]
  omega

def extraSliceBase (phi P b qcap : ℕ) : ℕ :=
  max (max 0 (phi + b - P)) (max 0 (phi - qcap))

def extraSliceZ (phi P b qcap x : ℕ) : ℕ :=
  (P - b) - min (P - b) (min phi (qcap + x))

def extraSliceU (phi P b qcap x : ℕ) : ℕ :=
  min (P - b) (min phi (qcap + x)) - min (P - b) (min phi qcap)

def extraSliceUse (phi P b qcap x f : ℕ) : ℕ :=
  min x (max 0 (min phi (P - b - f) - qcap))

lemma extraSliceBase_eq_slice_residual_base (phi P b qcap : ℕ) :
    extraSliceBase phi P b qcap = slice_residual_base phi P b qcap := rfl

lemma extraSlice_residual_eq (phi P b qcap x f : ℕ) (hf : f ≤ P - b) :
    slice_residual phi P b f qcap =
      extraSliceBase phi P b qcap +
        max 0 (f - extraSliceZ phi P b qcap x -
          extraSliceU phi P b qcap x) := by
  unfold slice_residual extraSliceBase extraSliceZ extraSliceU
  omega

lemma extraSlice_use_eq (phi P b qcap x f : ℕ) (hf : f ≤ P - b) :
    extraSliceUse phi P b qcap x f =
      max 0 (extraSliceU phi P b qcap x -
        max 0 (f - extraSliceZ phi P b qcap x)) := by
  unfold extraSliceUse extraSliceU extraSliceZ
  omega

lemma extraSliceU_le_base (phi P b qcap x : ℕ) :
    extraSliceU phi P b qcap x ≤ extraSliceBase phi P b qcap := by
  unfold extraSliceU extraSliceBase
  omega

/-- Closed form for the greedy small-slice residual/absorption allocation.
Matches `extraClosedForm` in `src/a105_bound_ablation.cpp`; all subtraction is
natural-number subtraction. -/
def extraClosedForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (base z u : ι → ℕ) (T budget : ℕ) : ℕ :=
  let Z := ∑ i, z i
  let U := ∑ i, u i
  (∑ i, base i) + max 0 (T - Z - U) -
    min budget (max 0 (U - max 0 (T - Z)))

def extraAllocationCost {ι : Type*} [Fintype ι] [DecidableEq ι]
    (base z u : ι → ℕ) (budget : ℕ) (f : ι → ℕ) : ℕ :=
  (∑ i, (base i + max 0 (f i - z i - u i))) -
    min budget (∑ i, max 0 (u i - max 0 (f i - z i)))

lemma min_sub_min_le_sub {B x y : ℕ} (hxy : x ≤ y) :
    min B y - min B x ≤ y - x := by
  omega

lemma sum_tsub_eq {ι : Type*} [Fintype ι] (a b : ι → ℕ) (h : ∀ i, b i ≤ a i) :
    (∑ i, (a i - b i)) = (∑ i, a i) - ∑ i, b i := by
  have h' := Finset.sum_tsub_distrib (s := Finset.univ) (f := a) (g := b)
    (fun i _ => h i)
  simpa using h'

/-- Every allocation of total incidence `T` costs at least the greedy closed
form. This is the lower-bound direction needed for soundness of the extra
stage; sharpness/attainment is not needed.

All subtraction is natural-number subtraction. The hypothesis `hbase :
∀ i, u i ≤ base i` ensures the subtracted absorption terms are dominated by the
base residual (`min budget _ ≤ ∑ u i ≤ ∑ base i`), so the intended cost does
not truncate. This is an arithmetic allocation lemma only: it does not assert
that a graph slice set's incidences satisfy the corresponding constraints. -/
lemma extraClosedForm_le_allocation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (base z u : ι → ℕ) (budget T : ℕ) (f : ι → ℕ)
    (hT : (∑ i, f i) = T)
    (hbase : ∀ i, u i ≤ base i) :
    extraClosedForm base z u T budget ≤
      extraAllocationCost base z u budget f := by
  let Z := ∑ i, z i
  let U := ∑ i, u i
  let R0 := ∑ i, base i
  let M : ι → ℕ := fun i => max 0 (f i - z i)
  let A := ∑ i, M i
  let Msum := ∑ i, min (u i) (M i)
  have hR0U : U ≤ R0 := Finset.sum_le_sum (fun i _ => hbase i)
  have hMsumU : Msum ≤ U :=
    Finset.sum_le_sum (fun i _ => min_le_left (u i) (M i))
  have hMsumA : Msum ≤ A :=
    Finset.sum_le_sum (fun i _ => min_le_right (u i) (M i))
  have huse : (∑ i, max 0 (u i - M i)) = U - Msum := by
    have hpoint : ∀ i, max 0 (u i - M i) = u i - min (u i) (M i) := by
      intro i; omega
    calc
      (∑ i, max 0 (u i - M i)) = ∑ i, (u i - min (u i) (M i)) := by
        apply Finset.sum_congr rfl; intro i _; exact hpoint i
      _ = U - Msum := by
        exact sum_tsub_eq u (fun i => min (u i) (M i))
          (fun i => min_le_left (u i) (M i))
  have hres : (∑ i, max 0 (f i - z i - u i)) = A - Msum := by
    have hpoint : ∀ i, max 0 (f i - z i - u i) = max 0 (M i - u i) := by
      intro i
      dsimp only [M]
      omega
    have hsplit : A = Msum + ∑ i, max 0 (M i - u i) := by
      have hpoint2 : ∀ i, M i = min (u i) (M i) + max 0 (M i - u i) := by
        intro i; omega
      calc
        A = ∑ i, M i := rfl
        _ = ∑ i, (min (u i) (M i) + max 0 (M i - u i)) := by
          apply Finset.sum_congr rfl; intro i _; exact hpoint2 i
        _ = Msum + ∑ i, max 0 (M i - u i) := by
          rw [Finset.sum_add_distrib]
    calc
      (∑ i, max 0 (f i - z i - u i)) = ∑ i, max 0 (M i - u i) := by
        apply Finset.sum_congr rfl; intro i _; exact hpoint i
      _ = A - Msum := by omega
  have hTle : T ≤ Z + A := by
    calc
      T = ∑ i, f i := hT.symm
      _ ≤ ∑ i, (z i + M i) := by
        apply Finset.sum_le_sum
        intro i _
        dsimp only [M]
        omega
      _ = Z + A := by rw [Finset.sum_add_distrib]
  have hdA : max 0 (T - Z) ≤ A := by omega
  dsimp only [extraClosedForm, extraAllocationCost]
  have hcostsum :
      (∑ i, (base i + max 0 (f i - z i - u i))) = R0 + (A - Msum) := by
    rw [Finset.sum_add_distrib, hres]
  change R0 + max 0 (T - Z - U) -
      min budget (max 0 (U - max 0 (T - Z))) ≤
    (∑ i, (base i + max 0 (f i - z i - u i))) -
      min budget (∑ i, max 0 (u i - max 0 (f i - z i)))
  rw [hcostsum]
  have husesum : (∑ i, max 0 (u i - max 0 (f i - z i))) = U - Msum := by
    have hMneg : ∀ i, max 0 (f i - z i) = M i := by
      intro i; rfl
    calc
      (∑ i, max 0 (u i - max 0 (f i - z i))) =
          ∑ i, max 0 (u i - M i) := by
        apply Finset.sum_congr rfl; intro i _; rw [hMneg i]
      _ = U - Msum := huse
  rw [husesum]
  by_cases hdU : U ≤ max 0 (T - Z)
  · have htail : max 0 (T - Z - U) = max 0 (T - Z) - U := by omega
    have habs : max 0 (U - max 0 (T - Z)) = 0 := by omega
    rw [htail, habs]
    have hmin0 : min budget 0 = 0 := by omega
    rw [hmin0]
    have hminle : min budget (U - Msum) ≤ U - Msum := min_le_right _ _
    have hsubA : max 0 (T - Z) - Msum ≤ A - Msum :=
      Nat.sub_le_sub_right hdA Msum
    omega
  · have hdltU : max 0 (T - Z) < U := by omega
    have htail : max 0 (T - Z - U) = 0 := by omega
    have habs : max 0 (U - max 0 (T - Z)) =
        U - max 0 (T - Z) := by omega
    rw [htail, habs, Nat.add_zero]
    by_cases hMd : Msum ≤ max 0 (T - Z)
    · have hxy : U - max 0 (T - Z) ≤ U - Msum := by omega
      have hmin := min_sub_min_le_sub (B := budget) hxy
      have hdiff : (U - Msum) - (U - max 0 (T - Z)) =
          max 0 (T - Z) - Msum := by omega
      have hP := Nat.sub_le_sub_right hdA Msum
      omega
    · have hmin : min budget (U - Msum) ≤
          min budget (U - max 0 (T - Z)) := by
        omega
      omega

/-- The closed form is nondecreasing in the required incidence total `T`.

The graph supplies only `targetFs ≤ ∑ i, f i` (the secondary slices carry at
least `quota - f₀` incidences, not exactly that many), while
`extraClosedForm_le_allocation` needs equality.  This monotonicity bridges the
two: `extraClosedForm … targetFs ≤ extraClosedForm … (∑ i, f i) ≤
extraAllocationCost … f`. -/
lemma extraClosedForm_mono_T {ι : Type*} [Fintype ι] [DecidableEq ι]
    (base z u : ι → ℕ) {T1 T2 budget : ℕ} (h : T1 ≤ T2) :
    extraClosedForm base z u T1 budget ≤ extraClosedForm base z u T2 budget := by
  dsimp only [extraClosedForm]
  omega

end Arrangement
