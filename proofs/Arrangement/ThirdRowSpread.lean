import Mathlib

/-!
# The slice-line degree-square bound (third-row spread regime)

Let `M` be a finite set of incidences (an edge set of a bipartite graph between "slices" and
"lines").  If every slice and every line carries at most `a` incidences then
`a * ∑_{(s,y) ∈ M} (q s + c y) ≤ a² |M| + |M|²`, where `q s`, `c y` are the incidence counts.
Since `∑_{(s,y) ∈ M} q s = ∑_s q s²` (and likewise for lines), this is
`∑ q² + ∑ c² ≤ |M| (a + |M| / a)`.  It bounds `2e(S)` for a set `S` of an arrangement graph all
of whose slices have at most `a` words (docs/2026-12-20-third-row.md, Lemma Z).
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowSpread

open Finset

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Incidence count of slice `s`. -/
def rowCount (M : Finset (ι × κ)) (s : ι) : ℕ := (M.filter fun p => p.1 = s).card

/-- Incidence count of line `y`. -/
def colCount (M : Finset (ι × κ)) (y : κ) : ℕ := (M.filter fun p => p.2 = y).card

omit [DecidableEq κ] in
lemma sum_rowCount (M : Finset (ι × κ)) :
    ∑ s ∈ M.image Prod.fst, rowCount M s = M.card := by
  unfold rowCount
  exact (Finset.card_eq_sum_card_image Prod.fst M).symm

omit [DecidableEq ι] in
lemma sum_colCount (M : Finset (ι × κ)) :
    ∑ y ∈ M.image Prod.snd, colCount M y = M.card := by
  unfold colCount
  exact (Finset.card_eq_sum_card_image Prod.snd M).symm

/-- `∑_{(s,y) ∈ M} q_s c_y ≤ |M|²`: the incidences sit inside the full product of the
occupied slices and lines. -/
lemma sum_rowCol_le (M : Finset (ι × κ)) :
    ∑ p ∈ M, rowCount M p.1 * colCount M p.2 ≤ M.card * M.card := by
  have hsub : M ⊆ M.image Prod.fst ×ˢ M.image Prod.snd := by
    intro p hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc ∑ p ∈ M, rowCount M p.1 * colCount M p.2
      ≤ ∑ p ∈ M.image Prod.fst ×ˢ M.image Prod.snd, rowCount M p.1 * colCount M p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = (∑ s ∈ M.image Prod.fst, rowCount M s) * ∑ y ∈ M.image Prod.snd, colCount M y := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ = M.card * M.card := by rw [sum_rowCount, sum_colCount]

/-- **Slice-line degree-square bound.** -/
theorem slice_line_square_bound (M : Finset (ι × κ)) (a : ℕ)
    (hr : ∀ s, rowCount M s ≤ a) (hc : ∀ y, colCount M y ≤ a) :
    a * ∑ p ∈ M, (rowCount M p.1 + colCount M p.2) ≤ a ^ 2 * M.card + M.card * M.card := by
  have key : ∀ p ∈ M, a * (rowCount M p.1 + colCount M p.2) ≤
      a ^ 2 + rowCount M p.1 * colCount M p.2 := by
    intro p _
    have h1 := hr p.1
    have h2 := hc p.2
    nlinarith [Nat.mul_le_mul h1 h2, Nat.mul_le_mul_left (rowCount M p.1) h2,
      Nat.mul_le_mul_right (colCount M p.2) h1]
  calc a * ∑ p ∈ M, (rowCount M p.1 + colCount M p.2)
      = ∑ p ∈ M, a * (rowCount M p.1 + colCount M p.2) := by rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ M, (a ^ 2 + rowCount M p.1 * colCount M p.2) := Finset.sum_le_sum key
    _ = a ^ 2 * M.card + ∑ p ∈ M, rowCount M p.1 * colCount M p.2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ a ^ 2 * M.card + M.card * M.card := by
        have := sum_rowCol_le M
        omega

/-! ### The arithmetic of the third-row profile lemma (all `1 ≤ t ≤ m - 3`) -/

/-- Exact factorization of the `t + 3 ≤ a ≤ m` split deficit (`D_C / 2`). -/
theorem deficit_factor (m t a : ℤ) :
    -a ^ 2 + a * (m + t + 3) - m * t - 2 * m - t - 3 = (a - t - 3) * (m - a) + (m - t - 3) := by
  ring

theorem deficit_nonneg (m t a : ℤ) (h1 : t + 3 ≤ a) (h2 : a ≤ m) (h3 : t + 3 ≤ m) :
    0 ≤ -a ^ 2 + a * (m + t + 3) - m * t - 2 * m - t - 3 := by
  rw [deficit_factor]
  have e1 : (0 : ℤ) ≤ a - t - 3 := by omega
  have e2 : (0 : ℤ) ≤ m - a := by omega
  have e3 : (0 : ℤ) ≤ m - t - 3 := by omega
  have := mul_nonneg e1 e2
  omega

/-- Endpoint `a = t + 2` of the spread regime: with `R = 2m + 2 + t` and
`T = 2m² + 4m + t² + 3t`, `a T - R (a² - 2a + R) = 2 m t (m - t - 2) - 2 (t + 2)`. -/
theorem spread_endpoint_identity (m t : ℤ) :
    (t + 2) * (2 * m ^ 2 + 4 * m + t ^ 2 + 3 * t)
      - (2 * m + 2 + t) * ((t + 2) ^ 2 - 2 * (t + 2) + (2 * m + 2 + t))
      = 2 * m * t * (m - t - 2) - 2 * (t + 2) := by
  ring

theorem spread_endpoint_pos (m t : ℤ) (hm : 4 ≤ m) (ht : 1 ≤ t) (htm : t + 3 ≤ m) :
    0 < (t + 2) * (2 * m ^ 2 + 4 * m + t ^ 2 + 3 * t)
      - (2 * m + 2 + t) * ((t + 2) ^ 2 - 2 * (t + 2) + (2 * m + 2 + t)) := by
  rw [spread_endpoint_identity]
  have h1 : 1 ≤ m - t - 2 := by omega
  have h2 : 2 * (t + 2) < 2 * m * t * (m - t - 2) := by
    have : m * t ≥ 4 * t := by nlinarith
    nlinarith
  omega

end Arrangement.ThirdRowSpread
