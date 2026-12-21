import Mathlib
import Arrangement.EdgeSmallProfile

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

/-! ### Link to the arrangement graph

For `S ⊆ V(A(n, k+2))` split coordinate `0` from the rest: the row of a word is its symbol at
coordinate `0` (its slice) and the column is the tail (its coordinate-`0` line).  Every edge of
`S` stays in the row (it changes a later coordinate) or in the column (it changes coordinate
`0`), so `inner2 S ≤ ∑ (row + column − 2)`. -/

section Graph

open Arrangement Arrangement.EdgeSmall Arrangement.EdgeConnectivity
open scoped Classical

variable {n k : ℕ}

/-- Row key: the symbol at coordinate `0`. -/
def rowKey (v : ArrVertex n (k + 2)) : Fin n := v.val 0

/-- Column key: the symbols at coordinates `1, 2, …`. -/
def colKey (v : ArrVertex n (k + 2)) : Fin (k + 1) → Fin n := fun q => v.val q.succ

lemma key_injective (v w : ArrVertex n (k + 2)) (h1 : rowKey v = rowKey w)
    (h2 : colKey v = colKey w) : v = w := by
  apply Subtype.ext
  funext q
  refine Fin.cases ?_ (fun r => ?_) q
  · exact h1
  · exact congrFun h2 r

/-- An edge changes coordinate `0` (same column) or a later coordinate (same row). -/
lemma adj_row_or_col {v w : ArrVertex n (k + 2)} (h : arr_adjacent v w) :
    rowKey v = rowKey w ∨ colKey v = colKey w := by
  by_cases h0 : v.val 0 = w.val 0
  · exact Or.inl h0
  · right
    funext r
    by_contra hr
    have h1 : (Finset.univ.filter (fun p : Fin (k + 2) => v.val p ≠ w.val p)).card = 1 := h
    have m0 : (0 : Fin (k + 2)) ∈ Finset.univ.filter (fun p : Fin (k + 2) => v.val p ≠ w.val p) :=
      by simpa using h0
    have mr : r.succ ∈ Finset.univ.filter (fun p : Fin (k + 2) => v.val p ≠ w.val p) := by
      simpa [colKey] using hr
    have := Finset.card_le_one.mp h1.le 0 m0 r.succ mr
    exact absurd this (Fin.succ_ne_zero r).symm

/-- **Inner edges of a set whose slices are all small.**  If every slice of `S` (every
coordinate, every symbol) has at most `a` words, then
`a (2e(S) + 2|S|) ≤ a² |S| + |S|²`, i.e. `2e(S) ≤ |S| (a - 2 + |S| / a)`. -/
theorem inner2_le_slice_line (S : Finset (ArrVertex n (k + 2))) (a : ℕ)
    (hs : ∀ (p : Fin (k + 2)) (s : Fin n), (S.filter fun w => w.val p = s).card ≤ a) :
    a * (inner2 S + 2 * S.card) ≤ a ^ 2 * S.card + S.card * S.card := by
  let M : Finset (Fin n × (Fin (k + 1) → Fin n)) := S.image fun v => (rowKey v, colKey v)
  have hinj : Set.InjOn (fun v : ArrVertex n (k + 2) => (rowKey v, colKey v)) S := by
    intro v _ w _ h
    exact key_injective v w (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hMcard : M.card = S.card := Finset.card_image_of_injOn hinj
  have hfilt : ∀ P : Fin n × (Fin (k + 1) → Fin n) → Prop, ∀ [DecidablePred P],
      (M.filter P).card = (S.filter fun w => P (rowKey w, colKey w)).card := by
    intro P _
    simp only [M]
    rw [Finset.filter_image]
    exact Finset.card_image_of_injOn (hinj.mono (by
      intro x hx; exact (Finset.mem_filter.mp hx).1))
  have hrow : ∀ v ∈ S, rowCount M (rowKey v) = (S.filter fun w => rowKey w = rowKey v).card := by
    intro v _
    exact hfilt (fun p => p.1 = rowKey v)
  have hcol : ∀ v ∈ S, colCount M (colKey v) = (S.filter fun w => colKey w = colKey v).card := by
    intro v _
    exact hfilt (fun p => p.2 = colKey v)
  have hr : ∀ s, rowCount M s ≤ a := by
    intro s
    exact (hfilt (fun p => p.1 = s)).trans_le (hs 0 s)
  have hc : ∀ y, colCount M y ≤ a := by
    intro y
    refine (hfilt (fun p => p.2 = y)).trans_le ?_
    by_cases hy : ∃ w ∈ S, colKey w = y
    · obtain ⟨w0, hw0, rfl⟩ := hy
      refine le_trans (Finset.card_le_card ?_) (hs 1 (w0.val 1))
      intro w hw
      obtain ⟨hwS, hwc⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hwS, by simpa [colKey] using congrFun hwc 0⟩
    · push Not at hy
      have : (S.filter fun w => colKey w = y) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun w hw h => hy w hw h
      rw [this]
      simp
  have hZ := slice_line_square_bound M a hr hc
  -- sum over M equals sum over S
  have hsum : ∑ p ∈ M, (rowCount M p.1 + colCount M p.2) =
      ∑ v ∈ S, ((S.filter fun w => rowKey w = rowKey v).card +
        (S.filter fun w => colKey w = colKey v).card) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun v hv => by rw [hrow v hv, hcol v hv]
  -- inner2 bound
  have hin : inner2 S + 2 * S.card ≤ ∑ v ∈ S, ((S.filter fun w => rowKey w = rowKey v).card +
        (S.filter fun w => colKey w = colKey v).card) := by
    unfold inner2
    have : ∀ v ∈ S, (nbrs v ∩ S).card + 2 ≤ (S.filter fun w => rowKey w = rowKey v).card +
        (S.filter fun w => colKey w = colKey v).card := by
      intro v hv
      have hsub : nbrs v ∩ S ⊆ ((S.filter fun w => rowKey w = rowKey v).erase v) ∪
          ((S.filter fun w => colKey w = colKey v).erase v) := by
        intro w hw
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hw
        have hadj := mem_nbrs.mp h1
        have hne : w ≠ v := fun h => arr_adjacent_irrefl v (h ▸ hadj)
        rcases adj_row_or_col hadj with h | h
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr
            ⟨h2, h.symm⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr
            ⟨h2, h.symm⟩⟩)
      have hv1 : v ∈ S.filter fun w => rowKey w = rowKey v := Finset.mem_filter.mpr ⟨hv, rfl⟩
      have hv2 : v ∈ S.filter fun w => colKey w = colKey v := Finset.mem_filter.mpr ⟨hv, rfl⟩
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem hv2] at this
      have p1 := Finset.card_pos.mpr ⟨v, hv1⟩
      have p2 := Finset.card_pos.mpr ⟨v, hv2⟩
      omega
    calc ∑ v ∈ S, (nbrs v ∩ S).card + 2 * S.card
        = ∑ v ∈ S, ((nbrs v ∩ S).card + 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum this
  rw [hsum, hMcard] at hZ
  have := Nat.mul_le_mul_left a hin
  omega

/-- **Spread regime of the third-row profile lemma.**  If `|S| = 2m + 2 + t` with
`1 ≤ t ≤ m - 3` and every slice of `S` has at most `t + 2` words, then
`2e(S) ≤ 2m² + 4m + t² + 3t`.  (Taking the cap `a = t + 2` directly makes the monotonicity
step of the paper unnecessary.) -/
theorem inner2_le_profile_of_small_slices (m t : ℕ) (hm : 4 ≤ m) (ht : 1 ≤ t) (htm : t + 3 ≤ m)
    (S : Finset (ArrVertex n (k + 2))) (hcard : S.card = 2 * m + 2 + t)
    (hs : ∀ (p : Fin (k + 2)) (s : Fin n), (S.filter fun w => w.val p = s).card ≤ t + 2) :
    inner2 S ≤ 2 * m ^ 2 + 4 * m + t ^ 2 + 3 * t := by
  have h1 := inner2_le_slice_line S (t + 2) hs
  have h2 := spread_endpoint_pos m t (by exact_mod_cast hm) (by exact_mod_cast ht)
    (by exact_mod_cast htm)
  rw [hcard] at h1
  have h1' : ((t + 2 : ℕ) : ℤ) * ((inner2 S : ℤ) + 2 * ((2 * m + 2 + t : ℕ) : ℤ)) ≤
      ((t + 2 : ℕ) : ℤ) ^ 2 * ((2 * m + 2 + t : ℕ) : ℤ) +
        ((2 * m + 2 + t : ℕ) : ℤ) * ((2 * m + 2 + t : ℕ) : ℤ) := by exact_mod_cast h1
  push_cast at h1'
  by_contra hcon
  push Not at hcon
  have hc : ((2 * m ^ 2 + 4 * m + t ^ 2 + 3 * t : ℕ) : ℤ) < (inner2 S : ℤ) := by exact_mod_cast hcon
  push_cast at hc
  nlinarith

end Graph

end Arrangement.ThirdRowSpread
