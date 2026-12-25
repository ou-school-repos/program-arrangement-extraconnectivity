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

For `S ⊆ V(A(n, K))` and a coordinate `p`: the row of a word is its symbol at `p` (its
`p`-slice) and the column is its restriction to the other coordinates (its `p`-line).  Every edge
of `S` stays in the row (it changes another coordinate) or in the column (it changes `p`), so
`inner2 S ≤ ∑ (row + column − 2)`.  Rows have at most `a` words if the `p`-slices do, and
columns do if the slices of some other coordinate `q` do (a `p`-line lies in a `q`-slice). -/

section Graph

open Arrangement Arrangement.EdgeSmall Arrangement.EdgeConnectivity
open scoped Classical

variable {n K : ℕ}

/-- Row key: the symbol at coordinate `p`. -/
def rowKey (p : Fin K) (v : ArrVertex n K) : Fin n := v.val p

/-- Column key: the symbols at the coordinates other than `p`. -/
def colKey (p : Fin K) (v : ArrVertex n K) : {r : Fin K // r ≠ p} → Fin n := fun r => v.val r.1

lemma key_injective (p : Fin K) (v w : ArrVertex n K) (h1 : rowKey p v = rowKey p w)
    (h2 : colKey p v = colKey p w) : v = w := by
  apply Subtype.ext
  funext r
  by_cases hr : r = p
  · rw [hr]; exact h1
  · exact congrFun h2 ⟨r, hr⟩

/-- An edge changes coordinate `p` (same column) or another coordinate (same row). -/
lemma adj_row_or_col (p : Fin K) {v w : ArrVertex n K} (h : arr_adjacent v w) :
    rowKey p v = rowKey p w ∨ colKey p v = colKey p w := by
  by_cases h0 : v.val p = w.val p
  · exact Or.inl h0
  · right
    funext r
    by_contra hr
    have h1 : (Finset.univ.filter (fun x : Fin K => v.val x ≠ w.val x)).card = 1 := h
    have hsub : ({p, r.1} : Finset (Fin K)) ⊆
        Finset.univ.filter (fun x : Fin K => v.val x ≠ w.val x) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simpa using h0
      · rw [Finset.mem_singleton.mp hx]; simpa [colKey] using hr
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm r.2)] at this
    omega

/-- **Incidence data of a set with small slices.**  There is an incidence set `M` with
`|M| = |S|`, all row and column counts at most `a`, and `2e(S) + 2|S|` at most the sum over `M`
of row count plus column count. -/
theorem incidence_data (S : Finset (ArrVertex n K)) (a : ℕ) (p q : Fin K) (hpq : p ≠ q)
    (hp : ∀ s : Fin n, (S.filter fun w => w.val p = s).card ≤ a)
    (hq : ∀ s : Fin n, (S.filter fun w => w.val q = s).card ≤ a) :
    ∃ M : Finset (Fin n × ({r : Fin K // r ≠ p} → Fin n)), M.card = S.card ∧
      (∀ s, rowCount M s ≤ a) ∧ (∀ y, colCount M y ≤ a) ∧
      inner2 S + 2 * S.card ≤ ∑ x ∈ M, (rowCount M x.1 + colCount M x.2) := by
  let M : Finset (Fin n × ({r : Fin K // r ≠ p} → Fin n)) :=
    S.image fun v => (rowKey p v, colKey p v)
  have hinj : Set.InjOn (fun v : ArrVertex n K => (rowKey p v, colKey p v)) S := by
    intro v _ w _ h
    exact key_injective p v w (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hMcard : M.card = S.card := Finset.card_image_of_injOn hinj
  have hfilt : ∀ P : Fin n × ({r : Fin K // r ≠ p} → Fin n) → Prop, ∀ [DecidablePred P],
      (M.filter P).card = (S.filter fun w => P (rowKey p w, colKey p w)).card := by
    intro P _
    simp only [M]
    rw [Finset.filter_image]
    exact Finset.card_image_of_injOn (hinj.mono (by
      intro x hx; exact (Finset.mem_filter.mp hx).1))
  have hrow : ∀ v ∈ S, rowCount M (rowKey p v) =
      (S.filter fun w => rowKey p w = rowKey p v).card := by
    intro v _
    exact hfilt (fun x => x.1 = rowKey p v)
  have hcol : ∀ v ∈ S, colCount M (colKey p v) =
      (S.filter fun w => colKey p w = colKey p v).card := by
    intro v _
    exact hfilt (fun x => x.2 = colKey p v)
  have hr : ∀ s, rowCount M s ≤ a := by
    intro s
    exact (hfilt (fun x => x.1 = s)).trans_le (hp s)
  have hc : ∀ y, colCount M y ≤ a := by
    intro y
    refine (hfilt (fun x => x.2 = y)).trans_le ?_
    by_cases hy : ∃ w ∈ S, colKey p w = y
    · obtain ⟨w0, hw0, rfl⟩ := hy
      refine le_trans (Finset.card_le_card ?_) (hq (w0.val q))
      intro w hw
      obtain ⟨hwS, hwc⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hwS, by simpa [colKey] using congrFun hwc ⟨q, Ne.symm hpq⟩⟩
    · push Not at hy
      have : (S.filter fun w => colKey p w = y) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun w hw h => hy w hw h
      rw [this]
      simp
  have hsum : ∑ x ∈ M, (rowCount M x.1 + colCount M x.2) =
      ∑ v ∈ S, ((S.filter fun w => rowKey p w = rowKey p v).card +
        (S.filter fun w => colKey p w = colKey p v).card) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun v hv => by rw [hrow v hv, hcol v hv]
  have hin : inner2 S + 2 * S.card ≤ ∑ v ∈ S, ((S.filter fun w => rowKey p w = rowKey p v).card +
        (S.filter fun w => colKey p w = colKey p v).card) := by
    unfold inner2
    have key : ∀ v ∈ S, (nbrs v ∩ S).card + 2 ≤ (S.filter fun w => rowKey p w = rowKey p v).card +
        (S.filter fun w => colKey p w = colKey p v).card := by
      intro v hv
      have hsub : nbrs v ∩ S ⊆ ((S.filter fun w => rowKey p w = rowKey p v).erase v) ∪
          ((S.filter fun w => colKey p w = colKey p v).erase v) := by
        intro w hw
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hw
        have hadj := mem_nbrs.mp h1
        have hne : w ≠ v := fun h => arr_adjacent_irrefl v (h ▸ hadj)
        rcases adj_row_or_col p hadj with h | h
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr
            ⟨h2, h.symm⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr
            ⟨h2, h.symm⟩⟩)
      have hv1 : v ∈ S.filter fun w => rowKey p w = rowKey p v :=
        Finset.mem_filter.mpr ⟨hv, rfl⟩
      have hv2 : v ∈ S.filter fun w => colKey p w = colKey p v :=
        Finset.mem_filter.mpr ⟨hv, rfl⟩
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem hv2] at this
      have p1 := Finset.card_pos.mpr ⟨v, hv1⟩
      have p2 := Finset.card_pos.mpr ⟨v, hv2⟩
      omega
    calc ∑ v ∈ S, (nbrs v ∩ S).card + 2 * S.card
        = ∑ v ∈ S, ((nbrs v ∩ S).card + 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum key
  refine ⟨M, hMcard, hr, hc, ?_⟩
  rw [hsum]
  exact hin

/-- **Inner edges of a set whose slices are all small.**  If the `p`-slices and the `q`-slices of
`S` (`p ≠ q`) all have at most `a` words, then `a (2e(S) + 2|S|) ≤ a² |S| + |S|²`, i.e.
`2e(S) ≤ |S| (a - 2 + |S| / a)`. -/
theorem inner2_le_slice_line (S : Finset (ArrVertex n K)) (a : ℕ) (p q : Fin K) (hpq : p ≠ q)
    (hp : ∀ s : Fin n, (S.filter fun w => w.val p = s).card ≤ a)
    (hq : ∀ s : Fin n, (S.filter fun w => w.val q = s).card ≤ a) :
    a * (inner2 S + 2 * S.card) ≤ a ^ 2 * S.card + S.card * S.card := by
  obtain ⟨M, hMcard, hr, hc, hin⟩ := incidence_data S a p q hpq hp hq
  have hZ := slice_line_square_bound M a hr hc
  rw [hMcard] at hZ
  have := Nat.mul_le_mul_left a hin
  omega

/-- **Spread regime of the third-row profile lemma.**  If `|S| = 2m + 2 + t` with
`1 ≤ t ≤ m - 3` and the slices of `S` in two different coordinates have at most `t + 2` words,
then `2e(S) ≤ 2m² + 4m + t² + 3t`. -/
theorem inner2_le_profile_of_small_slices (m t : ℕ) (hm : 4 ≤ m) (ht : 1 ≤ t) (htm : t + 3 ≤ m)
    (S : Finset (ArrVertex n K)) (hcard : S.card = 2 * m + 2 + t) (p q : Fin K) (hpq : p ≠ q)
    (hp : ∀ s : Fin n, (S.filter fun w => w.val p = s).card ≤ t + 2)
    (hq : ∀ s : Fin n, (S.filter fun w => w.val q = s).card ≤ t + 2) :
    inner2 S ≤ 2 * m ^ 2 + 4 * m + t ^ 2 + 3 * t := by
  have h1 := inner2_le_slice_line S (t + 2) p q hpq hp hq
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

/-- `inner2` is even (twice the edge count). -/
theorem inner2_even (S : Finset (ArrVertex n K)) : Even (inner2 S) := by
  have h1 : inner2 S = ∑ x ∈ S ×ˢ S, if arr_adjacent x.1 x.2 then 1 else 0 := by
    rw [Finset.sum_product]
    unfold inner2
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext v
    simp [mem_nbrs, and_comm]
  have h2 : ((inner2 S : ℕ) : ZMod 2) = 0 := by
    rw [h1]
    push_cast
    refine Finset.sum_involution (fun x _ => x.swap) ?_ ?_ ?_ ?_
    · intro x _
      by_cases h : arr_adjacent x.1 x.2
      · have h' : arr_adjacent x.2 x.1 := arr_adjacent_symm h
        simp [h, h']
        decide
      · have h' : ¬ arr_adjacent x.2 x.1 := fun h'' => h (arr_adjacent_symm h'')
        simp [h, h']
    · intro x _ hx hs
      have : x.1 = x.2 := by simpa [Prod.swap] using (congrArg Prod.fst hs).symm
      have hadj : arr_adjacent x.1 x.2 := by
        by_contra h; simp [h] at hx
      exact arr_adjacent_irrefl x.1 (this ▸ hadj)
    · intro x hx
      simp only [Finset.mem_product] at hx ⊢
      exact ⟨hx.2, hx.1⟩
    · intro x _; simp
  exact (ZMod.natCast_eq_zero_iff_even).mp h2

end Graph

end Arrangement.ThirdRowSpread
