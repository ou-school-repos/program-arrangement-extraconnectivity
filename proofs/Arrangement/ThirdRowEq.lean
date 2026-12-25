import Arrangement.ThirdRowSpread
import Arrangement.ThirdRowGrid

/-!
# Equality case of the slice-line bound

For an incidence set `M` with all row and column counts at most `a`, the slack of the
degree-square bound is exactly `∑ (a - r)(a - c) + ∑_{(I × J) \ M} r c`.
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowEq

open Finset Arrangement.ThirdRowSpread

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Exact slack of `slice_line_square_bound`. -/
theorem slack_identity (M : Finset (ι × κ)) (a : ℕ)
    (hr : ∀ s, rowCount M s ≤ a) (hc : ∀ y, colCount M y ≤ a) :
    a * ∑ p ∈ M, (rowCount M p.1 + colCount M p.2) +
      (∑ p ∈ M, (a - rowCount M p.1) * (a - colCount M p.2) +
        (M.card * M.card - ∑ p ∈ M, rowCount M p.1 * colCount M p.2)) =
      a ^ 2 * M.card + M.card * M.card := by
  have hle := sum_rowCol_le M
  have key : ∀ p ∈ M, a * (rowCount M p.1 + colCount M p.2) +
      (a - rowCount M p.1) * (a - colCount M p.2) = a ^ 2 + rowCount M p.1 * colCount M p.2 := by
    intro p _
    have h1 := hr p.1
    have h2 := hc p.2
    zify [h1, h2]
    ring
  have hsum : a * ∑ p ∈ M, (rowCount M p.1 + colCount M p.2) +
      ∑ p ∈ M, (a - rowCount M p.1) * (a - colCount M p.2) =
      a ^ 2 * M.card + ∑ p ∈ M, rowCount M p.1 * colCount M p.2 := by
    rw [mul_sum, ← sum_add_distrib, sum_congr rfl key, sum_add_distrib, sum_const, smul_eq_mul,
      mul_comm]
  omega

omit [DecidableEq ι] [DecidableEq κ] in
lemma rowCount_pos {M : Finset (ι × κ)} [DecidableEq ι] {s : ι} (hs : s ∈ M.image Prod.fst) :
    0 < rowCount M s := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
  exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩

omit [DecidableEq ι] [DecidableEq κ] in
lemma colCount_pos {M : Finset (ι × κ)} [DecidableEq κ] {y : κ} (hy : y ∈ M.image Prod.snd) :
    0 < colCount M y := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
  exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩

/-- Equality in the degree-square bound forces `M = I × J` and `(a - r)(a - c) = 0` on `M`. -/
theorem eq_structure (M : Finset (ι × κ)) (a : ℕ)
    (hr : ∀ s, rowCount M s ≤ a) (hc : ∀ y, colCount M y ≤ a)
    (heq : a * ∑ p ∈ M, (rowCount M p.1 + colCount M p.2) = a ^ 2 * M.card + M.card * M.card) :
    (∀ p ∈ M, (a - rowCount M p.1) * (a - colCount M p.2) = 0) ∧
      M = M.image Prod.fst ×ˢ M.image Prod.snd := by
  have hid := slack_identity M a hr hc
  have hle := sum_rowCol_le M
  have hB : ∑ p ∈ M, (a - rowCount M p.1) * (a - colCount M p.2) = 0 := by omega
  have hC : M.card * M.card - ∑ p ∈ M, rowCount M p.1 * colCount M p.2 = 0 := by omega
  refine ⟨fun p hp => sum_eq_zero_iff.mp hB p hp, ?_⟩
  have hsub : M ⊆ M.image Prod.fst ×ˢ M.image Prod.snd := fun p hp =>
    mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  have hfull : ∑ p ∈ M.image Prod.fst ×ˢ M.image Prod.snd, rowCount M p.1 * colCount M p.2 =
      M.card * M.card := by
    calc _ = (∑ s ∈ M.image Prod.fst, rowCount M s) * ∑ y ∈ M.image Prod.snd, colCount M y := by
          rw [sum_product, sum_mul_sum]
      _ = _ := by rw [sum_rowCount, sum_colCount]
  have hsd := sum_sdiff (f := fun p : ι × κ => rowCount M p.1 * colCount M p.2) hsub
  have hzero : ∑ p ∈ (M.image Prod.fst ×ˢ M.image Prod.snd) \ M,
      rowCount M p.1 * colCount M p.2 = 0 := by omega
  refine Finset.Subset.antisymm hsub fun p hp => ?_
  by_contra hpM
  have hps : p ∈ (M.image Prod.fst ×ˢ M.image Prod.snd) \ M := mem_sdiff.mpr ⟨hp, hpM⟩
  have h0 := sum_eq_zero_iff.mp hzero p hps
  obtain ⟨h1, h2⟩ := mem_product.mp hp
  have := Nat.mul_pos (rowCount_pos h1) (colCount_pos h2)
  omega


section Graph

open Arrangement Arrangement.EdgeSmall Arrangement.EdgeConnectivity
open scoped Classical

variable {n K : ℕ}

/-- Equality case of `inner2_le_slice_line`. -/
theorem slice_line_eq (S : Finset (ArrVertex n K)) (a : ℕ) (ha : 0 < a) (p q : Fin K)
    (hpq : p ≠ q)
    (hp : ∀ s : Fin n, (S.filter fun w => w.val p = s).card ≤ a)
    (hq : ∀ s : Fin n, (S.filter fun w => w.val q = s).card ≤ a)
    (heq : a * (inner2 S + 2 * S.card) = a ^ 2 * S.card + S.card * S.card) :
    (∀ v ∈ S, ∀ w ∈ S, v ≠ w → rowKey p v = rowKey p w → arr_adjacent v w) ∧
    ∃ (I : Finset (Fin n)) (J : Finset ({r : Fin K // r ≠ p} → Fin n)),
      (∀ v ∈ S, rowKey p v ∈ I ∧ colKey p v ∈ J) ∧
      (∀ s ∈ I, ∀ y ∈ J, ∃ v ∈ S, rowKey p v = s ∧ colKey p v = y) ∧
      (∀ v ∈ S, (a - (S.filter fun w => rowKey p w = rowKey p v).card) *
        (a - (S.filter fun w => colKey p w = colKey p v).card) = 0) := by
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
  have hZ := slice_line_square_bound M a hr hc
  have hsum : ∑ x ∈ M, (rowCount M x.1 + colCount M x.2) =
      ∑ v ∈ S, ((S.filter fun w => rowKey p w = rowKey p v).card +
        (S.filter fun w => colKey p w = colKey p v).card) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun v hv => by rw [hrow v hv, hcol v hv]
  have hsubG : ∀ v ∈ S, nbrs v ∩ S ⊆ ((S.filter fun w => rowKey p w = rowKey p v).erase v) ∪
      ((S.filter fun w => colKey p w = colKey p v).erase v) := by
    intro v hv w hw
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hw
    have hadj := mem_nbrs.mp h1
    have hne : w ≠ v := fun h => arr_adjacent_irrefl v (h ▸ hadj)
    rcases adj_row_or_col p hadj with h | h
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr
        ⟨h2, h.symm⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr
        ⟨h2, h.symm⟩⟩)
  have key : ∀ v ∈ S, (nbrs v ∩ S).card + 2 ≤ (S.filter fun w => rowKey p w = rowKey p v).card +
      (S.filter fun w => colKey p w = colKey p v).card := by
    intro v hv
    have hv1 : v ∈ S.filter fun w => rowKey p w = rowKey p v :=
      Finset.mem_filter.mpr ⟨hv, rfl⟩
    have hv2 : v ∈ S.filter fun w => colKey p w = colKey p v :=
      Finset.mem_filter.mpr ⟨hv, rfl⟩
    have := (Finset.card_le_card (hsubG v hv)).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem hv2] at this
    have p1 := Finset.card_pos.mpr ⟨v, hv1⟩
    have p2 := Finset.card_pos.mpr ⟨v, hv2⟩
    omega
  have hin : inner2 S + 2 * S.card ≤ ∑ v ∈ S, ((S.filter fun w => rowKey p w = rowKey p v).card +
        (S.filter fun w => colKey p w = colKey p v).card) := by
    unfold inner2
    calc ∑ v ∈ S, (nbrs v ∩ S).card + 2 * S.card
        = ∑ v ∈ S, ((nbrs v ∩ S).card + 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum key
  have hZ' := hZ
  rw [hsum, hMcard] at hZ'
  have h1 := Nat.mul_le_mul_left a hin
  have hSig : a * ∑ v ∈ S, ((S.filter fun w => rowKey p w = rowKey p v).card +
        (S.filter fun w => colKey p w = colKey p v).card) = a ^ 2 * S.card + S.card * S.card := by
    omega
  have hineq : inner2 S + 2 * S.card = ∑ v ∈ S, ((S.filter fun w => rowKey p w = rowKey p v).card +
        (S.filter fun w => colKey p w = colKey p v).card) :=
    Nat.eq_of_mul_eq_mul_left ha (by omega)
  have htight : ∀ v ∈ S, (nbrs v ∩ S).card + 2 = (S.filter fun w => rowKey p w = rowKey p v).card +
      (S.filter fun w => colKey p w = colKey p v).card := by
    have hsumeq : ∑ v ∈ S, ((nbrs v ∩ S).card + 2) = ∑ v ∈ S,
        ((S.filter fun w => rowKey p w = rowKey p v).card +
        (S.filter fun w => colKey p w = colKey p v).card) := by
      rw [← hineq]; unfold inner2
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; ring
    exact (Finset.sum_eq_sum_iff_of_le key).mp hsumeq
  refine ⟨?_, ?_⟩
  · intro v hv w hw hvw hrw
    have hv1 : v ∈ S.filter fun w => rowKey p w = rowKey p v :=
      Finset.mem_filter.mpr ⟨hv, rfl⟩
    have hv2 : v ∈ S.filter fun w => colKey p w = colKey p v :=
      Finset.mem_filter.mpr ⟨hv, rfl⟩
    have hU := (Finset.card_union_le ((S.filter fun w => rowKey p w = rowKey p v).erase v)
      ((S.filter fun w => colKey p w = colKey p v).erase v))
    rw [Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem hv2] at hU
    have p1 := Finset.card_pos.mpr ⟨v, hv1⟩
    have p2 := Finset.card_pos.mpr ⟨v, hv2⟩
    have ht := htight v hv
    have hEq := Finset.eq_of_subset_of_card_le (hsubG v hv) (by omega)
    have hwU : w ∈ ((S.filter fun w => rowKey p w = rowKey p v).erase v) ∪
        ((S.filter fun w => colKey p w = colKey p v).erase v) :=
      Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_filter.mpr
        ⟨hw, hrw.symm⟩⟩)
    rw [← hEq] at hwU
    exact mem_nbrs.mp (Finset.mem_inter.mp hwU).1
  · have hMeq : a * ∑ x ∈ M, (rowCount M x.1 + colCount M x.2) =
        a ^ 2 * M.card + M.card * M.card := by
      rw [hsum, hMcard]; exact hSig
    obtain ⟨hcell, hprod⟩ := Arrangement.ThirdRowEq.eq_structure M a hr hc hMeq
    refine ⟨M.image Prod.fst, M.image Prod.snd, ?_, ?_, ?_⟩
    · intro v hv
      have hvM : (rowKey p v, colKey p v) ∈ M := mem_image_of_mem _ hv
      exact ⟨mem_image_of_mem _ hvM, mem_image_of_mem _ hvM⟩
    · intro s hs y hy
      have : (s, y) ∈ M := by rw [hprod]; exact mem_product.mpr ⟨hs, hy⟩
      obtain ⟨v, hv, hvk⟩ := mem_image.mp this
      exact ⟨v, hv, congrArg Prod.fst hvk, congrArg Prod.snd hvk⟩
    · intro v hv
      have hvM : (rowKey p v, colKey p v) ∈ M := mem_image_of_mem _ hv
      have := hcell _ hvM
      simpa only [hrow v hv, hcol v hv] using this

end Graph

end Arrangement.ThirdRowEq
