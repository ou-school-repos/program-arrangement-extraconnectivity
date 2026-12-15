import Arrangement.A72NeighborhoodResearch
import Arrangement.SliceAbsorptionResearch
import Arrangement.A94StateUniquenessResearch
import Arrangement.A105SliceClosureResearch
import Mathlib.Tactic
import Mathlib.Data.Fintype.Fin

namespace Arrangement
open Finset
noncomputable section
open Classical

lemma sliceBoundary_empty83 {n k : ℕ} (s : Fin n) :
    sliceBoundary (k := k) s ∅ = ∅ := by
  ext w
  simp [sliceBoundary]

local notation "V72'" => ArrVertex 7 2

def dummy72' : V72' :=
  ⟨fun i => if i = (⟨0, by decide⟩ : Fin 2) then ⟨0, by decide⟩ else ⟨1, by decide⟩, by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp at hpq ⊢⟩

lemma removeWord_mem_restrictFinset83 {m k : ℕ} (s : Fin (m + 1))
    (Q : Finset (ArrVertex (m + 1) k)) (hQ : ∀ q ∈ Q, Avoids s q)
    {q : ArrVertex (m + 1) k} (hq : q ∈ Q) :
    removeWord s q (hQ q hq) ∈ restrictFinset s Q hQ := by
  unfold restrictFinset
  rw [Finset.mem_image]
  exact ⟨⟨q, hq⟩, by simp, rfl⟩

lemma exists_of_mem_restrictFinset83 {m k : ℕ} (s : Fin (m + 1))
    (Q : Finset (ArrVertex (m + 1) k)) (hQ : ∀ q ∈ Q, Avoids s q)
    {x : ArrVertex m k} (hx : x ∈ restrictFinset s Q hQ) :
    ∃ q, ∃ hq : q ∈ Q, removeWord s q (hQ q hq) = x := by
  unfold restrictFinset at hx
  rw [Finset.mem_image] at hx
  obtain ⟨q, hq, hqx⟩ := hx
  exact ⟨q.1, q.2, hqx⟩

lemma sum_fin8_eq_two_add (s0 s1 : Fin 8) (hs : s0 ≠ s1)
    (f : Fin 8 → ℕ) (c : ℕ)
    (hother : ∀ s : Fin 8, s ≠ s0 → s ≠ s1 → f s = c) :
    ∑ s : Fin 8, f s = f s0 + f s1 + 6 * c := by
  let U : Finset (Fin 8) := Finset.univ
  have h1 : ∑ s ∈ U, f s = f s0 + ∑ s ∈ U.erase s0, f s := by
    rw [← Finset.add_sum_erase U f (Finset.mem_univ s0)]
  have hs1mem : s1 ∈ U.erase s0 := by
    rw [Finset.mem_erase]
    exact ⟨Ne.symm hs, Finset.mem_univ s1⟩
  have h2 : ∑ s ∈ U.erase s0, f s =
      f s1 + ∑ s ∈ (U.erase s0).erase s1, f s := by
    rw [← Finset.add_sum_erase (U.erase s0) f hs1mem]
  let R := (U.erase s0).erase s1
  have hRcard : R.card = 6 := by
    dsimp only [R, U]
    rw [Finset.card_erase_of_mem hs1mem]
    have hs0mem : s0 ∈ (Finset.univ : Finset (Fin 8)) := Finset.mem_univ s0
    rw [Finset.card_erase_of_mem hs0mem]
    simp
  have hRsum : ∑ s ∈ R, f s = 6 * c := by
    have hconst : ∑ s ∈ R, f s = ∑ _s ∈ R, c := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_erase, Finset.mem_erase] at hs
      exact hother s hs.2.1 hs.1
    rw [hconst, Finset.sum_const, hRcard]
    simp [Nat.mul_comm]
  calc
    ∑ s : Fin 8, f s = ∑ s ∈ U, f s := by rfl
    _ = f s0 + ∑ s ∈ U.erase s0, f s := h1
    _ = f s0 + (f s1 + ∑ s ∈ R, f s) := by rw [h2]
    _ = f s0 + f s1 + 6 * c := by rw [hRsum]; omega

/-- Data extracted from a `(4,1)` sorted slice partition in `A(8,3)`. -/
lemma exists_slice_sizes_4_1
    (S : Finset (ArrVertex 8 3)) (hS : S.card = 5)
    (hpart : sortedSliceList 7 (fun s : Fin 8 => (sliceAt S s).card) =
      [4, 1, 0, 0, 0, 0, 0, 0]) :
    ∃ s0 s1 : Fin 8,
      s0 ≠ s1 ∧ (sliceAt S s0).card = 4 ∧ (sliceAt S s1).card = 1 ∧
      (∀ s : Fin 8, s ≠ s0 → s ≠ s1 → (sliceAt S s).card = 0) := by
  let a : Fin 8 → ℕ := fun s => (sliceAt S s).card
  have hsum : ∑ s, a s = 5 := by
    dsimp only [a]
    rw [sum_sliceAt_card, hS]
  have h4mem : (4 : ℕ) ∈ sortedSliceList 7 a := by
    rw [hpart]; simp
  rw [mem_sortedSliceList_iff] at h4mem
  obtain ⟨s0, hs0⟩ := h4mem
  have h1mem : (1 : ℕ) ∈ sortedSliceList 7 a := by
    rw [hpart]; simp
  rw [mem_sortedSliceList_iff] at h1mem
  obtain ⟨s1, hs1⟩ := h1mem
  have hs01 : s0 ≠ s1 := by
    intro h
    rw [h] at hs0
    omega
  have hsumErase0 : ∑ s ∈ (Finset.univ : Finset (Fin 8)).erase s0, a s = 1 := by
    have h := Finset.add_sum_erase (Finset.univ : Finset (Fin 8)) a
      (Finset.mem_univ s0)
    have h' : a s0 + ∑ s ∈ (Finset.univ : Finset (Fin 8)).erase s0, a s =
        ∑ s : Fin 8, a s := h
    rw [hsum] at h'
    omega
  have hsumErase01 : ∑ s ∈ ((Finset.univ : Finset (Fin 8)).erase s0).erase s1, a s = 0 := by
    have hs1mem : s1 ∈ (Finset.univ : Finset (Fin 8)).erase s0 := by
      rw [Finset.mem_erase]; exact ⟨Ne.symm hs01, Finset.mem_univ _⟩
    have h := Finset.add_sum_erase ((Finset.univ : Finset (Fin 8)).erase s0) a hs1mem
    have h' : a s1 + ∑ s ∈ ((Finset.univ : Finset (Fin 8)).erase s0).erase s1, a s =
        ∑ s ∈ (Finset.univ : Finset (Fin 8)).erase s0, a s := h
    rw [hs1, hsumErase0] at h'
    omega
  refine ⟨s0, s1, hs01, hs0, hs1, ?_⟩
  intro s hs0ne hs1ne
  have hsR : s ∈ ((Finset.univ : Finset (Fin 8)).erase s0).erase s1 := by
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨hs1ne, hs0ne, Finset.mem_univ _⟩
  have hle : a s ≤ ∑ t ∈ ((Finset.univ : Finset (Fin 8)).erase s0).erase s1, a t :=
    Finset.single_le_sum (fun t _ => Nat.zero_le _) hsR
  dsimp only [a] at hle hsumErase01 ⊢
  omega

lemma large_slice_cap_zero
    (S : Finset (ArrVertex 8 3)) (s0 : Fin 8)
    (hPeq : projectionPool S = sliceAt S s0) :
    (sliceBoundary s0 (sliceAt S s0) ∩ projectionPool S).card = 0 := by
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [Finset.mem_inter] at hx
  have hxb := mem_sliceBoundary_iff.mp hx.1
  have hxpool : x ∈ projectionPool S := hx.2
  rw [hPeq] at hxpool
  exact hxb.2.1 hxpool

/-- Boundary cap for a singleton slice in `A(8,3)` when all vertices of the
restricted largest slice have internal degree at most 2. -/
lemma singleton_slice_cap_le_two
    (S : Finset (ArrVertex 8 3)) (hS : S.card = 5)
    (s0 s : Fin 8) (hs0s : s0 ≠ s)
    (hcard0 : (sliceAt S s0).card = 4)
    (hP4 : (projectionPool S).card = 4)
    (hmax : ∀ v ∈ restrictFinset s0 (sliceAt S s0)
      (fun q hq => sliceAt_avoids S s0 hq),
      ((restrictFinset s0 (sliceAt S s0)
        (fun q hq => sliceAt_avoids S s0 hq)).filter
          (fun w => arr_adjacent v w)).card ≤ 2) :
    (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card ≤ 2 := by
  let Q0 := sliceAt S s0
  let hQ0avoid : ∀ q ∈ Q0, Avoids s0 q :=
    fun q hq => sliceAt_avoids S s0 hq
  let Q := restrictFinset s0 Q0 hQ0avoid
  have hQeqPool : Q0 = projectionPool S := by
    apply Finset.eq_of_subset_of_card_le (sliceAt_subset_pool S s0)
    rw [hcard0, hP4]
  let Qs := sliceAt S s
  by_cases hs0card : Qs.card = 0
  · have hQsEmpty : Qs = ∅ := Finset.card_eq_zero.mp hs0card
    have hBempty : sliceBoundary s Qs = ∅ := by
      rw [hQsEmpty, sliceBoundary_empty83]
    rw [hBempty]
    simp
  · have hsum : ∑ t : Fin 8, (sliceAt S t).card = 5 := by
      rw [sum_sliceAt_card, hS]
    have hrest : ∑ t ∈ (Finset.univ : Finset (Fin 8)).erase s0,
        (sliceAt S t).card = 1 := by
      have h := Finset.add_sum_erase (Finset.univ : Finset (Fin 8))
        (fun t => (sliceAt S t).card) (Finset.mem_univ s0)
      have h' : (sliceAt S s0).card +
          ∑ t ∈ (Finset.univ : Finset (Fin 8)).erase s0, (sliceAt S t).card =
          ∑ t : Fin 8, (sliceAt S t).card := h
      rw [hsum, hcard0] at h'
      omega
    have hsle1 : (sliceAt S s).card ≤ 1 := by
      have hsmem : s ∈ (Finset.univ : Finset (Fin 8)).erase s0 := by
        rw [Finset.mem_erase]; exact ⟨Ne.symm hs0s, Finset.mem_univ _⟩
      have hle := Finset.single_le_sum (fun t _ => Nat.zero_le _) hsmem
        (s := (Finset.univ : Finset (Fin 8)).erase s0)
        (f := fun t => (sliceAt S t).card)
      omega
    have hscard1 : (sliceAt S s).card = 1 := by
      have hpos : 0 < (sliceAt S s).card := by
        apply Nat.pos_of_ne_zero
        intro hzero
        apply hs0card
        dsimp only [Qs]
        exact hzero
      omega
    obtain ⟨q, hQsEq⟩ := Finset.card_eq_one.mp hscard1
    have hqQs : q ∈ Qs := by
      dsimp only [Qs]
      rw [hQsEq]
      simp
    have hqavoid_s : Avoids s q := sliceAt_avoids S s hqQs
    have hqPool : q ∈ projectionPool S := sliceAt_subset_pool S s hqQs
    have hqQ0 : q ∈ Q0 := by rw [hQeqPool]; exact hqPool
    have hqavoid0 : Avoids s0 q := sliceAt_avoids S s0 hqQ0
    let w : V72 := removeWord s0 q hqavoid0
    have hwQ : w ∈ Q := removeWord_mem_restrictFinset83 s0 Q0 hQ0avoid hqQ0
    have hmap_le : (sliceBoundary s Qs ∩ projectionPool S).card ≤
        (Q.filter (fun u => arr_adjacent w u)).card := by
      let dummy : V72 := dummy72' 
      let f : ArrVertex 8 2 → V72 := fun x =>
        if h : Avoids s0 x then removeWord s0 x h else dummy
      apply Finset.card_le_card_of_injOn f
      · intro x hx
        have hxI := Finset.mem_inter.mp hx
        have hxB : x ∈ sliceBoundary s Qs := hxI.1
        have hxPool : x ∈ projectionPool S := hxI.2
        have hxQ0 : x ∈ Q0 := by rw [hQeqPool]; exact hxPool
        have hxavoid0 : Avoids s0 x := sliceAt_avoids S s0 hxQ0
        have hx'Q : f x ∈ Q := by
          dsimp only [f]
          rw [dif_pos hxavoid0]
          exact removeWord_mem_restrictFinset83 s0 Q0 hQ0avoid hxQ0
        have hxBdata := mem_sliceBoundary_iff.mp hxB
        obtain ⟨b, hbQs, hbadj⟩ := hxBdata.2.2
        have hbq : b = q := by
          dsimp only [Qs] at hbQs
          rw [hQsEq] at hbQs
          exact Finset.mem_singleton.mp hbQs
        have hvadj : arr_adjacent q x := by
          rw [hbq] at hbadj
          exact hbadj
        have hxadj : arr_adjacent w (removeWord s0 x hxavoid0) := by
          have h := (arr_adjacent_avoidEquiv s0 q x hqavoid0 hxavoid0).mpr hvadj
          simpa [w] using h
        change f x ∈ Q.filter (fun u => arr_adjacent w u)
        apply Finset.mem_filter.mpr
        refine ⟨hx'Q, ?_⟩
        dsimp only [f]
        rw [dif_pos hxavoid0]
        exact hxadj
      · intro x hx y hy heq
        have hxI := Finset.mem_inter.mp hx
        have hyI := Finset.mem_inter.mp hy
        have hxPool : x ∈ projectionPool S := hxI.2
        have hyPool : y ∈ projectionPool S := hyI.2
        have hxavoid0 : Avoids s0 x := by
          have hxQ0 : x ∈ Q0 := by rw [hQeqPool]; exact hxPool
          exact sliceAt_avoids S s0 hxQ0
        have hyavoid0 : Avoids s0 y := by
          have hyQ0 : y ∈ Q0 := by rw [hQeqPool]; exact hyPool
          exact sliceAt_avoids S s0 hyQ0
        dsimp only [f] at heq
        rw [dif_pos hxavoid0, dif_pos hyavoid0] at heq
        calc
          x = addWord s0 (removeWord s0 x hxavoid0) :=
            (addWord_removeWord s0 x hxavoid0).symm
          _ = addWord s0 (removeWord s0 y hyavoid0) := by rw [heq]
          _ = y := addWord_removeWord s0 y hyavoid0
    exact hmap_le.trans (hmax w hwQ)

/-- Special closure of the `(4,1), P=4` slice state in `A(8,3)`: at least `43`
external neighbours. -/
theorem A83_state_4_1_P4_ge_43
    (S : Finset (ArrVertex 8 3)) (hS : S.card = 5)
    (hpart : sortedSliceList 7 (fun s : Fin 8 => (sliceAt S s).card) =
      [4, 1, 0, 0, 0, 0, 0, 0])
    (hP4 : (projectionPool S).card = 4) :
    43 ≤ external_neighbors S := by
  obtain ⟨s0, s1, hs01, hs0card, hs1card, hothers⟩ :=
    exists_slice_sizes_4_1 S hS hpart
  have hs0ne : sliceAt S s0 ≠ ∅ := by
    intro h; rw [h] at hs0card; simp at hs0card
  have hs1ne : sliceAt S s1 ≠ ∅ := by
    intro h; rw [h] at hs1card; simp at hs1card
  let Q0 := sliceAt S s0
  let hQ0avoid : ∀ q ∈ Q0, Avoids s0 q :=
    fun q hq => sliceAt_avoids S s0 hq
  let Q := restrictFinset s0 Q0 hQ0avoid
  have hQcard : Q.card = 4 := by
    dsimp only [Q]
    rw [card_restrictFinset, hs0card]
  have hPeq : projectionPool S = sliceAt S s0 := by
    apply (Finset.eq_of_subset_of_card_le (sliceAt_subset_pool S s0) ?_).symm
    rw [hs0card, hP4]
  by_cases hmax : ∀ v ∈ Q,
      (Q.filter (fun w => arr_adjacent v w)).card ≤ 2
  · let cap : Fin 8 → ℕ := fun s => if s = s0 then 0 else 2
    have hcap : ∀ s : Fin 8,
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card ≤ cap s := by
      intro s
      dsimp only [cap]
      by_cases hss0 : s = s0
      · subst s
        simp only [ite_true]
        exact le_of_eq (large_slice_cap_zero S s0 hPeq)
      · simp only [hss0, ite_false]
        exact singleton_slice_cap_le_two S hS s0 s (Ne.symm hss0)
          hs0card hP4 hmax
    have hφ : ∀ s : Fin 8, 0 < (sliceAt S s).card →
        phi72 (sliceAt S s).card ≤ (sliceBoundary s (sliceAt S s)).card := by
      intro s hpos
      exact (phi72_sound _ hpos).trans
        (profile_le_sliceBoundary s (sliceAt S s)
          (fun q hq => sliceAt_avoids S s hq))
    have hbound := cappedBoundLabel_le_external_neighbors_of_slice_bound
      (N := 7) (K := 2) (R := 5) (P := 4) S hS hP4.symm phi72 hφ cap hcap
    let a : Fin 8 → ℕ := fun s => (sliceAt S s).card
    let base : Fin 8 → ℕ := fun s =>
      slice_residual_base
        (if a s = 0 then 0 else phi72 (a s)) 4 (a s) (cap s)
    have hbaseSum : 24 ≤ ∑ s : Fin 8, base s := by
      have hsplit := sum_fin8_eq_two_add s0 s1 hs01 base 0 (by
        intro s hs0ne hs1ne
        have hz : a s = 0 := hothers s hs0ne hs1ne
        dsimp only [base, cap]
        rw [hz]
        simp [slice_residual_base, hs0ne])
      rw [hsplit]
      have hbase0 : base s0 = 16 := by
        simp [base, a, cap, hs0card, hs0ne, slice_residual_base, phi72]
      have hbase1 : base s1 = 8 := by
        have hs10 : s1 ≠ s0 := Ne.symm hs01
        simp [base, a, cap, hs1card, hs1ne, hs10, slice_residual_base, phi72]
      rw [hbase0, hbase1]
    have hval : 43 ≤ cappedBoundLabel 7 2 5 4
        (fun s : Fin 8 => (sliceAt S s).card) phi72 cap := by
      unfold cappedBoundLabel
      dsimp only
      change 43 ≤ (7 + 1 - 2) * 4 - 5 +
        (∑ s : Fin 8, base s) +
        max 0 (2 * 4 - ∑ s : Fin 8,
          slice_residual_useful
            (if (sliceAt S s).card = 0 then 0 else phi72 (sliceAt S s).card)
            4 ((sliceAt S s).card)
            (slice_residual_base
              (if (sliceAt S s).card = 0 then 0 else phi72 (sliceAt S s).card)
              4 ((sliceAt S s).card) (cap s)))
      omega
    exact hval.trans hbound
  · push_neg at hmax
    obtain ⟨v, hvQ, hvdeg_not⟩ := hmax
    have hvdeg : 3 ≤ (Q.filter (fun w => arr_adjacent v w)).card := by omega
    have hQout : 20 ≤ external_neighbors Q :=
      A72_four_set_degree_ge3_boundary_ge_20 Q hQcard v hvQ hvdeg
    have hsliceQ0 : 20 ≤ (sliceBoundary s0 Q0).card := by
      rw [sliceBoundary_card_eq_external_neighbors_restrict s0 Q0 hQ0avoid]
      exact hQout
    let φ' : ℕ → ℕ := fun n => if n = 4 then 20 else phi72 n
    let cap : Fin 8 → ℕ := fun s => if s = s0 then 0 else 4
    have hcap : ∀ s : Fin 8,
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card ≤ cap s := by
      intro s
      dsimp only [cap]
      by_cases hss0 : s = s0
      · subst s
        simp only [ite_true]
        exact le_of_eq (large_slice_cap_zero S s0 hPeq)
      · simp only [hss0, ite_false]
        calc
          (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card
              ≤ (projectionPool S).card :=
            Finset.card_le_card (Finset.inter_subset_right)
          _ = 4 := hP4
    have hφ' : ∀ s : Fin 8, 0 < (sliceAt S s).card →
        φ' (sliceAt S s).card ≤ (sliceBoundary s (sliceAt S s)).card := by
      intro s hpos
      by_cases hss0 : s = s0
      · subst s
        dsimp only [φ']
        rw [hs0card]
        simp only [show (4 : ℕ) = 4 by rfl, ite_true]
        exact hsliceQ0
      · have hs_card1 : (sliceAt S s).card = 1 := by
          have hpos1 : 1 ≤ (sliceAt S s).card := hpos
          by_contra hne
          have hne1 : (sliceAt S s).card ≠ 1 := hne
          have hz : (sliceAt S s).card = 0 := by
            by_contra hz0
            have hspos : 0 < (sliceAt S s).card := Nat.pos_of_ne_zero hz0
            -- use sum rest bound to show card ≤ 1
            have hsum : ∑ t : Fin 8, (sliceAt S t).card = 5 := by
              rw [sum_sliceAt_card, hS]
            have hrest : ∑ t ∈ (Finset.univ : Finset (Fin 8)).erase s0,
                (sliceAt S t).card = 1 := by
              have h := Finset.add_sum_erase (Finset.univ : Finset (Fin 8))
                (fun t => (sliceAt S t).card) (Finset.mem_univ s0)
              have h' : (sliceAt S s0).card +
                  ∑ t ∈ (Finset.univ : Finset (Fin 8)).erase s0,
                    (sliceAt S t).card = ∑ t : Fin 8, (sliceAt S t).card := h
              rw [hsum, hs0card] at h'
              omega
            have hsmem : s ∈ (Finset.univ : Finset (Fin 8)).erase s0 := by
              rw [Finset.mem_erase]; exact ⟨hss0, Finset.mem_univ _⟩
            have hle := Finset.single_le_sum (fun t _ => Nat.zero_le _) hsmem
              (s := (Finset.univ : Finset (Fin 8)).erase s0)
              (f := fun t => (sliceAt S t).card)
            omega
          omega
        have hs_s1 : s = s1 := by
          by_contra hne
          have hz := hothers s hss0 hne
          omega
        subst s
        dsimp only [φ']
        rw [hs1card]
        simp only [show (1 : ℕ) ≠ 4 by decide, ite_false]
        have hp : phi72 1 ≤ boundary_profile 1 7 2 :=
          phi72_sound 1 (by decide)
        have hprof' := profile_le_sliceBoundary s1 (sliceAt S s1)
          (fun q hq => sliceAt_avoids S s1 hq)
        rw [hs1card] at hprof'
        exact hp.trans hprof'
    have hbound := cappedBoundLabel_le_external_neighbors_of_slice_bound
      (N := 7) (K := 2) (R := 5) (P := 4) S hS hP4.symm φ' hφ' cap hcap
    let a : Fin 8 → ℕ := fun s => (sliceAt S s).card
    let base : Fin 8 → ℕ := fun s =>
      slice_residual_base
        (if a s = 0 then 0 else φ' (a s)) 4 (a s) (cap s)
    have hbaseSum : 27 ≤ ∑ s : Fin 8, base s := by
      have hsplit := sum_fin8_eq_two_add s0 s1 hs01 base 0 (by
        intro s hs0ne hs1ne
        have hz : a s = 0 := hothers s hs0ne hs1ne
        dsimp only [base, cap]
        rw [hz]
        simp [slice_residual_base, hs0ne])
      rw [hsplit]
      have hbase0 : base s0 = 20 := by
        simp [base, a, cap, φ', hs0card, hs0ne, slice_residual_base, phi72]
      have hbase1 : base s1 = 7 := by
        have hs10 : s1 ≠ s0 := Ne.symm hs01
        simp [base, a, cap, φ', hs1card, hs1ne, hs10, slice_residual_base, phi72]
      rw [hbase0, hbase1]
    have hval : 43 ≤ cappedBoundLabel 7 2 5 4
        (fun s : Fin 8 => (sliceAt S s).card) φ' cap := by
      unfold cappedBoundLabel
      dsimp only
      change 43 ≤ (7 + 1 - 2) * 4 - 5 +
        (∑ s : Fin 8, base s) +
        max 0 (2 * 4 - ∑ s : Fin 8,
          slice_residual_useful
            (if (sliceAt S s).card = 0 then 0 else φ' (sliceAt S s).card)
            4 ((sliceAt S s).card)
            (slice_residual_base
              (if (sliceAt S s).card = 0 then 0 else φ' (sliceAt S s).card)
              4 ((sliceAt S s).card) (cap s)))
      omega
    exact hval.trans hbound


def target83five : List ℕ := [4, 1, 0, 0, 0, 0, 0, 0]

def check83fiveExcept : Bool :=
  (sortedLists 5 8 5).all fun l =>
    (List.range 6).all fun P =>
      (!listLeP l P) ||
      (decide (l = target83five) && decide (P = 4)) ||
      decide (43 ≤ plainBoundListFull 7 2 5 P l phi72)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma check83fiveExcept_true : check83fiveExcept = true := by decide

/-- Every 5-point subset of `A(8,3)` has at least `43` external neighbours. -/
theorem A83_five_set_ge_43 (S : Finset (ArrVertex 8 3)) (hS : S.card = 5) :
    43 ≤ external_neighbors S := by
  let P := (projectionPool S).card
  let a : Fin 8 → ℕ := fun s => (sliceAt S s).card
  have hsumA : (∑ s, a s) = 5 := by
    dsimp only [a]
    rw [sum_sliceAt_card, hS]
  have hmaxA : ∀ s, a s ≤ 5 := by
    intro s
    dsimp only [a]
    calc
      (sliceAt S s).card ≤ (S.filter (fun v => lastSym v = s)).card := by
        unfold sliceAt
        exact Finset.card_image_le
      _ ≤ S.card := Finset.card_filter_le _ _
      _ = 5 := hS
  have hmemList : sortedSliceList 7 a ∈ sortedLists 5 8 5 :=
    sortedSliceList_mem 7 5 a hsumA hmaxA
  have hPle5 : P ≤ 5 := by
    dsimp only [P, projectionPool]
    exact (Finset.card_image_le (s := S) (f := projLast)).trans_eq hS
  have hPmem : P ∈ List.range 6 := by
    rw [List.mem_range]
    omega
  have hleP : listLeP (sortedSliceList 7 a) P = true := by
    rw [listLeP_eq_true_iff]
    intro x hx
    rw [mem_sortedSliceList_iff] at hx
    obtain ⟨s, rfl⟩ := hx
    dsimp only [P, a]
    exact Finset.card_le_card (sliceAt_subset_pool S s)
  have hall := List.all_eq_true.mp check83fiveExcept_true
  have hrow := hall (sortedSliceList 7 a) hmemList
  have hrow2 := List.all_eq_true.mp hrow P hPmem
  have hguard : (!listLeP (sortedSliceList 7 a) P) = false := by
    simp [hleP]
  have hrow2' : ((decide (sortedSliceList 7 a = target83five) && decide (P = 4)) ||
      decide (43 ≤ plainBoundListFull 7 2 5 P (sortedSliceList 7 a) phi72)) = true := by
    simpa [hguard, Bool.false_or] using hrow2
  by_cases hspecial : sortedSliceList 7 a = target83five ∧ P = 4
  · obtain ⟨hlist, hP4⟩ := hspecial
    dsimp only [P] at hP4
    exact A83_state_4_1_P4_ge_43 S hS hlist hP4
  · have hdec43 : 43 ≤ plainBoundListFull 7 2 5 P (sortedSliceList 7 a) phi72 := by
      by_cases hleft : (decide (sortedSliceList 7 a = target83five) &&
          decide (P = 4)) = true
      · have hboth : decide (sortedSliceList 7 a = target83five) = true ∧
            decide (P = 4) = true := by simpa using hleft
        exact False.elim (hspecial
          ⟨of_decide_eq_true hboth.1, of_decide_eq_true hboth.2⟩)
      · have hright : decide (43 ≤
            plainBoundListFull 7 2 5 P (sortedSliceList 7 a) phi72) = true := by
          cases hR : decide (43 ≤
              plainBoundListFull 7 2 5 P (sortedSliceList 7 a) phi72)
          · simp [hleft, hR] at hrow2'
          · rfl
        exact of_decide_eq_true hright
    have hplain_eq : plainBound 7 2 5 P a phi72 =
        plainBoundListFull 7 2 5 P (sortedSliceList 7 a) phi72 := by
      rw [plainBound_eq_listFull]
      exact (plainBoundListFull_perm 7 2 5 P phi72 (sortedSliceList_perm 7 a)).symm
    have hplain := plainBound_le_external_neighbors (N := 7) (K := 2) (R := 5)
      (P := P) S hS rfl phi72 (by
        intro x hx
        exact phi72_sound x hx)
    rw [hplain_eq] at hplain
    exact hdec43.trans hplain

theorem profile_83_five_ge_43 : 43 ≤ boundary_profile 5 8 3 := by
  have hcard : Fintype.card (ArrVertex 8 3) = 336 := by
    set_option maxRecDepth 10000 in
    decide
  have hex : ∃ V : Finset (ArrVertex 8 3), V.card = 5 :=
    exists_card_arrVertex_of_le (by rw [hcard]; norm_num)
  obtain ⟨S, hS, hprof⟩ := boundary_profile_attained hex
  have hge := A83_five_set_ge_43 S hS
  rw [hprof] at hge
  exact hge


lemma sum_fin8_eq_three_add (s0 s1 s2 : Fin 8)
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2)
    (f : Fin 8 → ℕ) (c : ℕ)
    (hother : ∀ s : Fin 8, s ≠ s0 → s ≠ s1 → s ≠ s2 → f s = c) :
    ∑ s : Fin 8, f s = f s0 + f s1 + f s2 + 5 * c := by
  let U : Finset (Fin 8) := Finset.univ
  have h1 : ∑ s ∈ U, f s = f s0 + ∑ s ∈ U.erase s0, f s := by
    rw [← Finset.add_sum_erase U f (Finset.mem_univ s0)]
  have hs1mem : s1 ∈ U.erase s0 := by
    rw [Finset.mem_erase]; exact ⟨h01.symm, Finset.mem_univ s1⟩
  have h2 : ∑ s ∈ U.erase s0, f s =
      f s1 + ∑ s ∈ (U.erase s0).erase s1, f s := by
    rw [← Finset.add_sum_erase (U.erase s0) f hs1mem]
  let U2 := (U.erase s0).erase s1
  have hs2mem : s2 ∈ U2 := by
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨h12.symm, h02.symm, Finset.mem_univ s2⟩
  have h3 : ∑ s ∈ U2, f s = f s2 + ∑ s ∈ U2.erase s2, f s := by
    rw [← Finset.add_sum_erase U2 f hs2mem]
  let R := U2.erase s2
  have hRcard : R.card = 5 := by
    dsimp only [R, U2, U]
    rw [Finset.card_erase_of_mem hs2mem]
    have hs1mem' : s1 ∈ (Finset.univ : Finset (Fin 8)).erase s0 := hs1mem
    rw [Finset.card_erase_of_mem hs1mem']
    have hs0mem : s0 ∈ (Finset.univ : Finset (Fin 8)) := Finset.mem_univ s0
    rw [Finset.card_erase_of_mem hs0mem]
    simp
  have hRsum : ∑ s ∈ R, f s = 5 * c := by
    have hconst : ∑ s ∈ R, f s = ∑ _s ∈ R, c := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hs
      exact hother s hs.2.2.1 hs.2.1 hs.1
    rw [hconst, Finset.sum_const, hRcard]
    simp [Nat.mul_comm]
  calc
    ∑ s : Fin 8, f s = ∑ s ∈ U, f s := by rfl
    _ = f s0 + ∑ s ∈ U.erase s0, f s := h1
    _ = f s0 + (f s1 + ∑ s ∈ U2, f s) := by rw [h2]
    _ = f s0 + (f s1 + (f s2 + ∑ s ∈ R, f s)) := by rw [h3]
    _ = f s0 + f s1 + f s2 + 5 * c := by rw [hRsum]; omega

/-- Data extracted from a `(4,4,1)` sorted slice partition in `A(8,3)`. -/
lemma exists_slice_sizes_4_4_1
    (S : Finset (ArrVertex 8 3)) (hS : S.card = 9)
    (hpart : sortedSliceList 7 (fun s : Fin 8 => (sliceAt S s).card) =
      [4, 4, 1, 0, 0, 0, 0, 0]) :
    ∃ s0 s1 s2 : Fin 8,
      s0 ≠ s1 ∧ s0 ≠ s2 ∧ s1 ≠ s2 ∧
      (sliceAt S s0).card = 4 ∧ (sliceAt S s1).card = 4 ∧
      (sliceAt S s2).card = 1 ∧
      (∀ s : Fin 8, s ≠ s0 → s ≠ s1 → s ≠ s2 →
        (sliceAt S s).card = 0) := by
  let a : Fin 8 → ℕ := fun s => (sliceAt S s).card
  have hsum : ∑ s, a s = 9 := by
    dsimp only [a]
    rw [sum_sliceAt_card, hS]
  have h4countList : List.count (4 : ℕ) (sortedSliceList 7 a) = 2 := by
    rw [hpart]; decide
  have h4count : List.count (4 : ℕ) (List.ofFn a) = 2 := by
    rw [← (sortedSliceList_perm 7 a).count_eq]
    exact h4countList
  rw [List.count_ofFn] at h4count
  have hfilter4 : (Finset.univ.filter (fun s : Fin 8 => a s = 4)).card = 2 := by
    simpa using h4count
  obtain ⟨s0, s1, hs01, hset4⟩ := Finset.card_eq_two.mp hfilter4
  have hs0mem : s0 ∈ Finset.univ.filter (fun s : Fin 8 => a s = 4) := by
    rw [hset4]; simp
  have hs1mem : s1 ∈ Finset.univ.filter (fun s : Fin 8 => a s = 4) := by
    rw [hset4]; simp
  have hs0 : a s0 = 4 := (Finset.mem_filter.mp hs0mem).2
  have hs1 : a s1 = 4 := (Finset.mem_filter.mp hs1mem).2
  have h1countList : List.count (1 : ℕ) (sortedSliceList 7 a) = 1 := by
    rw [hpart]; decide
  have h1count : List.count (1 : ℕ) (List.ofFn a) = 1 := by
    rw [← (sortedSliceList_perm 7 a).count_eq]
    exact h1countList
  rw [List.count_ofFn] at h1count
  have hfilter1 : (Finset.univ.filter (fun s : Fin 8 => a s = 1)).card = 1 := by
    simpa using h1count
  obtain ⟨s2, hset1⟩ := Finset.card_eq_one.mp hfilter1
  have hs2mem : s2 ∈ Finset.univ.filter (fun s : Fin 8 => a s = 1) := by
    rw [hset1]; simp
  have hs2 : a s2 = 1 := (Finset.mem_filter.mp hs2mem).2
  have hs02 : s0 ≠ s2 := by intro h; rw [h] at hs0; omega
  have hs12 : s1 ≠ s2 := by intro h; rw [h] at hs1; omega
  -- sum on remaining five labels is 0
  have hsumRest : ∑ s ∈ ((Finset.univ : Finset (Fin 8)).erase s0 |>.erase s1 |>.erase s2), a s = 0 := by
    let U : Finset (Fin 8) := Finset.univ
    have h1 : ∑ s ∈ U, a s = a s0 + ∑ s ∈ U.erase s0, a s := by
      rw [← Finset.add_sum_erase U a (Finset.mem_univ s0)]
    have hs1mem : s1 ∈ U.erase s0 := by
      rw [Finset.mem_erase]; exact ⟨hs01.symm, Finset.mem_univ s1⟩
    have h2 : ∑ s ∈ U.erase s0, a s = a s1 + ∑ s ∈ (U.erase s0).erase s1, a s := by
      rw [← Finset.add_sum_erase (U.erase s0) a hs1mem]
    let U2 := (U.erase s0).erase s1
    have hs2mem : s2 ∈ U2 := by
      rw [Finset.mem_erase, Finset.mem_erase]
      exact ⟨hs12.symm, hs02.symm, Finset.mem_univ s2⟩
    have h3 : ∑ s ∈ U2, a s = a s2 + ∑ s ∈ U2.erase s2, a s := by
      rw [← Finset.add_sum_erase U2 a hs2mem]
    have htotal : a s0 + (a s1 + (a s2 + ∑ s ∈ U2.erase s2, a s)) = 9 := by
      rw [← h3, ← h2, ← h1]
      exact hsum
    have hrest : ∑ s ∈ U2.erase s2, a s = 0 := by omega
    simpa [U, U2] using hrest
  refine ⟨s0, s1, s2, hs01, hs02, hs12, hs0, hs1, hs2, ?_⟩
  intro s hs0ne hs1ne hs2ne
  have hsR : s ∈ ((Finset.univ : Finset (Fin 8)).erase s0 |>.erase s1 |>.erase s2) := by
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
    exact ⟨hs2ne, hs1ne, hs0ne, Finset.mem_univ _⟩
  have hle : a s ≤ ∑ t ∈ ((Finset.univ : Finset (Fin 8)).erase s0 |>.erase s1 |>.erase s2), a t :=
    Finset.single_le_sum (fun t _ => Nat.zero_le _) hsR
  dsimp only [a] at hle hsumRest ⊢
  omega

/-- General slice-boundary cap under maximum internal degree at most 2 in the
restricted largest slice. -/
lemma sliceBoundary_inter_pool_le_two_mul
    (S : Finset (ArrVertex 8 3)) (s0 s : Fin 8)
    (hcard0 : (sliceAt S s0).card = 4)
    (hP4 : (projectionPool S).card = 4)
    (hmax : ∀ v ∈ restrictFinset s0 (sliceAt S s0)
      (fun q hq => sliceAt_avoids S s0 hq),
      ((restrictFinset s0 (sliceAt S s0)
        (fun q hq => sliceAt_avoids S s0 hq)).filter
          (fun w => arr_adjacent v w)).card ≤ 2) :
    (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card ≤
      2 * (sliceAt S s).card := by
  let Q0 := sliceAt S s0
  let hQ0avoid : ∀ q ∈ Q0, Avoids s0 q :=
    fun q hq => sliceAt_avoids S s0 hq
  let Q := restrictFinset s0 Q0 hQ0avoid
  have hQeqPool : Q0 = projectionPool S := by
    apply Finset.eq_of_subset_of_card_le (sliceAt_subset_pool S s0)
    rw [hcard0, hP4]
  let Qs := sliceAt S s
  let g : ArrVertex 8 2 → Finset V72 := fun b =>
    if hb : Avoids s0 b then
      Q.filter (fun u => arr_adjacent (removeWord s0 b hb) u)
    else ∅
  let T : Finset V72 := Qs.biUnion g
  have hTcard : T.card ≤ 2 * Qs.card := by
    calc
      T.card ≤ ∑ b ∈ Qs, (g b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ Qs, 2 := by
        apply Finset.sum_le_sum
        intro b hb
        have hbPool : b ∈ projectionPool S := sliceAt_subset_pool S s hb
        have hbQ0 : b ∈ Q0 := by rw [hQeqPool]; exact hbPool
        have hbavoid : Avoids s0 b := sliceAt_avoids S s0 hbQ0
        dsimp only [g]
        rw [dif_pos hbavoid]
        have hwbQ : removeWord s0 b hbavoid ∈ Q :=
          removeWord_mem_restrictFinset83 s0 Q0 hQ0avoid hbQ0
        exact hmax (removeWord s0 b hbavoid) hwbQ
      _ = 2 * Qs.card := by simp [Nat.mul_comm]
  have hmap_le : (sliceBoundary s Qs ∩ projectionPool S).card ≤ T.card := by
    let dummy : V72 := dummy72'
    let f : ArrVertex 8 2 → V72 := fun x =>
      if h : Avoids s0 x then removeWord s0 x h else dummy
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      have hxI := Finset.mem_inter.mp hx
      have hxB : x ∈ sliceBoundary s Qs := hxI.1
      have hxPool : x ∈ projectionPool S := hxI.2
      have hxQ0 : x ∈ Q0 := by rw [hQeqPool]; exact hxPool
      have hxavoid0 : Avoids s0 x := sliceAt_avoids S s0 hxQ0
      have hx'Q : f x ∈ Q := by
        dsimp only [f]
        rw [dif_pos hxavoid0]
        exact removeWord_mem_restrictFinset83 s0 Q0 hQ0avoid hxQ0
      have hxBdata := mem_sliceBoundary_iff.mp hxB
      obtain ⟨b, hbQs, hbadj⟩ := hxBdata.2.2
      have hbPool : b ∈ projectionPool S := sliceAt_subset_pool S s hbQs
      have hbQ0 : b ∈ Q0 := by rw [hQeqPool]; exact hbPool
      have hbavoid0 : Avoids s0 b := sliceAt_avoids S s0 hbQ0
      have hxadj_map : arr_adjacent (removeWord s0 b hbavoid0)
          (removeWord s0 x hxavoid0) := by
        have h := (arr_adjacent_avoidEquiv s0 b x hbavoid0 hxavoid0).mpr hbadj
        exact h
      have hxmemT : f x ∈ T := by
        dsimp only [T]
        rw [Finset.mem_biUnion]
        refine ⟨b, hbQs, ?_⟩
        dsimp only [g]
        rw [dif_pos hbavoid0]
        exact Finset.mem_filter.mpr ⟨hx'Q, by
          dsimp only [f]; rw [dif_pos hxavoid0]; exact hxadj_map⟩
      exact hxmemT
    · intro x hx y hy heq
      have hxI := Finset.mem_inter.mp hx
      have hyI := Finset.mem_inter.mp hy
      have hxPool : x ∈ projectionPool S := hxI.2
      have hyPool : y ∈ projectionPool S := hyI.2
      have hxavoid0 : Avoids s0 x := by
        have hxQ0 : x ∈ Q0 := by rw [hQeqPool]; exact hxPool
        exact sliceAt_avoids S s0 hxQ0
      have hyavoid0 : Avoids s0 y := by
        have hyQ0 : y ∈ Q0 := by rw [hQeqPool]; exact hyPool
        exact sliceAt_avoids S s0 hyQ0
      dsimp only [f] at heq
      rw [dif_pos hxavoid0, dif_pos hyavoid0] at heq
      calc
        x = addWord s0 (removeWord s0 x hxavoid0) :=
          (addWord_removeWord s0 x hxavoid0).symm
        _ = addWord s0 (removeWord s0 y hyavoid0) := by rw [heq]
        _ = y := addWord_removeWord s0 y hyavoid0
  exact hmap_le.trans hTcard

lemma sliceBdryOutside_eq_boundary_of_pool_eq
    (S : Finset (ArrVertex 8 3)) (s : Fin 8)
    (hPeq : projectionPool S = sliceAt S s) :
    sliceBdryOutside S s = sliceBoundary s (sliceAt S s) := by
  unfold sliceBdryOutside
  rw [hPeq]
  ext x
  constructor
  · intro hx; exact (Finset.mem_sdiff.mp hx).1
  · intro hx
    rw [Finset.mem_sdiff]
    refine ⟨hx, ?_⟩
    intro hxQ
    have hxb := mem_sliceBoundary_iff.mp hx
    exact hxb.2.1 hxQ



lemma sliceBdryOutside_card_ge_profile_sub_P
    (S : Finset (ArrVertex 8 3)) (s : Fin 8) (φ : ℕ) (P : ℕ)
    (hP : P = (projectionPool S).card)
    (hφ : φ ≤ (sliceBoundary s (sliceAt S s)).card) :
    max 0 (φ - P) ≤ (sliceBdryOutside S s).card := by
  let B := sliceBoundary s (sliceAt S s)
  have hInt : (projectionPool S ∩ B).card ≤ P := by
    rw [hP]
    exact Finset.card_le_card Finset.inter_subset_left
  have hcard : (sliceBdryOutside S s).card =
      B.card - (projectionPool S ∩ B).card := by
    dsimp only [sliceBdryOutside, B]
    exact Finset.card_sdiff
  have hphiB : φ ≤ B.card := by simpa only [B] using hφ
  omega

/-- Special closure of the `(4,4,1), P=4` slice state in `A(8,3)`: at least
`55` external neighbours. -/
theorem A83_state_9_4_4_1_P4_ge_55
    (S : Finset (ArrVertex 8 3)) (hS : S.card = 9)
    (hpart : sortedSliceList 7 (fun s : Fin 8 => (sliceAt S s).card) =
      [4, 4, 1, 0, 0, 0, 0, 0])
    (hP4 : (projectionPool S).card = 4) :
    55 ≤ external_neighbors S := by
  obtain ⟨s0, s1, s2, hs01, hs02, hs12, hs0card, hs1card, hs2card, hothers⟩ :=
    exists_slice_sizes_4_4_1 S hS hpart
  have hs0ne : sliceAt S s0 ≠ ∅ := by
    intro h; rw [h] at hs0card; simp at hs0card
  have hs1ne : sliceAt S s1 ≠ ∅ := by
    intro h; rw [h] at hs1card; simp at hs1card
  have hs2ne : sliceAt S s2 ≠ ∅ := by
    intro h; rw [h] at hs2card; simp at hs2card
  let Q0 := sliceAt S s0
  let hQ0avoid : ∀ q ∈ Q0, Avoids s0 q :=
    fun q hq => sliceAt_avoids S s0 hq
  let Q := restrictFinset s0 Q0 hQ0avoid
  have hQcard : Q.card = 4 := by
    dsimp only [Q]
    rw [card_restrictFinset, hs0card]
  have hPeq : projectionPool S = sliceAt S s0 := by
    apply (Finset.eq_of_subset_of_card_le (sliceAt_subset_pool S s0) ?_).symm
    rw [hs0card, hP4]
  have hφall : ∀ s : Fin 8, 0 < (sliceAt S s).card →
      phi72 (sliceAt S s).card ≤ (sliceBoundary s (sliceAt S s)).card := by
    intro s hpos
    exact (phi72_sound _ hpos).trans
      (profile_le_sliceBoundary s (sliceAt S s)
        (fun q hq => sliceAt_avoids S s hq))
  by_cases hmax : ∀ v ∈ Q,
      (Q.filter (fun w => arr_adjacent v w)).card ≤ 2
  · let cap : Fin 8 → ℕ := fun s =>
      if s = s0 then 0 else 2 * (sliceAt S s).card
    have hcap : ∀ s : Fin 8,
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card ≤ cap s := by
      intro s
      dsimp only [cap]
      by_cases hss0 : s = s0
      · subst s
        simp only [ite_true]
        exact le_of_eq (large_slice_cap_zero S s0 hPeq)
      · simp only [hss0, ite_false]
        exact sliceBoundary_inter_pool_le_two_mul S s0 s hs0card hP4 hmax
    have hbound := cappedBoundLabel_le_external_neighbors_of_slice_bound
      (N := 7) (K := 2) (R := 9) (P := 4) S hS hP4.symm phi72 hφall cap hcap
    let a : Fin 8 → ℕ := fun s => (sliceAt S s).card
    let base : Fin 8 → ℕ := fun s =>
      slice_residual_base
        (if a s = 0 then 0 else phi72 (a s)) 4 (a s) (cap s)
    have hbaseSum : 40 ≤ ∑ s : Fin 8, base s := by
      have hsplit := sum_fin8_eq_three_add s0 s1 s2 hs01 hs02 hs12 base 0 (by
        intro s hs0ne hs1ne hs2ne
        have hz : a s = 0 := hothers s hs0ne hs1ne hs2ne
        dsimp only [base, cap]
        rw [hz]
        simp [slice_residual_base, hs0ne])
      rw [hsplit]
      have hbase0 : base s0 = 16 := by
        simp [base, a, cap, hs0card, hs0ne, slice_residual_base, phi72]
      have hbase1 : base s1 = 16 := by
        have hs10 : s1 ≠ s0 := Ne.symm hs01
        simp [base, a, cap, hs1card, hs1ne, hs10, slice_residual_base, phi72]
      have hbase2 : base s2 = 8 := by
        have hs20 : s2 ≠ s0 := Ne.symm hs02
        simp [base, a, cap, hs2card, hs2ne, hs20, slice_residual_base, phi72]
      rw [hbase0, hbase1, hbase2]
    have hval : 55 ≤ cappedBoundLabel 7 2 9 4
        (fun s : Fin 8 => (sliceAt S s).card) phi72 cap := by
      unfold cappedBoundLabel
      dsimp only
      change 55 ≤ (7 + 1 - 2) * 4 - 9 +
        (∑ s : Fin 8, base s) +
        max 0 (2 * 4 - ∑ s : Fin 8,
          slice_residual_useful
            (if (sliceAt S s).card = 0 then 0 else phi72 (sliceAt S s).card)
            4 ((sliceAt S s).card)
            (slice_residual_base
              (if (sliceAt S s).card = 0 then 0 else phi72 (sliceAt S s).card)
              4 ((sliceAt S s).card) (cap s)))
      omega
    exact hval.trans hbound
  · push_neg at hmax
    obtain ⟨v, hvQ, hvdeg_not⟩ := hmax
    have hvdeg : 3 ≤ (Q.filter (fun w => arr_adjacent v w)).card := by omega
    have hQout : 20 ≤ external_neighbors Q :=
      A72_four_set_degree_ge3_boundary_ge_20 Q hQcard v hvQ hvdeg
    have hslice0 : 20 ≤ (sliceBoundary s0 (sliceAt S s0)).card := by
      rw [sliceBoundary_card_eq_external_neighbors_restrict s0 Q0 hQ0avoid]
      exact hQout
    have hout0 : 20 ≤ (sliceBdryOutside S s0).card := by
      rw [sliceBdryOutside_eq_boundary_of_pool_eq S s0 hPeq]
      exact hslice0
    have hPeq1 : projectionPool S = sliceAt S s1 := by
      apply (Finset.eq_of_subset_of_card_le (sliceAt_subset_pool S s1) ?_).symm
      rw [hP4, hs1card]
    have hslice1 : phi72 4 ≤ (sliceBoundary s1 (sliceAt S s1)).card := by
      have h := hφall s1 (by rw [hs1card]; norm_num)
      rwa [hs1card] at h
    have hout1 : 16 ≤ (sliceBdryOutside S s1).card := by
      rw [sliceBdryOutside_eq_boundary_of_pool_eq S s1 hPeq1]
      simpa [phi72] using hslice1
    have hslice2 : phi72 1 ≤ (sliceBoundary s2 (sliceAt S s2)).card := by
      have h := hφall s2 (by rw [hs2card]; norm_num)
      rwa [hs2card] at h
    have hout2 : 6 ≤ (sliceBdryOutside S s2).card := by
      have h := sliceBdryOutside_card_ge_profile_sub_P S s2 (phi72 1) 4 hP4.symm hslice2
      simpa [phi72] using h
    have hsumOutside : (∑ s : Fin 8, (sliceBdryOutside S s).card) =
        (sliceBdryOutside S s0).card + (sliceBdryOutside S s1).card +
          (sliceBdryOutside S s2).card := by
      have hsplit := sum_fin8_eq_three_add s0 s1 s2 hs01 hs02 hs12
        (fun s => (sliceBdryOutside S s).card) 0 (by
          intro s hs0ne hs1ne hs2ne
          have hzero := hothers s hs0ne hs1ne hs2ne
          have hsliceEmpty : sliceAt S s = ∅ := Finset.card_eq_zero.mp hzero
          rw [sliceBdryOutside, hsliceEmpty, sliceBoundary_empty83]
          simp)
      simpa using hsplit
    have hid := slice_identity S
    rw [hS, hP4] at hid
    rw [hsumOutside] at hid
    omega


def target83nine : List ℕ := [4, 4, 1, 0, 0, 0, 0, 0]

def check83nineExcept : Bool :=
  (sortedLists 9 8 9).all fun l =>
    (List.range 10).all fun P =>
      (!listLeP l P) ||
      (decide (l = target83nine) && decide (P = 4)) ||
      decide (55 ≤ plainBoundListFull 7 2 9 P l phi72)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma check83nineExcept_true : check83nineExcept = true := by decide

/-- Every 9-point subset of `A(8,3)` has at least `55` external neighbours. -/
theorem A83_nine_set_ge_55 (S : Finset (ArrVertex 8 3)) (hS : S.card = 9) :
    55 ≤ external_neighbors S := by
  let P := (projectionPool S).card
  let a : Fin 8 → ℕ := fun s => (sliceAt S s).card
  have hsumA : (∑ s, a s) = 9 := by
    dsimp only [a]
    rw [sum_sliceAt_card, hS]
  have hmaxA : ∀ s, a s ≤ 9 := by
    intro s
    dsimp only [a]
    calc
      (sliceAt S s).card ≤ (S.filter (fun v => lastSym v = s)).card := by
        unfold sliceAt
        exact Finset.card_image_le
      _ ≤ S.card := Finset.card_filter_le _ _
      _ = 9 := hS
  have hmemList : sortedSliceList 7 a ∈ sortedLists 9 8 9 :=
    sortedSliceList_mem 7 9 a hsumA hmaxA
  have hPle9 : P ≤ 9 := by
    dsimp only [P, projectionPool]
    exact (Finset.card_image_le (s := S) (f := projLast)).trans_eq hS
  have hPmem : P ∈ List.range 10 := by
    rw [List.mem_range]
    omega
  have hleP : listLeP (sortedSliceList 7 a) P = true := by
    rw [listLeP_eq_true_iff]
    intro x hx
    rw [mem_sortedSliceList_iff] at hx
    obtain ⟨s, rfl⟩ := hx
    dsimp only [P, a]
    exact Finset.card_le_card (sliceAt_subset_pool S s)
  have hall := List.all_eq_true.mp check83nineExcept_true
  have hrow := hall (sortedSliceList 7 a) hmemList
  have hrow2 := List.all_eq_true.mp hrow P hPmem
  have hguard : (!listLeP (sortedSliceList 7 a) P) = false := by
    simp [hleP]
  have hrow2' : ((decide (sortedSliceList 7 a = target83nine) && decide (P = 4)) ||
      decide (55 ≤ plainBoundListFull 7 2 9 P (sortedSliceList 7 a) phi72)) = true := by
    simpa [hguard, Bool.false_or] using hrow2
  by_cases hspecial : sortedSliceList 7 a = target83nine ∧ P = 4
  · obtain ⟨hlist, hP4⟩ := hspecial
    dsimp only [P] at hP4
    exact A83_state_9_4_4_1_P4_ge_55 S hS hlist hP4
  · have hdec55 : 55 ≤ plainBoundListFull 7 2 9 P (sortedSliceList 7 a) phi72 := by
      by_cases hleft : (decide (sortedSliceList 7 a = target83nine) &&
          decide (P = 4)) = true
      · have hboth : decide (sortedSliceList 7 a = target83nine) = true ∧
            decide (P = 4) = true := by simpa using hleft
        exact False.elim (hspecial
          ⟨of_decide_eq_true hboth.1, of_decide_eq_true hboth.2⟩)
      · have hright : decide (55 ≤
            plainBoundListFull 7 2 9 P (sortedSliceList 7 a) phi72) = true := by
          cases hR : decide (55 ≤
              plainBoundListFull 7 2 9 P (sortedSliceList 7 a) phi72)
          · simp [hleft, hR] at hrow2'
          · rfl
        exact of_decide_eq_true hright
    have hplain_eq : plainBound 7 2 9 P a phi72 =
        plainBoundListFull 7 2 9 P (sortedSliceList 7 a) phi72 := by
      rw [plainBound_eq_listFull]
      exact (plainBoundListFull_perm 7 2 9 P phi72 (sortedSliceList_perm 7 a)).symm
    have hplain := plainBound_le_external_neighbors (N := 7) (K := 2) (R := 9)
      (P := P) S hS rfl phi72 (by
        intro x hx
        exact phi72_sound x hx)
    rw [hplain_eq] at hplain
    exact hdec55.trans hplain

theorem profile_83_nine_ge_55 : 55 ≤ boundary_profile 9 8 3 := by
  have hcard : Fintype.card (ArrVertex 8 3) = 336 := by
    set_option maxRecDepth 10000 in
    decide
  have hex : ∃ V : Finset (ArrVertex 8 3), V.card = 9 :=
    exists_card_arrVertex_of_le (by rw [hcard]; norm_num)
  obtain ⟨S, hS, hprof⟩ := boundary_profile_attained hex
  have hge := A83_nine_set_ge_55 S hS
  rw [hprof] at hge
  exact hge


lemma vals_bound6_ge_21 (p s : ℕ) (hp1 : 1 ≤ p) (hs1 : 1 ≤ s)
    (hp6 : p ≤ 6) (hs6 : s ≤ 6) (hprod : 6 ≤ p * s) (hsum : 6 ≤ p + s) :
    21 ≤ 6 * p + 6 * s - p * s - 6 := by
  interval_cases p <;> interval_cases s <;> omega

theorem A72_six_set_degree_ge4_boundary_ge_21
    (Q : Finset V72) (hQcard : Q.card = 6) (v : V72) (hvQ : v ∈ Q)
    (hdeg : 4 ≤ (Q.filter (fun w => arr_adjacent v w)).card) :
    21 ≤ external_neighbors Q := by
  have hple : (firstVals Q).card ≤ 6 :=
    (card_firstVals_le Q).trans_eq hQcard
  have hsle : (secondVals Q).card ≤ 6 :=
    (card_secondVals_le Q).trans_eq hQcard
  have hp1 : 1 ≤ (firstVals Q).card := by
    apply Finset.card_pos.mpr
    refine ⟨v.val i0, ?_⟩
    rw [firstVals, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, v, hvQ, rfl⟩
  have hs1 : 1 ≤ (secondVals Q).card := by
    apply Finset.card_pos.mpr
    refine ⟨v.val i1, ?_⟩
    rw [secondVals, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, v, hvQ, rfl⟩
  have hgrid := inter_card_le_grid Q
  have hprod : 6 ≤ (firstVals Q).card * (secondVals Q).card := by omega
  have hdegEq := erase_union_card_deg Q v hvQ
  let L1 := (lineFirst (v.val i0) ∩ Q).card
  let L2 := (lineSecond (v.val i1) ∩ Q).card
  have hL1s : L1 ≤ (secondVals Q).card :=
    card_lineFirst_le_secondVals Q (v.val i0)
  have hL2p : L2 ≤ (firstVals Q).card :=
    card_lineSecond_le_firstVals Q (v.val i1)
  have hsum : 6 ≤ (firstVals Q).card + (secondVals Q).card := by
    dsimp only [L1, L2] at hL1s hL2p hdegEq
    omega
  have hass := external_neighbors_ge_of_vals Q
  rw [hQcard] at hass
  exact (vals_bound6_ge_21 (firstVals Q).card (secondVals Q).card
    hp1 hs1 hple hsle hprod hsum).trans hass

lemma sliceBoundary_inter_pool_le_three_mul
    (S : Finset (ArrVertex 8 3)) (s0 s : Fin 8)
    (hcard0 : (sliceAt S s0).card = 6)
    (hP6 : (projectionPool S).card = 6)
    (hmax : ∀ v ∈ restrictFinset s0 (sliceAt S s0)
      (fun q hq => sliceAt_avoids S s0 hq),
      ((restrictFinset s0 (sliceAt S s0)
        (fun q hq => sliceAt_avoids S s0 hq)).filter
          (fun w => arr_adjacent v w)).card ≤ 3) :
    (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card ≤
      3 * (sliceAt S s).card := by
  let Q0 := sliceAt S s0
  let hQ0avoid : ∀ q ∈ Q0, Avoids s0 q :=
    fun q hq => sliceAt_avoids S s0 hq
  let Q := restrictFinset s0 Q0 hQ0avoid
  have hQeqPool : Q0 = projectionPool S := by
    apply Finset.eq_of_subset_of_card_le (sliceAt_subset_pool S s0)
    rw [hcard0, hP6]
  let Qs := sliceAt S s
  let g : ArrVertex 8 2 → Finset V72 := fun b =>
    if hb : Avoids s0 b then
      Q.filter (fun u => arr_adjacent (removeWord s0 b hb) u)
    else ∅
  let T : Finset V72 := Qs.biUnion g
  have hTcard : T.card ≤ 3 * Qs.card := by
    calc
      T.card ≤ ∑ b ∈ Qs, (g b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ Qs, 3 := by
        apply Finset.sum_le_sum
        intro b hb
        have hbPool : b ∈ projectionPool S := sliceAt_subset_pool S s hb
        have hbQ0 : b ∈ Q0 := by rw [hQeqPool]; exact hbPool
        have hbavoid : Avoids s0 b := sliceAt_avoids S s0 hbQ0
        dsimp only [g]
        rw [dif_pos hbavoid]
        have hwbQ : removeWord s0 b hbavoid ∈ Q :=
          removeWord_mem_restrictFinset83 s0 Q0 hQ0avoid hbQ0
        exact hmax (removeWord s0 b hbavoid) hwbQ
      _ = 3 * Qs.card := by simp [Nat.mul_comm]
  have hmap_le : (sliceBoundary s Qs ∩ projectionPool S).card ≤ T.card := by
    let dummy : V72 := dummy72'
    let f : ArrVertex 8 2 → V72 := fun x =>
      if h : Avoids s0 x then removeWord s0 x h else dummy
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      have hxI := Finset.mem_inter.mp hx
      have hxB : x ∈ sliceBoundary s Qs := hxI.1
      have hxPool : x ∈ projectionPool S := hxI.2
      have hxQ0 : x ∈ Q0 := by rw [hQeqPool]; exact hxPool
      have hxavoid0 : Avoids s0 x := sliceAt_avoids S s0 hxQ0
      have hx'Q : f x ∈ Q := by
        dsimp only [f]
        rw [dif_pos hxavoid0]
        exact removeWord_mem_restrictFinset83 s0 Q0 hQ0avoid hxQ0
      have hxBdata := mem_sliceBoundary_iff.mp hxB
      obtain ⟨b, hbQs, hbadj⟩ := hxBdata.2.2
      have hbPool : b ∈ projectionPool S := sliceAt_subset_pool S s hbQs
      have hbQ0 : b ∈ Q0 := by rw [hQeqPool]; exact hbPool
      have hbavoid0 : Avoids s0 b := sliceAt_avoids S s0 hbQ0
      have hxadj_map : arr_adjacent (removeWord s0 b hbavoid0)
          (removeWord s0 x hxavoid0) :=
        (arr_adjacent_avoidEquiv s0 b x hbavoid0 hxavoid0).mpr hbadj
      change f x ∈ Qs.biUnion g
      rw [Finset.mem_biUnion]
      refine ⟨b, hbQs, ?_⟩
      dsimp only [g]
      rw [dif_pos hbavoid0]
      exact Finset.mem_filter.mpr ⟨hx'Q, by
        dsimp only [f]; rw [dif_pos hxavoid0]; exact hxadj_map⟩
    · intro x hx y hy heq
      have hxI := Finset.mem_inter.mp hx
      have hyI := Finset.mem_inter.mp hy
      have hxPool : x ∈ projectionPool S := hxI.2
      have hyPool : y ∈ projectionPool S := hyI.2
      have hxavoid0 : Avoids s0 x := by
        have hxQ0 : x ∈ Q0 := by rw [hQeqPool]; exact hxPool
        exact sliceAt_avoids S s0 hxQ0
      have hyavoid0 : Avoids s0 y := by
        have hyQ0 : y ∈ Q0 := by rw [hQeqPool]; exact hyPool
        exact sliceAt_avoids S s0 hyQ0
      dsimp only [f] at heq
      rw [dif_pos hxavoid0, dif_pos hyavoid0] at heq
      calc
        x = addWord s0 (removeWord s0 x hxavoid0) :=
          (addWord_removeWord s0 x hxavoid0).symm
        _ = addWord s0 (removeWord s0 y hyavoid0) := by rw [heq]
        _ = y := addWord_removeWord s0 y hyavoid0
  exact hmap_le.trans hTcard

lemma exists_slice_sizes_6_6_1
    (S : Finset (ArrVertex 8 3)) (hS : S.card = 13)
    (hpart : sortedSliceList 7 (fun s : Fin 8 => (sliceAt S s).card) =
      [6, 6, 1, 0, 0, 0, 0, 0]) :
    ∃ s0 s1 s2 : Fin 8,
      s0 ≠ s1 ∧ s0 ≠ s2 ∧ s1 ≠ s2 ∧
      (sliceAt S s0).card = 6 ∧ (sliceAt S s1).card = 6 ∧
      (sliceAt S s2).card = 1 ∧
      (∀ s : Fin 8, s ≠ s0 → s ≠ s1 → s ≠ s2 →
        (sliceAt S s).card = 0) := by
  let a : Fin 8 → ℕ := fun s => (sliceAt S s).card
  have hsum : ∑ s, a s = 13 := by
    dsimp only [a]
    rw [sum_sliceAt_card, hS]
  have h6countList : List.count (6 : ℕ) (sortedSliceList 7 a) = 2 := by
    rw [hpart]; decide
  have h6count : List.count (6 : ℕ) (List.ofFn a) = 2 := by
    rw [← (sortedSliceList_perm 7 a).count_eq]
    exact h6countList
  rw [List.count_ofFn] at h6count
  have hfilter6 : (Finset.univ.filter (fun s : Fin 8 => a s = 6)).card = 2 := by
    simpa using h6count
  obtain ⟨s0, s1, hs01, hset6⟩ := Finset.card_eq_two.mp hfilter6
  have hs0mem : s0 ∈ Finset.univ.filter (fun s : Fin 8 => a s = 6) := by
    rw [hset6]; simp
  have hs1mem : s1 ∈ Finset.univ.filter (fun s : Fin 8 => a s = 6) := by
    rw [hset6]; simp
  have hs0 : a s0 = 6 := (Finset.mem_filter.mp hs0mem).2
  have hs1 : a s1 = 6 := (Finset.mem_filter.mp hs1mem).2
  have h1countList : List.count (1 : ℕ) (sortedSliceList 7 a) = 1 := by
    rw [hpart]; decide
  have h1count : List.count (1 : ℕ) (List.ofFn a) = 1 := by
    rw [← (sortedSliceList_perm 7 a).count_eq]
    exact h1countList
  rw [List.count_ofFn] at h1count
  have hfilter1 : (Finset.univ.filter (fun s : Fin 8 => a s = 1)).card = 1 := by
    simpa using h1count
  obtain ⟨s2, hset1⟩ := Finset.card_eq_one.mp hfilter1
  have hs2mem : s2 ∈ Finset.univ.filter (fun s : Fin 8 => a s = 1) := by
    rw [hset1]; simp
  have hs2 : a s2 = 1 := (Finset.mem_filter.mp hs2mem).2
  have hs02 : s0 ≠ s2 := by intro h; rw [h] at hs0; omega
  have hs12 : s1 ≠ s2 := by intro h; rw [h] at hs1; omega
  have hsumRest : ∑ s ∈ ((Finset.univ : Finset (Fin 8)).erase s0 |>.erase s1 |>.erase s2), a s = 0 := by
    let U : Finset (Fin 8) := Finset.univ
    have h1 : ∑ s ∈ U, a s = a s0 + ∑ s ∈ U.erase s0, a s := by
      rw [← Finset.add_sum_erase U a (Finset.mem_univ s0)]
    have hs1mem : s1 ∈ U.erase s0 := by
      rw [Finset.mem_erase]; exact ⟨hs01.symm, Finset.mem_univ s1⟩
    have h2 : ∑ s ∈ U.erase s0, a s = a s1 + ∑ s ∈ (U.erase s0).erase s1, a s := by
      rw [← Finset.add_sum_erase (U.erase s0) a hs1mem]
    let U2 := (U.erase s0).erase s1
    have hs2mem : s2 ∈ U2 := by
      rw [Finset.mem_erase, Finset.mem_erase]
      exact ⟨hs12.symm, hs02.symm, Finset.mem_univ s2⟩
    have h3 : ∑ s ∈ U2, a s = a s2 + ∑ s ∈ U2.erase s2, a s := by
      rw [← Finset.add_sum_erase U2 a hs2mem]
    have htotal : a s0 + (a s1 + (a s2 + ∑ s ∈ U2.erase s2, a s)) = 13 := by
      rw [← h3, ← h2, ← h1]
      exact hsum
    have hrest : ∑ s ∈ U2.erase s2, a s = 0 := by omega
    simpa [U, U2] using hrest
  refine ⟨s0, s1, s2, hs01, hs02, hs12, hs0, hs1, hs2, ?_⟩
  intro s hs0ne hs1ne hs2ne
  have hsR : s ∈ ((Finset.univ : Finset (Fin 8)).erase s0 |>.erase s1 |>.erase s2) := by
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
    exact ⟨hs2ne, hs1ne, hs0ne, Finset.mem_univ _⟩
  have hle : a s ≤ ∑ t ∈ ((Finset.univ : Finset (Fin 8)).erase s0 |>.erase s1 |>.erase s2), a t :=
    Finset.single_le_sum (fun t _ => Nat.zero_le _) hsR
  dsimp only [a] at hle hsumRest ⊢
  omega

/-- Special closure of the `(6,6,1), P=6` slice state in `A(8,3)`: at least
`66` external neighbours. -/
theorem A83_state_13_6_6_1_P6_ge_66
    (S : Finset (ArrVertex 8 3)) (hS : S.card = 13)
    (hpart : sortedSliceList 7 (fun s : Fin 8 => (sliceAt S s).card) =
      [6, 6, 1, 0, 0, 0, 0, 0])
    (hP6 : (projectionPool S).card = 6) :
    66 ≤ external_neighbors S := by
  obtain ⟨s0, s1, s2, hs01, hs02, hs12, hs0card, hs1card, hs2card, hothers⟩ :=
    exists_slice_sizes_6_6_1 S hS hpart
  have hs0ne : sliceAt S s0 ≠ ∅ := by
    intro h; rw [h] at hs0card; simp at hs0card
  have hs1ne : sliceAt S s1 ≠ ∅ := by
    intro h; rw [h] at hs1card; simp at hs1card
  have hs2ne : sliceAt S s2 ≠ ∅ := by
    intro h; rw [h] at hs2card; simp at hs2card
  let Q0 := sliceAt S s0
  let hQ0avoid : ∀ q ∈ Q0, Avoids s0 q :=
    fun q hq => sliceAt_avoids S s0 hq
  let Q := restrictFinset s0 Q0 hQ0avoid
  have hQcard : Q.card = 6 := by
    dsimp only [Q]
    rw [card_restrictFinset, hs0card]
  have hPeq : projectionPool S = sliceAt S s0 := by
    apply (Finset.eq_of_subset_of_card_le (sliceAt_subset_pool S s0) ?_).symm
    rw [hs0card, hP6]
  have hφall : ∀ s : Fin 8, 0 < (sliceAt S s).card →
      phi72 (sliceAt S s).card ≤ (sliceBoundary s (sliceAt S s)).card := by
    intro s hpos
    exact (phi72_sound _ hpos).trans
      (profile_le_sliceBoundary s (sliceAt S s)
        (fun q hq => sliceAt_avoids S s hq))
  by_cases hmax : ∀ v ∈ Q,
      (Q.filter (fun w => arr_adjacent v w)).card ≤ 3
  · let cap : Fin 8 → ℕ := fun s =>
      if s = s0 then 0 else 3 * (sliceAt S s).card
    have hcap : ∀ s : Fin 8,
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card ≤ cap s := by
      intro s
      dsimp only [cap]
      by_cases hss0 : s = s0
      · subst s
        simp only [ite_true]
        exact le_of_eq (large_slice_cap_zero S s0 hPeq)
      · simp only [hss0, ite_false]
        exact sliceBoundary_inter_pool_le_three_mul S s0 s hs0card hP6 hmax
    have hbound := cappedBoundLabel_le_external_neighbors_of_slice_bound
      (N := 7) (K := 2) (R := 13) (P := 6) S hS hP6.symm phi72 hφall cap hcap
    let a : Fin 8 → ℕ := fun s => (sliceAt S s).card
    let base : Fin 8 → ℕ := fun s =>
      slice_residual_base
        (if a s = 0 then 0 else phi72 (a s)) 6 (a s) (cap s)
    have hbaseSum : 43 ≤ ∑ s : Fin 8, base s := by
      have hsplit := sum_fin8_eq_three_add s0 s1 s2 hs01 hs02 hs12 base 0 (by
        intro s hs0ne hs1ne hs2ne
        have hz : a s = 0 := hothers s hs0ne hs1ne hs2ne
        dsimp only [base, cap]
        rw [hz]
        simp [slice_residual_base, hs0ne])
      rw [hsplit]
      have hbase0 : base s0 = 18 := by
        simp [base, a, cap, hs0card, hs0ne, slice_residual_base, phi72]
      have hbase1 : base s1 = 18 := by
        have hs10 : s1 ≠ s0 := Ne.symm hs01
        simp [base, a, cap, hs1card, hs1ne, hs10, slice_residual_base, phi72]
      have hbase2 : base s2 = 7 := by
        have hs20 : s2 ≠ s0 := Ne.symm hs02
        simp [base, a, cap, hs2card, hs2ne, hs20, slice_residual_base, phi72]
      rw [hbase0, hbase1, hbase2]
    have hval : 66 ≤ cappedBoundLabel 7 2 13 6
        (fun s : Fin 8 => (sliceAt S s).card) phi72 cap := by
      unfold cappedBoundLabel
      dsimp only
      change 66 ≤ (7 + 1 - 2) * 6 - 13 +
        (∑ s : Fin 8, base s) +
        max 0 (2 * 6 - ∑ s : Fin 8,
          slice_residual_useful
            (if (sliceAt S s).card = 0 then 0 else phi72 (sliceAt S s).card)
            6 ((sliceAt S s).card)
            (slice_residual_base
              (if (sliceAt S s).card = 0 then 0 else phi72 (sliceAt S s).card)
              6 ((sliceAt S s).card) (cap s)))
      omega
    exact hval.trans hbound
  · push_neg at hmax
    obtain ⟨v, hvQ, hvdeg_not⟩ := hmax
    have hvdeg : 4 ≤ (Q.filter (fun w => arr_adjacent v w)).card := by omega
    have hQout : 21 ≤ external_neighbors Q :=
      A72_six_set_degree_ge4_boundary_ge_21 Q hQcard v hvQ hvdeg
    have hslice0 : 21 ≤ (sliceBoundary s0 (sliceAt S s0)).card := by
      rw [sliceBoundary_card_eq_external_neighbors_restrict s0 Q0 hQ0avoid]
      exact hQout
    have hout0 : 21 ≤ (sliceBdryOutside S s0).card := by
      rw [sliceBdryOutside_eq_boundary_of_pool_eq S s0 hPeq]
      exact hslice0
    have hPeq1 : projectionPool S = sliceAt S s1 := by
      apply (Finset.eq_of_subset_of_card_le (sliceAt_subset_pool S s1) ?_).symm
      rw [hP6, hs1card]
    have hslice1 : phi72 6 ≤ (sliceBoundary s1 (sliceAt S s1)).card := by
      have h := hφall s1 (by rw [hs1card]; norm_num)
      rwa [hs1card] at h
    have hout1 : 18 ≤ (sliceBdryOutside S s1).card := by
      rw [sliceBdryOutside_eq_boundary_of_pool_eq S s1 hPeq1]
      simpa [phi72] using hslice1
    have hslice2 : phi72 1 ≤ (sliceBoundary s2 (sliceAt S s2)).card := by
      have h := hφall s2 (by rw [hs2card]; norm_num)
      rwa [hs2card] at h
    have hout2 : 4 ≤ (sliceBdryOutside S s2).card := by
      have h := sliceBdryOutside_card_ge_profile_sub_P S s2 (phi72 1) 6 hP6.symm hslice2
      simpa [phi72] using h
    have hsumOutside : (∑ s : Fin 8, (sliceBdryOutside S s).card) =
        (sliceBdryOutside S s0).card + (sliceBdryOutside S s1).card +
          (sliceBdryOutside S s2).card := by
      have hsplit := sum_fin8_eq_three_add s0 s1 s2 hs01 hs02 hs12
        (fun s => (sliceBdryOutside S s).card) 0 (by
          intro s hs0ne hs1ne hs2ne
          have hzero := hothers s hs0ne hs1ne hs2ne
          have hsliceEmpty : sliceAt S s = ∅ := Finset.card_eq_zero.mp hzero
          rw [sliceBdryOutside, hsliceEmpty, sliceBoundary_empty83]
          simp)
      simpa using hsplit
    have hid := slice_identity S
    rw [hS, hP6] at hid
    rw [hsumOutside] at hid
    omega


def target83thirteen : List ℕ := [6, 6, 1, 0, 0, 0, 0, 0]

def check83thirteenExcept : Bool :=
  (sortedLists 13 8 13).all fun l =>
    (List.range 14).all fun P =>
      (!listLeP l P) ||
      (decide (l = target83thirteen) && decide (P = 6)) ||
      decide (66 ≤ plainBoundListFull 7 2 13 P l phi72)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma check83thirteenExcept_true : check83thirteenExcept = true := by decide

theorem A83_thirteen_set_ge_66 (S : Finset (ArrVertex 8 3)) (hS : S.card = 13) :
    66 ≤ external_neighbors S := by
  let P := (projectionPool S).card
  let a : Fin 8 → ℕ := fun s => (sliceAt S s).card
  have hsumA : (∑ s, a s) = 13 := by
    dsimp only [a]
    rw [sum_sliceAt_card, hS]
  have hmaxA : ∀ s, a s ≤ 13 := by
    intro s
    dsimp only [a]
    calc
      (sliceAt S s).card ≤ (S.filter (fun v => lastSym v = s)).card := by
        unfold sliceAt
        exact Finset.card_image_le
      _ ≤ S.card := Finset.card_filter_le _ _
      _ = 13 := hS
  have hmemList : sortedSliceList 7 a ∈ sortedLists 13 8 13 :=
    sortedSliceList_mem 7 13 a hsumA hmaxA
  have hPle13 : P ≤ 13 := by
    dsimp only [P, projectionPool]
    exact (Finset.card_image_le (s := S) (f := projLast)).trans_eq hS
  have hPmem : P ∈ List.range 14 := by
    rw [List.mem_range]
    omega
  have hleP : listLeP (sortedSliceList 7 a) P = true := by
    rw [listLeP_eq_true_iff]
    intro x hx
    rw [mem_sortedSliceList_iff] at hx
    obtain ⟨s, rfl⟩ := hx
    dsimp only [P, a]
    exact Finset.card_le_card (sliceAt_subset_pool S s)
  have hall := List.all_eq_true.mp check83thirteenExcept_true
  have hrow := hall (sortedSliceList 7 a) hmemList
  have hrow2 := List.all_eq_true.mp hrow P hPmem
  have hguard : (!listLeP (sortedSliceList 7 a) P) = false := by
    simp [hleP]
  have hrow2' : ((decide (sortedSliceList 7 a = target83thirteen) && decide (P = 6)) ||
      decide (66 ≤ plainBoundListFull 7 2 13 P (sortedSliceList 7 a) phi72)) = true := by
    simpa [hguard, Bool.false_or] using hrow2
  by_cases hspecial : sortedSliceList 7 a = target83thirteen ∧ P = 6
  · obtain ⟨hlist, hP6⟩ := hspecial
    dsimp only [P] at hP6
    exact A83_state_13_6_6_1_P6_ge_66 S hS hlist hP6
  · have hdec66 : 66 ≤ plainBoundListFull 7 2 13 P (sortedSliceList 7 a) phi72 := by
      by_cases hleft : (decide (sortedSliceList 7 a = target83thirteen) &&
          decide (P = 6)) = true
      · have hboth : decide (sortedSliceList 7 a = target83thirteen) = true ∧
            decide (P = 6) = true := by simpa using hleft
        exact False.elim (hspecial
          ⟨of_decide_eq_true hboth.1, of_decide_eq_true hboth.2⟩)
      · have hright : decide (66 ≤
            plainBoundListFull 7 2 13 P (sortedSliceList 7 a) phi72) = true := by
          cases hR : decide (66 ≤
              plainBoundListFull 7 2 13 P (sortedSliceList 7 a) phi72)
          · simp [hleft, hR] at hrow2'
          · rfl
        exact of_decide_eq_true hright
    have hplain_eq : plainBound 7 2 13 P a phi72 =
        plainBoundListFull 7 2 13 P (sortedSliceList 7 a) phi72 := by
      rw [plainBound_eq_listFull]
      exact (plainBoundListFull_perm 7 2 13 P phi72 (sortedSliceList_perm 7 a)).symm
    have hplain := plainBound_le_external_neighbors (N := 7) (K := 2) (R := 13)
      (P := P) S hS rfl phi72 (by
        intro x hx
        exact phi72_sound x hx)
    rw [hplain_eq] at hplain
    exact hdec66.trans hplain

theorem profile_83_thirteen_ge_66 : 66 ≤ boundary_profile 13 8 3 := by
  have hcard : Fintype.card (ArrVertex 8 3) = 336 := by
    set_option maxRecDepth 10000 in
    decide
  have hex : ∃ V : Finset (ArrVertex 8 3), V.card = 13 :=
    exists_card_arrVertex_of_le (by rw [hcard]; norm_num)
  obtain ⟨S, hS, hprof⟩ := boundary_profile_attained hex
  have hge := A83_thirteen_set_ge_66 S hS
  rw [hprof] at hge
  exact hge


def phi83better : ℕ → ℕ
  | 5 => 43
  | 9 => 55
  | 13 => 66
  | 17 => 72
  | 18 => 72
  | 19 => 73
  | 20 => 74
  | 21 => 75
  | 22 => 76
  | 23 => 78
  | 24 => 77
  | 25 => 77
  | 26 => 76
  | a => phi83 a

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check83_17_72 : checkProfile 7 2 17 17 72 phi72 = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check83_18_72 : checkProfile 7 2 18 18 72 phi72 = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check83_19_73 : checkProfile 7 2 19 19 73 phi72 = true := by
  decide

lemma profile_83_seventeen_ge_72 : 72 ≤ boundary_profile 17 8 3 := by
  apply profile_lower_of_check (N := 7) (K := 2) (R := 17)
    (maxSlice := 17) (target := 72) (φ := phi72) phi72_sound check83_17_72
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega

lemma profile_83_eighteen_ge_72 : 72 ≤ boundary_profile 18 8 3 := by
  apply profile_lower_of_check (N := 7) (K := 2) (R := 18)
    (maxSlice := 18) (target := 72) (φ := phi72) phi72_sound check83_18_72
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega

lemma profile_83_nineteen_ge_73 : 73 ≤ boundary_profile 19 8 3 := by
  apply profile_lower_of_check (N := 7) (K := 2) (R := 19)
    (maxSlice := 19) (target := 73) (φ := phi72) phi72_sound check83_19_73
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check83_20_74 : checkProfile 7 2 20 20 74 phi72 = true := by
  decide

lemma profile_83_twenty_ge_74 : 74 ≤ boundary_profile 20 8 3 := by
  apply profile_lower_of_check (N := 7) (K := 2) (R := 20)
    (maxSlice := 20) (target := 74) (φ := phi72) phi72_sound check83_20_74
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check83_21_75 : checkProfile 7 2 21 21 75 phi72 = true := by
  decide

lemma profile_83_twentyone_ge_75 : 75 ≤ boundary_profile 21 8 3 := by
  apply profile_lower_of_check (N := 7) (K := 2) (R := 21)
    (maxSlice := 21) (target := 75) (φ := phi72) phi72_sound check83_21_75
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check83_22_76 : checkProfile 7 2 22 22 76 phi72 = true := by
  decide

lemma profile_83_twentytwo_ge_76 : 76 ≤ boundary_profile 22 8 3 := by
  apply profile_lower_of_check (N := 7) (K := 2) (R := 22)
    (maxSlice := 22) (target := 76) (φ := phi72) phi72_sound check83_22_76
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check83_23_78 : checkProfile 7 2 23 23 78 phi72 = true := by
  decide

lemma profile_83_twentythree_ge_78 : 78 ≤ boundary_profile 23 8 3 := by
  apply profile_lower_of_check (N := 7) (K := 2) (R := 23)
    (maxSlice := 23) (target := 78) (φ := phi72) phi72_sound check83_23_78
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check83_24_77 : checkProfile 7 2 24 24 77 phi72 = true := by
  decide

lemma profile_83_twentyfour_ge_77 : 77 ≤ boundary_profile 24 8 3 := by
  apply profile_lower_of_check (N := 7) (K := 2) (R := 24)
    (maxSlice := 24) (target := 77) (φ := phi72) phi72_sound check83_24_77
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check83_25_77 : checkProfile 7 2 25 25 77 phi72 = true := by
  decide

lemma profile_83_twentyfive_ge_77 : 77 ≤ boundary_profile 25 8 3 := by
  apply profile_lower_of_check (N := 7) (K := 2) (R := 25)
    (maxSlice := 25) (target := 77) (φ := phi72) phi72_sound check83_25_77
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check83_26_76 : checkProfile 7 2 26 26 76 phi72 = true := by
  decide

lemma profile_83_twentysix_ge_76 : 76 ≤ boundary_profile 26 8 3 := by
  apply profile_lower_of_check (N := 7) (K := 2) (R := 26)
    (maxSlice := 26) (target := 76) (φ := phi72) phi72_sound check83_26_76
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega

lemma phi83better_sound : ∀ a, 0 < a → phi83better a ≤ boundary_profile a 8 3 := by
  intro a ha
  unfold phi83better
  split
  · exact profile_83_five_ge_43
  · exact profile_83_nine_ge_55
  · exact profile_83_thirteen_ge_66
  · exact profile_83_seventeen_ge_72
  · exact profile_83_eighteen_ge_72
  · exact profile_83_nineteen_ge_73
  · exact profile_83_twenty_ge_74
  · exact profile_83_twentyone_ge_75
  · exact profile_83_twentytwo_ge_76
  · exact profile_83_twentythree_ge_78
  · exact profile_83_twentyfour_ge_77
  · exact profile_83_twentyfive_ge_77
  · exact profile_83_twentysix_ge_76
  · exact phi83_sound a ha

def check94thirteen : Bool := checkProfile 8 3 13 13 123 phi83better

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check94thirteen_true : check94thirteen = true := by decide

theorem profile_94_thirteen_ge_123 :
    123 ≤ boundary_profile 13 9 4 := by
  apply profile_lower_of_check (N := 8) (K := 3) (R := 13)
    (maxSlice := 13) (target := 123) (φ := phi83better)
    phi83better_sound check94thirteen_true
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega


def check94eighteen : Bool := checkProfile 8 3 18 18 141 phi83better

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check94eighteen_true : check94eighteen = true := by decide

theorem profile_94_eighteen_ge_141 :
    141 ≤ boundary_profile 18 9 4 := by
  apply profile_lower_of_check (N := 8) (K := 3) (R := 18)
    (maxSlice := 18) (target := 141) (φ := phi83better)
    phi83better_sound check94eighteen_true
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega


def check94nineteen : Bool := checkProfile 8 3 19 19 143 phi83better

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check94nineteen_true : check94nineteen = true := by decide

theorem profile_94_nineteen_ge_143 :
    143 ≤ boundary_profile 19 9 4 := by
  apply profile_lower_of_check (N := 8) (K := 3) (R := 19)
    (maxSlice := 19) (target := 143) (φ := phi83better)
    phi83better_sound check94nineteen_true
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega


def check94seventeen : Bool := checkProfile 8 3 17 17 135 phi83better

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check94seventeen_true : check94seventeen = true := by decide

theorem profile_94_seventeen_ge_135 :
    135 ≤ boundary_profile 17 9 4 := by
  apply profile_lower_of_check (N := 8) (K := 3) (R := 17)
    (maxSlice := 17) (target := 135) (φ := phi83better)
    phi83better_sound check94seventeen_true
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega

def check94twenty : Bool := checkProfile 8 3 20 20 145 phi83better

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check94twenty_true : check94twenty = true := by decide

theorem profile_94_twenty_ge_145 :
    145 ≤ boundary_profile 20 9 4 := by
  apply profile_lower_of_check (N := 8) (K := 3) (R := 20)
    (maxSlice := 20) (target := 145) (φ := phi83better)
    phi83better_sound check94twenty_true
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega


def check94twentyone : Bool := checkProfile 8 3 21 21 144 phi83better

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check94twentyone_true : check94twentyone = true := by decide

theorem profile_94_twentyone_ge_144 :
    144 ≤ boundary_profile 21 9 4 := by
  apply profile_lower_of_check (N := 8) (K := 3) (R := 21)
    (maxSlice := 21) (target := 144) (φ := phi83better)
    phi83better_sound check94twentyone_true
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega


def check94twentytwo : Bool := checkProfile 8 3 22 22 152 phi83better

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check94twentytwo_true : check94twentytwo = true := by decide

theorem profile_94_twentytwo_ge_152 :
    152 ≤ boundary_profile 22 9 4 := by
  apply profile_lower_of_check (N := 8) (K := 3) (R := 22)
    (maxSlice := 22) (target := 152) (φ := phi83better)
    phi83better_sound check94twentytwo_true
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega


def check94twentythree : Bool := checkProfile 8 3 23 23 157 phi83better

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check94twentythree_true : check94twentythree = true := by decide

theorem profile_94_twentythree_ge_157 :
    157 ≤ boundary_profile 23 9 4 := by
  apply profile_lower_of_check (N := 8) (K := 3) (R := 23)
    (maxSlice := 23) (target := 157) (φ := phi83better)
    phi83better_sound check94twentythree_true
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega

def check94twentyfour : Bool := checkProfile 8 3 24 24 162 phi83better

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check94twentyfour_true : check94twentyfour = true := by decide

theorem profile_94_twentyfour_ge_162 :
    162 ≤ boundary_profile 24 9 4 := by
  apply profile_lower_of_check (N := 8) (K := 3) (R := 24)
    (maxSlice := 24) (target := 162) (φ := phi83better)
    phi83better_sound check94twentyfour_true
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega

def check94twentyfive : Bool := checkProfile 8 3 25 25 163 phi83better

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check94twentyfive_true : check94twentyfive = true := by decide

theorem profile_94_twentyfive_ge_163 :
    163 ≤ boundary_profile 25 9 4 := by
  apply profile_lower_of_check (N := 8) (K := 3) (R := 25)
    (maxSlice := 25) (target := 163) (φ := phi83better)
    phi83better_sound check94twentyfive_true
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega

def check94twentysix : Bool := checkProfile 8 3 26 26 168 phi83better

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma check94twentysix_true : check94twentysix = true := by decide

theorem profile_94_twentysix_ge_168 :
    168 ≤ boundary_profile 26 9 4 := by
  apply profile_lower_of_check (N := 8) (K := 3) (R := 26)
    (maxSlice := 26) (target := 168) (φ := phi83better)
    phi83better_sound check94twentysix_true
  · apply exists_card_arrVertex_of_le
    rw [card_arrVertex]
    norm_num [Nat.descFactorial]
  · intro a ha haR
    omega


end

end Arrangement
