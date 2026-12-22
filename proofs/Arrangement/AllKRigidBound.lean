import Arrangement.CollisionBoundClosed
import Arrangement.CubeOrderPartition
import Arrangement.LevRudnevSlopeLinear
import Arrangement.LevRudnevSlope
import Arrangement.LevRudnevDeficit
import Arrangement.FractureArith

/-!
# Dimension-free top collision bound at maximum defect

For every `K ≥ 1` and `R ≥ 1`, a maximum-defect `R`-set in `A(n,K)`
(attains `Σ_c |π_c S| = σ_K(R)`, i.e. defect `cube K R`) has at most
`R * Nat.clog 2 R` cross-collisions.

This formalizes the `Δ(S) = 0` corollary of Proposition R and Lemmas 1–2 of
`docs/all-k-telescoping.md`: a rigid set has an active light coordinate, along
which the slice recurrence telescopes with no dimension-dependent constant.
-/

namespace Arrangement

open Finset Classical

noncomputable section

/-! ## Coordinate permutations and small sets -/

lemma cross_collisions_perm {n k : ℕ} (e : Fin k ≃ Fin k)
    (W : Finset (ArrVertex n k)) :
    cross_collisions (W.map (permEmb e)) = cross_collisions W := by
  have hmult : ∀ w : ArrVertex n k,
      mult (W.map (permEmb e)) (permEmb e w) = mult W w := by
    intro w
    unfold mult
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hp' : w ∈ coord_boundary W (e p) := by
        simpa [coord_boundary_perm] using hp
      exact hp'
    · intro p _ q _ hpq
      exact e.injective hpq
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [coord_boundary_perm]
      have hq' : permEmb e w ∈ (coord_boundary W q).map (permEmb e) :=
        Finset.mem_map.mpr ⟨w, hq, rfl⟩
      simpa [e.apply_symm_apply] using hq'
  rw [cross_collisions_eq_sum, cross_collisions_eq_sum]
  have hsurj : (Finset.univ : Finset (ArrVertex n k)).map (permEmb e) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_map, Finset.card_univ]
  calc
    ∑ w : ArrVertex n k, (mult (W.map (permEmb e)) w - 1)
        = ∑ w ∈ (Finset.univ : Finset (ArrVertex n k)).map (permEmb e),
            (mult (W.map (permEmb e)) w - 1) := by
          rw [hsurj]
    _ = ∑ w : ArrVertex n k, (mult (W.map (permEmb e)) (permEmb e w) - 1) := by
          rw [Finset.sum_map]
    _ = ∑ w : ArrVertex n k, (mult W w - 1) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [hmult w]

lemma mult_le_one_of_card_le_one {n k : ℕ} {S : Finset (ArrVertex n k)}
    (hS : S.card ≤ 1) (w : ArrVertex n k) : mult S w ≤ 1 := by
  by_cases hwS : w ∈ S
  · have h0 : mult S w = 0 := mult_eq_zero_of_mem S hwS
    omega
  · by_contra hgt
    have h2 : 2 ≤ mult S w := by omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    obtain ⟨-, u, hu, hdu⟩ := hp
    obtain ⟨-, v, hv, hdv⟩ := hq
    -- every coordinate of `w` agrees with the unique element of `S`
    obtain ⟨z, rfl⟩ : ∃ z, S = {z} := by
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · exfalso
        have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
        rw [hS0] at hu
        simp at hu
      · have h1 : S.card = 1 := by omega
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
        exact ⟨z, hz⟩
    rw [Finset.mem_singleton] at hu hv
    subst hu; subst hv
    apply hwS
    rw [Finset.mem_singleton]
    apply Subtype.ext
    funext r
    by_cases hr : r = p
    · rw [hr]
      have := congrFun hdv ⟨p, hpq⟩
      simpa [drop_pos] using this
    · have := congrFun hdu ⟨r, hr⟩
      simpa [drop_pos] using this

lemma cross_collisions_eq_zero_of_card_le_one {n k : ℕ}
    {S : Finset (ArrVertex n k)} (hS : S.card ≤ 1) :
    cross_collisions S = 0 := by
  rw [cross_collisions_eq_sum]
  apply Finset.sum_eq_zero
  intro w _
  have h := mult_le_one_of_card_le_one hS w
  omega

/-! ## Rigidity along the last coordinate -/

/-- At a rigid set (`Σ |π_c S| = σ_D(|S|)`), the last-coordinate deficit
decomposition is tight: the projection pool has the maximal slice size, the
Theorem 2.4 inequality is equality, and every slice is itself rigid. -/
lemma rigid_last_slice_decomp {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1)))
    (hU : sum_unique_roots S = sigma (K + 1) S.card)
    (s0 : Fin n) (hmax : ∀ s, (sliceAt S s).card ≤ (sliceAt S s0).card) :
    (projectionPool S).card = (sliceAt S s0).card ∧
    (sliceAt S s0).card + (∑ s : Fin n, sigma K (sliceAt S s).card) =
      sigma (K + 1) S.card ∧
    (∀ s : Fin n, sum_unique_roots (sliceAt S s) =
      sigma K (sliceAt S s).card) := by
  have hdec := sigma_deficit_decomposition S s0 hmax
  set P := (projectionPool S).card
  set a0 := (sliceAt S s0).card
  set sig := sigma (K + 1) S.card
  set ssig := ∑ s : Fin n, sigma K (sliceAt S s).card
  set sdef := ∑ s : Fin n,
    (sum_unique_roots (sliceAt S s) - sigma K (sliceAt S s).card)
  have hPae : a0 ≤ P := card_sliceAt_le_pool S s0
  have hT : sig ≤ a0 + ssig := sigma_le_max_add_sum S s0 hmax
  have hsle : ∀ s : Fin n, sigma K (sliceAt S s).card ≤
      sum_unique_roots (sliceAt S s) := fun s => sigma_le_sum_unique_roots _
  have hsdef : 0 ≤ sdef := Nat.zero_le _
  have hmain : (P - a0) + (a0 + ssig - sig) + sdef = 0 := by
    have hzleft : sum_unique_roots S - sigma (K + 1) S.card = 0 := by omega
    have h := hdec
    rw [hzleft] at h
    exact h.symm
  have hd1 : P - a0 = 0 := by omega
  have hd2 : a0 + ssig - sig = 0 := by omega
  have hd3 : sdef = 0 := by omega
  have hP : P = a0 := by omega
  have hEq : a0 + ssig = sig := by omega
  have hslice : ∀ s : Fin n, sum_unique_roots (sliceAt S s) =
      sigma K (sliceAt S s).card := by
    intro s
    have hnonneg : ∀ t ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ sum_unique_roots (sliceAt S t) - sigma K (sliceAt S t).card :=
      fun t _ => Nat.zero_le _
    have hle : sum_unique_roots (sliceAt S s) - sigma K (sliceAt S s).card ≤ 0 := by
      have := Finset.single_le_sum (f := fun t =>
        sum_unique_roots (sliceAt S t) - sigma K (sliceAt S t).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      dsimp only [sdef] at hd3
      omega
    have hle2 := hsle s
    omega
  exact ⟨hP, hEq, hslice⟩

/-! ## The partition equality and no-merge lemma -/

lemma sum_card_active_slices {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) :
    ∑ s ∈ (Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)),
      (sliceAt S s).card = S.card := by
  rw [← sum_card_sliceAt S]
  refine (Finset.sum_subset (f := fun s : Fin n => (sliceAt S s).card)
    (s₁ := Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card))
    (s₂ := Finset.univ) (Finset.subset_univ _) ?_)
  intro s _ hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  omega

lemma sum_sigma_active_slices {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) :
    ∑ s ∈ (Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)),
      sigma K (sliceAt S s).card =
      ∑ s : Fin n, sigma K (sliceAt S s).card := by
  refine (Finset.sum_subset (f := fun s : Fin n => sigma K (sliceAt S s).card)
    (s₁ := Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card))
    (s₂ := Finset.univ) (Finset.subset_univ _) ?_)
  intro s _ hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have hzero : sliceAt S s = ∅ := Finset.card_eq_zero.mp (by omega)
  rw [hzero, Finset.card_empty, sigma_zero]

lemma sum_Fk_active_slices_linear {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) :
    (∑ s ∈ (Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)),
      sigma K (sliceAt S s).card) +
    (∑ s ∈ (Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)),
      Fk K (sliceAt S s).card) = K * S.card := by
  set T := Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)
  have hpt : ∀ s ∈ T, Fk K (sliceAt S s).card + sigma K (sliceAt S s).card =
      K * (sliceAt S s).card := by
    intro s _
    rw [Fk_eq_cube]
    exact cube_add_sigma K (sliceAt S s).card
  have hsum := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_card_active_slices S] at hsum
  omega

/-- Re-express the tight last-coordinate decomposition as equality in the
recursive defect partition inequality. -/
lemma rigid_Fk_partition_eq {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1)))
    (hU : sum_unique_roots S = sigma (K + 1) S.card)
    (s0 : Fin n) (hmax : ∀ s, (sliceAt S s).card ≤ (sliceAt S s0).card) :
    (∑ s ∈ (Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)),
      Fk K (sliceAt S s).card) + (S.card - (sliceAt S s0).card) =
      Fk (K + 1) S.card := by
  set T := Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)
  set a0 := (sliceAt S s0).card
  set sigD := sigma (K + 1) S.card
  obtain ⟨-, hEq, -⟩ := rigid_last_slice_decomp S hU s0 hmax
  have hEqT : a0 + (∑ s ∈ T, sigma K (sliceAt S s).card) = sigD := by
    change a0 + (∑ s ∈ (Finset.univ.filter
      (fun s : Fin n => 0 < (sliceAt S s).card)), sigma K (sliceAt S s).card) =
      sigma (K + 1) S.card
    rw [← hEq]
    exact congrArg (fun x => a0 + x) (sum_sigma_active_slices (K := K) S)
  have hlin := sum_Fk_active_slices_linear (K := K) S
  change (∑ s ∈ T, sigma K (sliceAt S s).card) +
    (∑ s ∈ T, Fk K (sliceAt S s).card) = K * S.card at hlin
  have hD : Fk (K + 1) S.card + sigD = (K + 1) * S.card := by
    rw [Fk_eq_cube]
    exact cube_add_sigma (K + 1) S.card
  have ha0R : a0 ≤ S.card := by
    have hcard_s0 : a0 = (S.filter (fun v => lastSym v = s0)).card :=
      card_sliceAt S s0
    rw [hcard_s0]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hRmul : (K + 1) * S.card = K * S.card + S.card := by ring
  omega

lemma Fk_lt_add {K a b : ℕ} (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Fk K a + Fk K b < Fk K (a + b) := by
  have h := (LR_all K hK).2 a b ha hb
  rw [Fk_eq_cube, Fk_eq_cube, Fk_eq_cube]
  unfold cube
  have e : K * (a + b) = K * a + K * b := by ring
  have h1 := sigma_le_mul K a
  have h2 := sigma_le_mul K b
  omega

/-- The merged-partition contradiction: in a tight partition, two distinct
positive parts cannot have sum at most the largest part. -/
lemma rigid_partition_pair_sum_gt {ι : Type*} [DecidableEq ι] [Fintype ι]
    {K R : ℕ} (hK : 1 ≤ K) (T : Finset ι) (a : ι → ℕ)
    (hpos : ∀ i ∈ T, 1 ≤ a i) (hsum : ∑ i ∈ T, a i = R)
    (s0 : ι) (hs0 : s0 ∈ T) (hmax : ∀ i ∈ T, a i ≤ a s0)
    (htight : (∑ i ∈ T, Fk K (a i)) + (R - a s0) = Fk (K + 1) R)
    {s1 s2 : ι} (hs1 : s1 ∈ T) (hs2 : s2 ∈ T) (h12 : s1 ≠ s2) :
    a s0 < a s1 + a s2 := by
  by_contra hle
  have hle' : a s1 + a s2 ≤ a s0 := le_of_not_gt hle
  have hs0ne1 : s0 ≠ s1 := by
    intro h; subst h
    have := hpos s2 hs2
    omega
  have hs0ne2 : s0 ≠ s2 := by
    intro h; subst h
    have := hpos s1 hs1
    omega
  set Trest := (T.erase s1).erase s2 with hTrest
  set T' : Finset (Option ι) := insert none (Trest.image some) with hT'
  set b : Option ι → ℕ := fun o => Option.elim o (a s1 + a s2) a with hb
  have hTnon : T'.Nonempty := ⟨some s0, by
    rw [hT']
    apply Finset.mem_insert.mpr
    right
    refine Finset.mem_image.mpr ⟨s0, ?_, rfl⟩
    rw [hTrest]
    exact Finset.mem_erase.mpr ⟨hs0ne2, Finset.mem_erase.mpr ⟨hs0ne1, hs0⟩⟩⟩
  have hmem_s1 : s1 ∈ T := hs1
  have hs2erase : s2 ∈ T.erase s1 :=
    Finset.mem_erase.mpr ⟨Ne.symm h12, hs2⟩
  have h1 := Finset.add_sum_erase T a hs1
  have h2 := Finset.add_sum_erase (T.erase s1) a hs2erase
  rw [hsum] at h1
  rw [← hTrest] at h2
  have hsumTrest : ∑ i ∈ Trest, a i = R - a s1 - a s2 := by omega
  have hpair_le : a s1 + a s2 ≤ R := by
    have hsub : ({s1, s2} : Finset ι) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hs1
      · exact hs2
    have hle : ∑ x ∈ ({s1, s2} : Finset ι), a x ≤ ∑ x ∈ T, a x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair h12, hsum] at hle
    exact hle
  have hsumT' : ∑ o ∈ T', b o = R := by
    have hnmem : none ∉ Trest.image some := by
      intro hm
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      exact Option.some_ne_none i hi
    rw [hT', Finset.sum_insert hnmem, hb]
    simp only [Option.elim_none]
    have hmap : ∑ i ∈ Trest.image some, b i = ∑ i ∈ Trest, a i := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro i _
        simp [hb]
      · intro i _ j _ hij
        exact Option.some.inj hij
    rw [hmap, hsumTrest]
    omega
  have hsup : T'.sup' hTnon b = a s0 := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro o ho
      rw [hT'] at ho
      rcases Finset.mem_insert.mp ho with rfl | ho
      · simp [hb]
        exact hle'
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho
        exact hmax i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
    · exact Finset.le_sup' b (show some s0 ∈ T' from by
        rw [hT']
        apply Finset.mem_insert.mpr
        right
        refine Finset.mem_image.mpr ⟨s0, ?_, rfl⟩
        rw [hTrest]
        exact Finset.mem_erase.mpr ⟨hs0ne2, Finset.mem_erase.mpr ⟨hs0ne1, hs0⟩⟩)
  have hRpos : 1 ≤ R := by
    have := hpos s0 hs0
    rw [← hsum]
    exact le_trans this (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs0)
  have hpart := Fk_partition_score_lower (K := K) T' hTnon b hsumT' hRpos
  rw [hsup] at hpart
  -- Compute both side sums explicitly.
  have hnew : ∑ o ∈ T', Fk K (b o) =
      Fk K (a s1 + a s2) + ∑ i ∈ Trest, Fk K (a i) := by
    have hnmem : none ∉ Trest.image some := by
      intro hm
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      exact Option.some_ne_none i hi
    rw [hT', Finset.sum_insert hnmem, hb]
    simp only [Option.elim_none]
    rw [Finset.sum_image]
    · apply congrArg _; apply Finset.sum_congr rfl; intro i _; simp
    · intro i _ j _ hij; exact Option.some.inj hij
  have hold : ∑ i ∈ T, Fk K (a i) =
      Fk K (a s1) + Fk K (a s2) + ∑ i ∈ Trest, Fk K (a i) := by
    have h1 := Finset.add_sum_erase T (fun i => Fk K (a i)) hs1
    have h2 := Finset.add_sum_erase (T.erase s1) (fun i => Fk K (a i)) hs2erase
    rw [← hTrest] at h2
    omega
  have hle_new : Fk K (a s1 + a s2) + ∑ i ∈ Trest, Fk K (a i) ≤
      ∑ i ∈ T, Fk K (a i) := by
    rw [hnew] at hpart
    have hpart_old : Fk K (a s1 + a s2) + ∑ i ∈ Trest, Fk K (a i) +
        (R - a s0) ≤ (∑ i ∈ T, Fk K (a i)) + (R - a s0) := by
      rw [htight]
      exact hpart
    omega
  have hgt := Fk_lt_add hK (hpos s1 hs1) (hpos s2 hs2)
  rw [hold] at hle_new
  omega

/-! ## Rotating a chosen coordinate to the last position -/

/-- Reorder coordinates so that `q` becomes the last coordinate. -/
def rotToLast {n K : ℕ} (q : Fin (K + 1)) (S : Finset (ArrVertex n (K + 1))) :
    Finset (ArrVertex n (K + 1)) :=
  S.map (permEmb (Equiv.swap (Fin.last K) q))

lemma lastSym_perm_swap {n K : ℕ} (q : Fin (K + 1)) (v : ArrVertex n (K + 1)) :
    lastSym (permEmb (Equiv.swap (Fin.last K) q) v) = v.1 q := by
  change v.1 (Equiv.swap (Fin.last K) q (Fin.last K)) = v.1 q
  rw [Equiv.swap_apply_left]

lemma card_sliceAt_rotToLast {n K : ℕ} (q : Fin (K + 1))
    (S : Finset (ArrVertex n (K + 1))) (s : Fin n) :
    (sliceAt (rotToLast q S) s).card =
      (S.filter (fun v => v.1 q = s)).card := by
  let e : Fin (K + 1) ≃ Fin (K + 1) := Equiv.swap (Fin.last K) q
  rw [card_sliceAt]
  symm
  refine Finset.card_bij (fun v _ => permEmb e v) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    constructor
    · rw [rotToLast]
      exact Finset.mem_map_of_mem _ hv.1
    · rw [show permEmb e = permEmb (Equiv.swap (Fin.last K) q) from rfl]
      rw [lastSym_perm_swap]
      exact hv.2
  · intro u _ v _ huv
    exact (permEmb e).injective huv
  · intro w hw
    rw [Finset.mem_filter] at hw
    have hwm : w ∈ S.map (permEmb e) := by
      simpa [rotToLast, e] using hw.1
    obtain ⟨v, hv, hvw⟩ := Finset.mem_map.mp hwm
    refine ⟨v, ?_, hvw⟩
    rw [Finset.mem_filter]
    constructor
    · exact hv
    · have hlast : lastSym (permEmb e v) = s := by
        rw [hvw]
        exact hw.2
      have hlast' : lastSym (permEmb e v) = v.1 q := by
        simpa [e] using lastSym_perm_swap q v
      exact hlast'.symm.trans hlast

lemma image_lastSym_rotToLast {n K : ℕ} (q : Fin (K + 1))
    (S : Finset (ArrVertex n (K + 1))) :
    (rotToLast q S).image lastSym = S.image (fun v => v.1 q) := by
  ext s
  constructor
  · intro hs
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
    rw [rotToLast, Finset.mem_map] at hw
    obtain ⟨v, hv, hvw⟩ := hw
    refine Finset.mem_image.mpr ⟨v, hv, ?_⟩
    rw [← hvw, lastSym_perm_swap]
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_image.mpr ⟨permEmb (Equiv.swap (Fin.last K) q) v, ?_, ?_⟩
    · rw [rotToLast]
      exact Finset.mem_map_of_mem _ hv
    · rw [lastSym_perm_swap]

lemma sum_unique_roots_rotToLast {n K : ℕ} (q : Fin (K + 1))
    (S : Finset (ArrVertex n (K + 1))) :
    sum_unique_roots (rotToLast q S) = sum_unique_roots S := by
  rw [rotToLast]
  exact sum_unique_roots_perm _ S

lemma cross_collisions_rotToLast {n K : ℕ} (q : Fin (K + 1))
    (S : Finset (ArrVertex n (K + 1))) :
    cross_collisions (rotToLast q S) = cross_collisions S := by
  rw [rotToLast]
  exact cross_collisions_perm _ S

lemma card_active_slices_eq_image {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) :
    (Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)).card =
      (S.image lastSym).card := by
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hs
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hs
    rw [mem_sliceAt] at hw
    obtain ⟨v, hv, hvs, -⟩ := hw
    exact ⟨v, hv, hvs⟩
  · rintro ⟨v, hv, hvs⟩
    exact Finset.card_pos.mpr ⟨projLast v, mem_sliceAt.mpr ⟨v, hv, hvs, rfl⟩⟩

/-- If the last coordinate is active and heavy, a rigid set has at most two
positive slices along it. This is Lemma 2 plus the start of Proposition R. -/
lemma rigid_last_active_card_le_two_of_heavy {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n (K + 1)))
    (hU : sum_unique_roots S = sigma (K + 1) S.card)
    (s0 : Fin n) (hmax : ∀ s, (sliceAt S s).card ≤ (sliceAt S s0).card)
    (hR2 : 2 ≤ S.card)
    (hheavy : ∃ s : Fin n,
      2 ^ (Nat.clog 2 S.card - 1) < (sliceAt S s).card) :
    (Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)).card ≤ 2 := by
  let T := Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)
  let a : Fin n → ℕ := fun s => (sliceAt S s).card
  change T.card ≤ 2
  have hdpos : 1 ≤ Nat.clog 2 S.card := Nat.clog_pos (by norm_num) hR2
  have hRpow : S.card ≤ 2 ^ Nat.clog 2 S.card := Nat.le_pow_clog (by norm_num) S.card
  have hpow : 2 ^ Nat.clog 2 S.card = 2 * 2 ^ (Nat.clog 2 S.card - 1) := by
    calc
      2 ^ Nat.clog 2 S.card = 2 ^ ((Nat.clog 2 S.card - 1) + 1) := by
        congr 1; omega
      _ = 2 ^ (Nat.clog 2 S.card - 1) * 2 := by rw [pow_succ]
      _ = 2 * 2 ^ (Nat.clog 2 S.card - 1) := by rw [mul_comm]
  obtain ⟨sh, hsh⟩ := hheavy
  have hthr : 2 ^ (Nat.clog 2 S.card - 1) < (sliceAt S s0).card := by
    have := hmax sh
    omega
  have hRle : S.card ≤ 2 * 2 ^ (Nat.clog 2 S.card - 1) := by
    simpa [hpow] using hRpow
  have hRlt : S.card < 2 * (sliceAt S s0).card := by omega
  have hRa0 : S.card - (sliceAt S s0).card < (sliceAt S s0).card := by omega
  have hpos : ∀ s ∈ T, 1 ≤ a s := by
    intro s hs
    exact (Finset.mem_filter.mp hs).2
  have hsum : ∑ s ∈ T, a s = S.card := by
    dsimp [T, a]
    exact sum_card_active_slices (K := K) S
  have htight : (∑ s ∈ T, Fk K (a s)) + (S.card - (sliceAt S s0).card) =
      Fk (K + 1) S.card := by
    dsimp [T, a]
    exact rigid_Fk_partition_eq S hU s0 hmax
  have hs0T : s0 ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpowpos : 0 < 2 ^ (Nat.clog 2 S.card - 1) := pow_pos (by norm_num) _
    omega
  by_contra hnot
  have hcard3 : 3 ≤ T.card := by omega
  have herase2 : 2 ≤ (T.erase s0).card := by
    rw [Finset.card_erase_of_mem hs0T]
    omega
  obtain ⟨s1, hs1e, s2, hs2e, h12⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (T.erase s0).card)
  have hs1T : s1 ∈ T := Finset.mem_of_mem_erase hs1e
  have hs2T : s2 ∈ T := Finset.mem_of_mem_erase hs2e
  have hgt := rigid_partition_pair_sum_gt (K := K) hK T a hpos hsum s0 hs0T
    (fun i _ => hmax i) htight hs1T hs2T h12
  have hsub : ({s1, s2} : Finset (Fin n)) ⊆ T.erase s0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hs1e
    · exact hs2e
  have hpairle : a s1 + a s2 ≤ ∑ s ∈ T.erase s0, a s := by
    have hle : ∑ x ∈ ({s1, s2} : Finset (Fin n)), a x ≤ ∑ x ∈ T.erase s0, a x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    rwa [Finset.sum_pair h12] at hle
  have hEraseSum : (sliceAt S s0).card + ∑ s ∈ T.erase s0, a s = S.card := by
    have := Finset.add_sum_erase T a hs0T
    rw [hsum] at this
    exact this
  dsimp [a] at hgt hpairle hEraseSum
  omega


lemma card_le_prod_coord_images {n d : ℕ} (T : Finset (ArrVertex n d)) :
    T.card ≤ ∏ c : Fin d, (T.image (fun v => v.1 c)).card := by
  let f : ArrVertex n d → (∀ c : Fin d, Fin n) := fun v c => v.1 c
  have hinj : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    funext c
    exact congrFun h c
  have hsub : T.image f ⊆
      Fintype.piFinset (fun c : Fin d => T.image (fun v => v.1 c)) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    rw [Fintype.mem_piFinset]
    intro c
    exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
  calc
    T.card = (T.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Fintype.piFinset (fun c : Fin d => T.image (fun v => v.1 c))).card :=
      Finset.card_le_card hsub
    _ = ∏ c : Fin d, (T.image (fun v => v.1 c)).card := Fintype.card_piFinset _

lemma card_le_two_pow_of_coord_images_le_two {n d : ℕ}
    (T : Finset (ArrVertex n d))
    (hcoord : ∀ c : Fin d, (T.image (fun v => v.1 c)).card ≤ 2) :
    T.card ≤ 2 ^ d := by
  calc
    T.card ≤ ∏ c : Fin d, (T.image (fun v => v.1 c)).card :=
      card_le_prod_coord_images T
    _ ≤ ∏ _c : Fin d, 2 :=
      Finset.prod_le_prod (fun c _ => hcoord c)
    _ = 2 ^ d := by simp

lemma exists_active_coord_of_card_ge_two {n d : ℕ} {S : Finset (ArrVertex n d)}
    (hS : 2 ≤ S.card) : ∃ q : Fin d, 2 ≤ (S.image (fun v => v.1 q)).card := by
  by_contra hno
  have hall : ∀ q : Fin d, (S.image (fun v => v.1 q)).card ≤ 1 := by
    intro q
    by_contra hq
    exact hno ⟨q, by omega⟩
  have hprod := card_le_prod_coord_images S
  have hle1 : ∏ q : Fin d, (S.image (fun v => v.1 q)).card ≤ 1 := by
    calc
      ∏ q : Fin d, (S.image (fun v => v.1 q)).card ≤ ∏ _q : Fin d, 1 :=
        Finset.prod_le_prod (fun q _ => hall q)
      _ = 1 := by simp
  omega

lemma image_coord_rotToLast {n K : ℕ} (q : Fin (K + 1))
    (S : Finset (ArrVertex n (K + 1))) (c : Fin (K + 1)) :
    (rotToLast q S).image (fun w => w.1 c) =
      S.image (fun v => v.1 ((Equiv.swap (Fin.last K) q) c)) := by
  let e : Fin (K + 1) ≃ Fin (K + 1) := Equiv.swap (Fin.last K) q
  ext s
  constructor
  · intro hs
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
    have hwm : w ∈ S.map (permEmb e) := by
      simpa [rotToLast, e] using hw
    obtain ⟨v, hv, hvw⟩ := Finset.mem_map.mp hwm
    refine Finset.mem_image.mpr ⟨v, hv, ?_⟩
    rw [← hvw]
    rfl
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_image.mpr ⟨permEmb e v, ?_, rfl⟩
    rw [rotToLast]
    exact Finset.mem_map_of_mem _ hv

lemma card_sliceAt_le_two_pow_of_coord_images_le_two {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1)))
    (hcoord : ∀ c : Fin (K + 1), (S.image (fun v => v.1 c)).card ≤ 2)
    (s : Fin n) :
    (sliceAt S s).card ≤ 2 ^ K := by
  apply card_le_two_pow_of_coord_images_le_two (d := K) (T := sliceAt S s)
  intro c
  have hsub : (sliceAt S s).image (fun w => w.1 c) ⊆
      S.image (fun v => v.1 c.castSucc) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_sliceAt] at hw
    obtain ⟨v, hv, hvs, hproj⟩ := hw
    refine Finset.mem_image.mpr ⟨v, hv, ?_⟩
    rw [← hproj]
    rfl
  exact (Finset.card_le_card hsub).trans (hcoord c.castSucc)


lemma rigid_coord_image_card_le_two_of_heavy {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n (K + 1)))
    (hU : sum_unique_roots S = sigma (K + 1) S.card)
    (q : Fin (K + 1))
    (hheavy : ∃ s : Fin n,
      2 ^ (Nat.clog 2 S.card - 1) < (S.filter (fun v => v.1 q = s)).card)
    (hact : 2 ≤ (S.image (fun v => v.1 q)).card) :
    (S.image (fun v => v.1 q)).card ≤ 2 := by
  let S' := rotToLast q S
  have hcardS' : S'.card = S.card := by simp [S', rotToLast]
  have hU' : sum_unique_roots S' = sigma (K + 1) S'.card := by
    rw [hcardS']
    dsimp [S']
    rw [sum_unique_roots_rotToLast]
    exact hU
  have hR2 : 2 ≤ S'.card := by
    have him := Finset.card_image_le (s := S) (f := fun v : ArrVertex n (K + 1) => v.1 q)
    omega
  have hnonempty : (S.image (fun v => v.1 q)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨sym, hsym⟩ := hnonempty
  obtain ⟨v0, hv0, -⟩ := Finset.mem_image.mp hsym
  have : Nonempty (Fin n) := ⟨v0.1 ⟨0, Nat.succ_pos K⟩⟩
  obtain ⟨s0, -, hs0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun s => (sliceAt S' s).card) Finset.univ_nonempty
  have hmax : ∀ s : Fin n, (sliceAt S' s).card ≤ (sliceAt S' s0).card :=
    fun s => hs0 s (Finset.mem_univ _)
  have hheavy' : ∃ s : Fin n,
      2 ^ (Nat.clog 2 S'.card - 1) < (sliceAt S' s).card := by
    obtain ⟨sh, hsh⟩ := hheavy
    rw [hcardS']
    refine ⟨sh, ?_⟩
    rw [show (sliceAt S' sh).card =
      (S.filter (fun v => v.1 q = sh)).card from card_sliceAt_rotToLast q S sh]
    exact hsh
  have hle := rigid_last_active_card_le_two_of_heavy hK S' hU' s0 hmax hR2 hheavy'
  have himgLast : (S'.image lastSym).card = (S.image (fun v => v.1 q)).card := by
    dsimp [S']
    rw [image_lastSym_rotToLast]
  have hacteq : (Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S' s).card)).card =
      (S.image (fun v => v.1 q)).card := by
    rw [card_active_slices_eq_image S', himgLast]
  rwa [hacteq] at hle

lemma rigid_exists_active_light {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n (K + 1)))
    (hU : sum_unique_roots S = sigma (K + 1) S.card)
    (hR2 : 2 ≤ S.card) :
    ∃ q : Fin (K + 1), 2 ≤ (S.image (fun v => v.1 q)).card ∧
      ∀ s : Fin n, (S.filter (fun v => v.1 q = s)).card ≤
        2 ^ (Nat.clog 2 S.card - 1) := by
  obtain ⟨q0, hq0⟩ := exists_active_coord_of_card_ge_two (d := K + 1) hR2
  by_contra hno
  push Not at hno
  have hcoord2 : ∀ c : Fin (K + 1), (S.image (fun v => v.1 c)).card ≤ 2 := by
    intro c
    by_cases hc : 2 ≤ (S.image (fun v => v.1 c)).card
    · obtain ⟨s, hs⟩ := hno c hc
      exact rigid_coord_image_card_le_two_of_heavy hK S hU c ⟨s, hs⟩ hc
    · omega
  let S' := rotToLast q0 S
  have hcardS' : S'.card = S.card := by simp [S', rotToLast]
  have hU' : sum_unique_roots S' = sigma (K + 1) S'.card := by
    rw [hcardS']
    dsimp [S']
    rw [sum_unique_roots_rotToLast]
    exact hU
  have hR2' : 2 ≤ S'.card := by omega
  have hcoord2' : ∀ c : Fin (K + 1), (S'.image (fun v => v.1 c)).card ≤ 2 := by
    intro c
    dsimp [S']
    rw [image_coord_rotToLast]
    exact hcoord2 _
  obtain ⟨sh, hsh⟩ := hno q0 hq0
  have hheavy' : ∃ s : Fin n,
      2 ^ (Nat.clog 2 S'.card - 1) < (sliceAt S' s).card := by
    rw [hcardS']
    refine ⟨sh, ?_⟩
    rw [show (sliceAt S' sh).card =
      (S.filter (fun v => v.1 q0 = sh)).card from card_sliceAt_rotToLast q0 S sh]
    exact hsh
  have hnonempty : (S.image (fun v => v.1 q0)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨sym, hsym⟩ := hnonempty
  obtain ⟨v0, hv0, -⟩ := Finset.mem_image.mp hsym
  have : Nonempty (Fin n) := ⟨v0.1 ⟨0, Nat.succ_pos K⟩⟩
  obtain ⟨s0, -, hs0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun s => (sliceAt S' s).card) Finset.univ_nonempty
  have hmax : ∀ s : Fin n, (sliceAt S' s).card ≤ (sliceAt S' s0).card :=
    fun s => hs0 s (Finset.mem_univ _)
  obtain ⟨-, hEq, -⟩ := rigid_last_slice_decomp S' hU' s0 hmax
  let T := Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S' s).card)
  have hTcard : T.card = 2 := by
    have h1 := card_active_slices_eq_image S'
    have h2 : (S'.image lastSym).card = (S.image (fun v => v.1 q0)).card := by
      dsimp [S']
      rw [image_lastSym_rotToLast]
    have hle := hcoord2 q0
    dsimp [T]
    omega
  have hs0T : s0 ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpowpos : 0 < 2 ^ (Nat.clog 2 S'.card - 1) := pow_pos (by norm_num) _
    obtain ⟨sh', hsh'⟩ := hheavy'
    have hmax' := hmax sh'
    omega
  have herase : (T.erase s0).card = 1 := by
    rw [Finset.card_erase_of_mem hs0T]
    omega
  obtain ⟨s1, hs1eq⟩ := Finset.card_eq_one.mp herase
  have hs1e : s1 ∈ T.erase s0 := by
    rw [hs1eq]
    simp
  have hs1T : s1 ∈ T := Finset.mem_of_mem_erase hs1e
  have hs1ne : s1 ≠ s0 := (Finset.mem_erase.mp hs1e).1
  have hTeq : T = {s0, s1} := by
    ext x
    constructor
    · intro hx
      by_cases hx0 : x = s0
      · simp [hx0]
      · have hxe : x ∈ T.erase s0 := Finset.mem_erase.mpr ⟨hx0, hx⟩
        rw [hs1eq] at hxe
        simp only [Finset.mem_singleton] at hxe
        simp [hxe]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hs0T
      · exact hs1T
  have h01 : s0 ≠ s1 := Ne.symm hs1ne
  let a0 := (sliceAt S' s0).card
  let a1 := (sliceAt S' s1).card
  have hsumCard : a0 + a1 = S'.card := by
    have hsum := sum_card_active_slices (K := K) S'
    have hsumT : ∑ s ∈ T, (sliceAt S' s).card = S'.card := by
      dsimp [T]
      exact hsum
    rw [hTeq, Finset.sum_pair h01] at hsumT
    exact hsumT
  have hsumSigma : a0 + (sigma K a0 + sigma K a1) = sigma (K + 1) S'.card := by
    have hEqT : a0 + (∑ s ∈ T, sigma K (sliceAt S' s).card) =
        sigma (K + 1) S'.card := by
      rw [← hEq]
      have hsum := sum_sigma_active_slices (K := K) S'
      have hsumT : ∑ s ∈ T, sigma K (sliceAt S' s).card =
          ∑ s : Fin n, sigma K (sliceAt S' s).card := by
        dsimp [T]
        exact hsum
      rw [hsumT]
    have hp : ∑ s ∈ T, sigma K (sliceAt S' s).card = sigma K a0 + sigma K a1 := by
      rw [hTeq, Finset.sum_pair h01]
    rw [hp] at hEqT
    omega
  have ha0pos : 1 ≤ a0 := by
    have : 0 < a0 := (Finset.mem_filter.mp hs0T).2
    omega
  have ha1pos : 1 ≤ a1 := by
    have : 0 < a1 := (Finset.mem_filter.mp hs1T).2
    omega
  have ha0le : a0 ≤ 2 ^ K :=
    card_sliceAt_le_two_pow_of_coord_images_le_two S' hcoord2' s0
  have ha1le : a1 ≤ 2 ^ K :=
    card_sliceAt_le_two_pow_of_coord_images_le_two S' hcoord2' s1
  have hRleD : S'.card ≤ 2 ^ (K + 1) :=
    card_le_two_pow_of_coord_images_le_two S' hcoord2'
  have hpowD : (2 : ℕ) ^ (K + 1) = 2 * 2 ^ K := by
    rw [pow_succ]
    ring
  have hRcond : S'.card ≤ 3 * 2 ^ K := by omega
  have hσR : sigma (K + 1) S'.card + E_seq S'.card = (K + 1) * S'.card :=
    (sigma_add_E_seq_eq_iff (K := K + 1) (R := S'.card) (by omega)
      (by omega : 1 ≤ S'.card)).2 hRcond
  have hpowK : (2 : ℕ) ^ K = 2 * 2 ^ (K - 1) := by
    calc
      2 ^ K = 2 ^ ((K - 1) + 1) := by congr 1; omega
      _ = 2 ^ (K - 1) * 2 := by rw [pow_succ]
      _ = 2 * 2 ^ (K - 1) := by rw [mul_comm]
  have ha0cond : a0 ≤ 3 * 2 ^ (K - 1) := by omega
  have ha1cond : a1 ≤ 3 * 2 ^ (K - 1) := by omega
  have hσa0 : sigma K a0 + E_seq a0 = K * a0 :=
    (sigma_add_E_seq_eq_iff (K := K) (R := a0) hK ha0pos).2 ha0cond
  have hσa1 : sigma K a1 + E_seq a1 = K * a1 :=
    (sigma_add_E_seq_eq_iff (K := K) (R := a1) hK ha1pos).2 ha1cond
  have hEeq : E_seq S'.card = E_seq a0 + E_seq a1 + a1 := by
    have hmulK : K * S'.card = K * a0 + K * a1 := by
      rw [← hsumCard, Nat.mul_add]
    have hmulD : (K + 1) * S'.card = K * S'.card + S'.card := by ring
    omega
  -- top-bit split
  let m := Nat.clog 2 S'.card - 1
  have hdpos : 1 ≤ Nat.clog 2 S'.card := Nat.clog_pos (by norm_num) hR2'
  have h2m_lt : 2 ^ m < S'.card := by
    have h := Nat.pow_pred_clog_lt_self 2 (x := S'.card) (by omega)
    simpa [m, Nat.pred_eq_sub_one] using h
  have hR_le_pow : S'.card ≤ 2 ^ Nat.clog 2 S'.card :=
    Nat.le_pow_clog (by norm_num) S'.card
  have hpowclog : 2 ^ Nat.clog 2 S'.card = 2 * 2 ^ m := by
    calc
      2 ^ Nat.clog 2 S'.card = 2 ^ (m + 1) := by
        congr 1; dsimp [m]; omega
      _ = 2 ^ m * 2 := by rw [pow_succ]
      _ = 2 * 2 ^ m := by rw [mul_comm]
  have hR_le_2m : S'.card ≤ 2 * 2 ^ m := by
    simpa [hpowclog] using hR_le_pow
  let r := S'.card - 2 ^ m
  let x := a0 - 2 ^ m
  have hr_le : r ≤ 2 ^ m := by dsimp [r]; omega
  have hr_pos : 1 ≤ r := by dsimp [r]; omega
  have hheavy_a0 : 2 ^ m < a0 := by
    obtain ⟨sh', hsh'⟩ := hheavy'
    have hmax' := hmax sh'
    dsimp [m]
    omega
  have hx_pos : 1 ≤ x := by dsimp [x]; omega
  have hx_le : x ≤ 2 ^ m := by
    have : x ≤ r := by dsimp [x, r]; omega
    omega
  have hr_eq : r = x + a1 := by
    dsimp [r, x]
    omega
  have ha1_le_m : a1 ≤ 2 ^ m := by omega
  have hR_eq : S'.card = 2 ^ m + r := by dsimp [r]; omega
  have ha0_eq : a0 = 2 ^ m + x := by dsimp [x]; omega
  have hER : E_seq S'.card = E_seq (2 ^ m) + E_seq r + r := by
    have h := E_two_pow_add' m r hr_le
    rw [← hR_eq] at h
    exact h
  have hEa0 : E_seq a0 = E_seq (2 ^ m) + E_seq x + x := by
    have h := E_two_pow_add' m x hx_le
    rw [← ha0_eq] at h
    exact h
  have hErEq : E_seq r = E_seq x + E_seq a1 := by omega
  have hmin : 1 ≤ min x a1 := le_min hx_pos ha1pos
  have hsuper := E_add_min_le x a1
  have hsuper' : E_seq x + E_seq a1 + min x a1 ≤ E_seq r := by
    rw [hr_eq]
    exact hsuper
  omega


lemma card_mul_max_lt_two_mul_sum {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (a : ι → ℕ) (s0 : ι)
    (hpos : ∀ i ∈ T, 1 ≤ a i) (hs0 : s0 ∈ T)
    (hmax : ∀ i ∈ T, a i ≤ a s0)
    (hpair : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → a s0 < a i + a j) :
    T.card * a s0 < 2 * (∑ i ∈ T, a i) := by
  set b := T.card with hb
  set P := a s0 with hP
  set R := ∑ i ∈ T, a i with hR
  have hbpos : 1 ≤ b := Finset.card_pos.mpr ⟨s0, hs0⟩
  by_cases hb1 : b = 1
  · have hT : T = {s0} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hb1
      have hxs : x = s0 := by
        have hmem : s0 = x := by
          have := hs0
          rw [hx] at this
          simpa using this
        exact hmem.symm
      subst hxs
      exact hx
    have hRval : R = P := by
      dsimp [R, P]
      rw [hT, Finset.sum_singleton]
    have hPpos : 1 ≤ P := hpos s0 hs0
    rw [hb1, hRval]
    omega
  have hb2 : 2 ≤ b := by omega
  -- double-sum inequality
  have hge : ∑ s ∈ T, ∑ t ∈ (T.erase s), (P + 1) ≤
      ∑ s ∈ T, ∑ t ∈ (T.erase s), (a s + a t) := by
    apply Finset.sum_le_sum
    intro s hs
    apply Finset.sum_le_sum
    intro t ht
    have hts : t ≠ s := (Finset.mem_erase.mp ht).1
    have htT : t ∈ T := (Finset.mem_erase.mp ht).2
    have hgt := hpair s hs t htT (Ne.symm hts)
    omega
  have hL : ∑ s ∈ T, ∑ t ∈ (T.erase s), (P + 1) = b * (b - 1) * (P + 1) := by
    have hinner : ∀ s ∈ T, ∑ t ∈ (T.erase s), (P + 1) = (b - 1) * (P + 1) := by
      intro s hs
      rw [Finset.sum_const, Finset.card_erase_of_mem hs, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    simp only [hb]
    ring
  have hinnerR : ∀ s ∈ T,
      ∑ t ∈ (T.erase s), (a s + a t) = (b - 1) * a s + (R - a s) := by
    intro s hs
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hs, smul_eq_mul]
    have hsum_erase : ∑ t ∈ T.erase s, a t = R - a s := by
      have h := Finset.add_sum_erase T a hs
      dsimp [R] at h ⊢
      omega
    rw [hsum_erase]
  have hRsum : ∑ s ∈ T, ((b - 1) * a s + (R - a s)) = 2 * (b - 1) * R := by
    have hle : ∀ s ∈ T, a s ≤ R := by
      intro s hs
      dsimp [R]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs
    have h1 : ∑ s ∈ T, ((b - 1) * a s) = (b - 1) * R := by
      rw [← Finset.mul_sum]
    have h2 : ∑ s ∈ T, (R - a s) = (b - 1) * R := by
      rw [Finset.sum_tsub_distrib _ (fun s hs => hle s hs)]
      rw [Finset.sum_const, smul_eq_mul]
      exact (Nat.sub_one_mul b R).symm
    rw [Finset.sum_add_distrib, h1, h2]
    ring
  have hRsum' : ∑ s ∈ T, ∑ t ∈ (T.erase s), (a s + a t) = 2 * (b - 1) * R := by
    rw [← hRsum]
    exact Finset.sum_congr rfl hinnerR
  have hineq : b * (b - 1) * (P + 1) ≤ 2 * (b - 1) * R := by
    rw [← hL, ← hRsum']
    exact hge
  have hcancel : b * (P + 1) ≤ 2 * R := by
    have hb1pos : 0 < b - 1 := by omega
    have hineq' : (b - 1) * (b * (P + 1)) ≤ (b - 1) * (2 * R) := by
      calc
        (b - 1) * (b * (P + 1)) = b * (b - 1) * (P + 1) := by ring
        _ ≤ 2 * (b - 1) * R := hineq
        _ = (b - 1) * (2 * R) := by ring
    exact Nat.le_of_mul_le_mul_left hineq' hb1pos
  have hP1 : b * (P + 1) = b * P + b := by rw [Nat.mul_add, mul_one]
  have hbP : b * P < 2 * R := by
    have := hcancel
    rw [hP1] at this
    omega
  dsimp [b, P, R] at hbP ⊢
  exact hbP

lemma exists_pos_slice {n K : ℕ} (S : Finset (ArrVertex n (K + 1)))
    (hS : 0 < S.card) :
    ∃ s : Fin n, 0 < (sliceAt S s).card := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hS
  refine ⟨lastSym v, ?_⟩
  exact Finset.card_pos.mpr ⟨projLast v, mem_sliceAt.mpr ⟨v, hv, rfl, rfl⟩⟩

/-- In a rigid set with a light last coordinate, the total slice boundary
inside the projection pool is at most the volume. -/
lemma rigid_last_boundary_sum_le_card {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n (K + 1)))
    (hU : sum_unique_roots S = sigma (K + 1) S.card)
    (s0 : Fin n) (hmax : ∀ s, (sliceAt S s).card ≤ (sliceAt S s0).card)
    (_hlight : ∀ s : Fin n,
      (sliceAt S s).card ≤ 2 ^ (Nat.clog 2 S.card - 1))
    (hR2 : 2 ≤ S.card) :
    (∑ s : Fin n,
      (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card) ≤ S.card := by
  let T := Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)
  let a : Fin n → ℕ := fun s => (sliceAt S s).card
  let B : Fin n → ℕ := fun s =>
    (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card
  obtain ⟨hP, -, -⟩ := rigid_last_slice_decomp S hU s0 hmax
  have hP' : (projectionPool S).card = a s0 := by
    dsimp [a]
    exact hP
  have hpos : ∀ s ∈ T, 1 ≤ a s := by
    intro s hs
    exact (Finset.mem_filter.mp hs).2
  have hsum : ∑ s ∈ T, a s = S.card := by
    dsimp [T, a]
    exact sum_card_active_slices (K := K) S
  have htight : (∑ s ∈ T, Fk K (a s)) + (S.card - a s0) = Fk (K + 1) S.card := by
    dsimp [T, a]
    exact rigid_Fk_partition_eq S hU s0 hmax
  have hs0T : s0 ∈ T := by
    obtain ⟨sp, hsp⟩ := exists_pos_slice S (by omega)
    have hmaxp : a sp ≤ a s0 := hmax sp
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [a] at hmaxp ⊢
    omega
  have hpair : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → a s0 < a i + a j := by
    intro i hi j hj hij
    exact rigid_partition_pair_sum_gt (K := K) hK T a hpos hsum s0 hs0T
      (fun i _ => hmax i) htight hi hj hij
  have hbP := card_mul_max_lt_two_mul_sum T a s0 hpos hs0T
    (fun i _ => hmax i) hpair
  have hbP' : T.card * (projectionPool S).card < 2 * S.card := by
    rw [hP', ← hsum]
    exact hbP
  -- Bound each boundary piece by `P - a_s` on active slices.
  have hBsle : ∀ s ∈ T, B s ≤ (projectionPool S).card - a s := by
    intro s hs
    have hQsub : sliceAt S s ⊆ projectionPool S := sliceAt_subset_pool S s
    have hsub : sliceBoundary s (sliceAt S s) ∩ projectionPool S ⊆
        projectionPool S \ sliceAt S s := by
      intro w hw
      rw [Finset.mem_inter] at hw
      rw [Finset.mem_sdiff]
      refine ⟨hw.2, ?_⟩
      exact (mem_sliceBoundary_iff.mp hw.1).2.1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hQsub] at hcard
    exact hcard
  have hsumB : (∑ s : Fin n, B s) = ∑ s ∈ T, B s := by
    refine (Finset.sum_subset (f := B) (s₁ := T) (s₂ := Finset.univ)
      (Finset.subset_univ _) ?_).symm
    intro s _ hs
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hzero : sliceAt S s = ∅ := Finset.card_eq_zero.mp (by omega)
    dsimp [B]
    simp [sliceBoundary, hzero]
  have hsumBle : ∑ s ∈ T, B s ≤
      ∑ s ∈ T, ((projectionPool S).card - a s) :=
    Finset.sum_le_sum hBsle
  have haleP : ∀ s ∈ T, a s ≤ (projectionPool S).card := by
    intro s hs
    rw [hP']
    exact hmax s
  have hsumSub : ∑ s ∈ T, ((projectionPool S).card - a s) =
      T.card * (projectionPool S).card - S.card := by
    rw [Finset.sum_tsub_distrib _ (fun s hs => haleP s hs)]
    rw [Finset.sum_const, smul_eq_mul, hsum]
  dsimp [B] at hsumB hsumBle ⊢
  have hfin : ∑ s : Fin n,
      (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card ≤
      T.card * (projectionPool S).card - S.card := by
    rw [hsumB]
    exact hsumBle.trans_eq hsumSub
  omega

/-- In a rigid set with a light last coordinate, the `CL` drop is at least `R`. -/
lemma rigid_last_clog_drop_ge_card {n K : ℕ} (_hK : 1 ≤ K)
    (S : Finset (ArrVertex n (K + 1)))
    (hlight : ∀ s : Fin n,
      (sliceAt S s).card ≤ 2 ^ (Nat.clog 2 S.card - 1))
    (hR2 : 2 ≤ S.card) :
    (∑ s : Fin n,
      (sliceAt S s).card * Nat.clog 2 (sliceAt S s).card) + S.card ≤
      S.card * Nat.clog 2 S.card := by
  let T := Finset.univ.filter (fun s : Fin n => 0 < (sliceAt S s).card)
  let a : Fin n → ℕ := fun s => (sliceAt S s).card
  let d := Nat.clog 2 S.card
  have hdpos : 1 ≤ d := Nat.clog_pos (by norm_num) hR2
  have hsum : ∑ s ∈ T, a s = S.card := by
    dsimp [T, a]
    exact sum_card_active_slices (K := K) S
  have hterm : ∀ s ∈ T, a s * Nat.clog 2 (a s) ≤ a s * (d - 1) := by
    intro s hs
    have hcl : Nat.clog 2 (a s) ≤ d - 1 := by
      apply Nat.clog_le_of_le_pow
      dsimp [a, d]
      exact hlight s
    exact Nat.mul_le_mul_left (a s) hcl
  have hsumT : ∑ s ∈ T, a s * Nat.clog 2 (a s) ≤ S.card * (d - 1) := by
    calc
      ∑ s ∈ T, a s * Nat.clog 2 (a s)
          ≤ ∑ s ∈ T, a s * (d - 1) := Finset.sum_le_sum hterm
      _ = (∑ s ∈ T, a s) * (d - 1) := by rw [Finset.sum_mul]
      _ = S.card * (d - 1) := by rw [hsum]
  have hsumAll : ∑ s : Fin n, a s * Nat.clog 2 (a s) =
      ∑ s ∈ T, a s * Nat.clog 2 (a s) := by
    refine (Finset.sum_subset (f := fun s => a s * Nat.clog 2 (a s))
      (s₁ := T) (s₂ := Finset.univ) (Finset.subset_univ _) ?_).symm
    intro s _ hs
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hzero : a s = 0 := by
      dsimp [a]
      omega
    simp [hzero]
  have hRd : S.card * d = S.card * (d - 1) + S.card := by
    calc
      S.card * d = S.card * ((d - 1) + 1) := by congr 1; omega
      _ = S.card * (d - 1) + S.card * 1 := by rw [Nat.mul_add]
      _ = S.card * (d - 1) + S.card := by rw [mul_one]
  dsimp [d] at hsumT hRd ⊢
  dsimp [a] at hsumT hsumAll ⊢
  omega


/-- **Dimension-free rigid collision bound.** If `S ⊆ A(n,D)` has zero defect
over the real `σ_D`, then its cross-collision count is at most
`|S| ⌈log₂ |S|⌉`, uniformly in `D`. -/
theorem rigid_cross_collisions_le_clog :
    ∀ (D : ℕ), 1 ≤ D → ∀ {n : ℕ} (S : Finset (ArrVertex n D)),
      sum_unique_roots S = sigma D S.card →
      cross_collisions S ≤ S.card * Nat.clog 2 S.card := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base =>
      intro n S hU
      have hX : cross_collisions S = 0 := by
        rw [cross_collisions_eq_sum]
        apply Finset.sum_eq_zero
        intro w _
        have hm : mult S w ≤ 1 := by
          unfold mult
          calc
            (Finset.univ.filter (fun p : Fin 1 =>
                w ∈ coord_boundary S p)).card ≤
                (Finset.univ : Finset (Fin 1)).card :=
              Finset.card_filter_le _ _
            _ = 1 := by simp
        omega
      rw [hX]
      exact Nat.zero_le _
  | succ K hK ih =>
      intro n S hU
      by_cases hR1 : S.card ≤ 1
      · have hX := cross_collisions_eq_zero_of_card_le_one hR1
        rw [hX]
        exact Nat.zero_le _
      have hR2 : 2 ≤ S.card := by omega
      cases n with
      | zero =>
          exfalso
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          exact Fin.elim0 (v.1 ⟨0, Nat.succ_pos K⟩)
      | succ m =>
          obtain ⟨q, hqact, hqlight⟩ := rigid_exists_active_light hK S hU hR2
          let S' := rotToLast q S
          have hcardS' : S'.card = S.card := by simp [S', rotToLast]
          have hU' : sum_unique_roots S' = sigma (K + 1) S'.card := by
            rw [hcardS']
            dsimp [S']
            rw [sum_unique_roots_rotToLast]
            exact hU
          have hR2' : 2 ≤ S'.card := by omega
          have hlight' : ∀ s : Fin (m + 1),
              (sliceAt S' s).card ≤ 2 ^ (Nat.clog 2 S'.card - 1) := by
            intro s
            calc
              (sliceAt S' s).card =
                  (S.filter (fun v => v.1 q = s)).card :=
                card_sliceAt_rotToLast q S s
              _ ≤ 2 ^ (Nat.clog 2 S.card - 1) := hqlight s
              _ = 2 ^ (Nat.clog 2 S'.card - 1) := by rw [hcardS']
          have : Nonempty (Fin (m + 1)) := ⟨⟨0, Nat.succ_pos m⟩⟩
          obtain ⟨s0, -, hs0⟩ := Finset.exists_max_image
            (Finset.univ : Finset (Fin (m + 1)))
            (fun s => (sliceAt S' s).card) Finset.univ_nonempty
          have hmax : ∀ s : Fin (m + 1),
              (sliceAt S' s).card ≤ (sliceAt S' s0).card :=
            fun s => hs0 s (Finset.mem_univ _)
          obtain ⟨-, -, hsliceRigid⟩ := rigid_last_slice_decomp S' hU' s0 hmax
          have hB := rigid_last_boundary_sum_le_card hK S' hU' s0 hmax hlight' hR2'
          have hCL := rigid_last_clog_drop_ge_card hK S' hlight' hR2'
          have hXQ : ∑ s : Fin (m + 1), cross_collisions
              (restrictFinset s (sliceAt S' s) (fun _ hx => sliceAt_avoids S' s hx)) ≤
              ∑ s : Fin (m + 1),
                (sliceAt S' s).card * Nat.clog 2 (sliceAt S' s).card := by
            apply Finset.sum_le_sum
            intro s _
            let Q := restrictFinset s (sliceAt S' s) (fun _ hx => sliceAt_avoids S' s hx)
            have hcardQ : Q.card = (sliceAt S' s).card :=
              card_restrictFinset s (sliceAt S' s) (fun _ hx => sliceAt_avoids S' s hx)
            have hUQ : sum_unique_roots Q = sigma K Q.card := by
              rw [hcardQ]
              dsimp [Q]
              rw [mdc_sum_unique_roots_restrictFinset]
              exact hsliceRigid s
            have h := ih Q hUQ
            rw [hcardQ] at h
            exact h
          have hrec := cross_collisions_slice_recurrence S'
          have hbound : cross_collisions S' ≤
              (∑ s : Fin (m + 1),
                (sliceAt S' s).card * Nat.clog 2 (sliceAt S' s).card) + S'.card := by
            rw [hrec]
            exact add_le_add hXQ hB
          calc
            cross_collisions S = cross_collisions S' :=
              (cross_collisions_rotToLast q S).symm
            _ ≤ S'.card * Nat.clog 2 S'.card := hbound.trans hCL
            _ = S.card * Nat.clog 2 S.card := by rw [hcardS']

/-- **Dimension-free top collision bound at maximum defect.** For all
`K, R ≥ 1`, the maximum cross-collision count among maximum-defect `R`-sets
(the `Δ = 0` regime) is at most `R ⌈log₂ R⌉`. -/
theorem collisionMax_top_le_clog {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    collisionMax K R (maxRealizedDefect K R) ≤ R * Nat.clog 2 R := by
  rw [maxRealizedDefect_eq_cube hK hR]
  unfold collisionMax
  apply Finset.sup_le
  intro W hW
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
  obtain ⟨hWcard, hWdef⟩ := hW
  have hsigR : sigma K R ≤ sum_unique_roots W := by
    have h := sigma_le_sum_unique_roots W
    have hEq : sigma K W.card = sigma K R := by rw [hWcard]
    rwa [hEq] at h
  have hUle : sum_unique_roots W ≤ R * K :=
    sum_unique_roots_le_rk R W hWcard
  have hU : sum_unique_roots W = sigma K R := by
    unfold DefectVal cube at hWdef
    have e : R * K = K * R := Nat.mul_comm _ _
    omega
  have hUW : sum_unique_roots W = sigma K W.card := by
    rw [hWcard]
    exact hU
  have hX := rigid_cross_collisions_le_clog K hK W hUW
  have hRHS : W.card * Nat.clog 2 W.card = R * Nat.clog 2 R := by rw [hWcard]
  exact hX.trans (le_of_eq hRHS)

/-- Cube-defect form of `collisionMax_top_le_clog`. -/
theorem collisionMax_cube_le_clog {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    collisionMax K R (cube K R) ≤ R * Nat.clog 2 R := by
  rw [← maxRealizedDefect_eq_cube hK hR]
  exact collisionMax_top_le_clog hK hR


end

end Arrangement
