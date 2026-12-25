import Arrangement.KUniformCompression
import Arrangement.KUniformSection4Gain
import Arrangement.KappaAllG

/-!
# Section 4: ordinary-deficit compression and true-`σ` merging
-/

namespace Arrangement

open Finset Classical

noncomputable section

/-- Ordinary deficit `Δ(S) = U(S) − σ_K(|S|)`. -/
def deltaDef {n K : ℕ} (S : Finset (ArrVertex n K)) : ℕ :=
  sum_unique_roots S - sigma K S.card

/-- **Compression for the ordinary deficit** `(C)`:
`Δ(π_q(S)) ≤ Δ(S)` for every projection pool. -/
theorem delta_projectionPool_le {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) (hS : 1 ≤ S.card) :
    deltaDef (projectionPool S) ≤ deltaDef S := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp hS
  obtain ⟨v0, hv0⟩ := hSne
  have hnpos : 0 < n := by have := (v0.1 (Fin.last K)).isLt; omega
  let s0 : Fin n := ⟨0, hnpos⟩
  let hM : K + 1 ≤ K + 1 := le_rfl
  let S' : Finset (ArrVertex ((K + 1) * n) (K + 1)) :=
    compressedArr (n := n) (K := K) (M := K + 1) hM S
  let tagZero : Fin ((K + 1) * n) :=
    finProdFinEquiv (Fin.castLE hM (Fin.last K), s0)
  have hslice0 : sliceAt S' tagZero =
      tagArrSet n (K + 1) K (Nat.le_of_succ_le hM) (projectionPool S) := by
    dsimp [S', tagZero]
    exact sliceAt_compressedArr_zero hM S s0 (by simp [s0])
  have hcard0 : (sliceAt S' tagZero).card = (projectionPool S).card := by
    rw [hslice0, card_tagArrSet]
  have hpool' : (projectionPool S').card = (projectionPool S).card := by
    rw [← unique_roots_last_eq_card_pool S']
    dsimp [S']
    exact unique_roots_last_compressedArr hM S
  have hmax : ∀ s : Fin ((K + 1) * n),
      (sliceAt S' s).card ≤ (sliceAt S' tagZero).card := by
    intro s
    rw [hcard0]
    have h := card_sliceAt_le_pool S' s
    rw [hpool'] at h
    exact h
  have hdecomp := sigma_deficit_decomposition S' tagZero hmax
  have hdelta0 : deltaDef (sliceAt S' tagZero) =
      deltaDef (projectionPool S) := by
    unfold deltaDef
    rw [hslice0]
    have hcard : (tagArrSet n (K + 1) K (Nat.le_of_succ_le hM) (projectionPool S)).card =
        (projectionPool S).card := card_tagArrSet _ _ _ _ _
    have hsum : sum_unique_roots
        (tagArrSet n (K + 1) K (Nat.le_of_succ_le hM) (projectionPool S)) =
        sum_unique_roots (projectionPool S) := by
      simpa using sum_unique_roots_tagArrSet n (K + 1) K
        (Nat.le_of_succ_le hM) (projectionPool S)
    rw [hcard, hsum]
  -- each summand in the decomposition is nonnegative, so the slice term is bounded
  have hsum_le : deltaDef (sliceAt S' tagZero) ≤ deltaDef S' := by
    unfold deltaDef
    rw [hdecomp]
    set A := (projectionPool S').card - (sliceAt S' tagZero).card
    set B := (sliceAt S' tagZero).card +
      ∑ s : Fin ((K + 1) * n), sigma K (sliceAt S' s).card -
        sigma (K + 1) S'.card
    set C := ∑ s : Fin ((K + 1) * n),
      (sum_unique_roots (sliceAt S' s) - sigma K (sliceAt S' s).card)
    have hA : 0 ≤ A := Nat.zero_le _
    have hB : 0 ≤ B := by
      have h := sigma_le_max_add_sum S' tagZero hmax
      dsimp [B]
      omega
    have hC : 0 ≤ C := Finset.sum_nonneg (fun s _ => Nat.zero_le _)
    have hslice_le : sum_unique_roots (sliceAt S' tagZero) -
        sigma K (sliceAt S' tagZero).card ≤ C := by
      have hsingle := Finset.single_le_sum
        (s := Finset.univ)
        (f := fun s : Fin ((K + 1) * n) =>
          sum_unique_roots (sliceAt S' s) - sigma K (sliceAt S' s).card)
        (fun s _ => Nat.zero_le _) (Finset.mem_univ tagZero)
      exact hsingle
    exact le_trans hslice_le (by omega)
  have hS'delta : deltaDef S' ≤ deltaDef S := by
    unfold deltaDef
    have hcard := card_compressedArr (n := n) (K := K) (M := K + 1) hM S
    have hsum := sum_unique_roots_compressedArr_le (n := n) (K := K) (M := K + 1) hM S
    dsimp [S']
    rw [hcard]
    exact Nat.sub_le_sub_right hsum _
  calc deltaDef (projectionPool S)
      = deltaDef (sliceAt S' tagZero) := hdelta0.symm
    _ ≤ deltaDef S' := hsum_le
    _ ≤ deltaDef S := hS'delta

/-! ## True-`σ` merging -/

/-- The ordinary slice excess `δ_q = P_q + ∑_s σ_k(a_s) − σ_{k+1}(R)`. -/
def deltaLast {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) : ℕ :=
  (projectionPool S).card + ∑ s : Fin n, sigma K (sliceAt S s).card -
    sigma (K + 1) S.card

/-- Generic excess of a partition represented by `w` on `U`. -/
def sigmaExcess {ι : Type*} (K P R : ℕ) (w : ι → ℕ) (U : Finset ι) : ℕ :=
  P + (∑ x ∈ U, sigma K (w x)) - sigma (K + 1) R

/-- Partition form of Lev--Rudnev `(I3)` for `σ`. -/
lemma sigma_partition_bound {ι : Type*} [DecidableEq ι] {K P R : ℕ}
    (w : ι → ℕ) (U : Finset ι) (hne : U.Nonempty)
    (hsum : ∑ x ∈ U, w x = R)
    (hP : ∀ x ∈ U, w x ≤ P) :
    sigma (K + 1) R ≤ P + ∑ x ∈ U, sigma K (w x) := by
  classical
  obtain ⟨x0, hx0, hmaxx⟩ := Finset.exists_max_image U w hne
  set L : List ℕ := U.toList.map w with hL
  have hsumL : L.sum = R := by
    rw [hL, Finset.sum_map_toList, hsum]
  have hx0mem : w x0 ∈ L := by
    rw [hL]
    exact List.mem_map.mpr ⟨x0, Finset.mem_toList.mpr hx0, rfl⟩
  have hleL : ∀ x ∈ L, x ≤ w x0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hmaxx y (Finset.mem_toList.mp hy)
  have hT := T24_all (K + 1) (by omega) (w x0) L hx0mem hleL
  rw [hsumL] at hT
  have hsumS : (L.map (sigma ((K + 1) - 1))).sum =
      ∑ y ∈ U, sigma K (w y) := by
    rw [hL, List.map_map]
    simp [Function.comp_def]
  rw [hsumS] at hT
  have hwP : w x0 ≤ P := hP x0 hx0
  omega

/-- Generic merge one-step invariants for true `σ`. -/
lemma sigma_merge_step_invariants {ι : Type*} [DecidableEq ι] {K : ℕ} (hK : 1 ≤ K)
    (a : ι → ℕ) (P R : ℕ) (U D : Finset ι) (w : ι → ℕ) (s t : ι)
    (hs : s ∈ U) (ht : t ∈ U) (hst : s ≠ t)
    (hsmall : w s ≤ w t) (hmerge : w s + w t ≤ P)
    (hUD : Disjoint U D)
    (hwpos : ∀ x ∈ U, 1 ≤ w x) (hwP : ∀ x ∈ U, w x ≤ P)
    (hsum : ∑ x ∈ U, w x = R) (hrep : ∀ x ∈ U, a x ≤ w x) :
    let U1 := U.erase s
    let D1 := insert s D
    let w1 := Function.update w t (w s + w t)
    Disjoint U1 D1 ∧ U1 ∪ D1 = U ∪ D ∧
    (∀ x ∈ U1, 1 ≤ w1 x) ∧ (∀ x ∈ U1, w1 x ≤ P) ∧
    (∑ x ∈ U1, w1 x = R) ∧ (∀ x ∈ U1, a x ≤ w1 x) ∧
    U1.card < U.card ∧
    sigmaExcess K P R w U =
      sigmaExcess K P R w1 U1 +
        (sigma K (w s) + sigma K (w t) - sigma K (w s + w t)) ∧
    1 ≤ sigma K (w s) + sigma K (w t) - sigma K (w s + w t) ∧
    sigma K (a s) ≤
      K * (sigma K (w s) + sigma K (w t) - sigma K (w s + w t)) ∧
    (∑ x ∈ D1, sigma K (a x)) +
        K * sigmaExcess K P R w1 U1 ≤
      (∑ x ∈ D, sigma K (a x)) + K * sigmaExcess K P R w U := by
  intro U1 D1 w1
  have hsD : s ∉ D := fun h => Finset.disjoint_left.mp hUD hs h
  have htU1 : t ∈ U1 := Finset.mem_erase.mpr ⟨hst.symm, ht⟩
  have hU1sub : U1 ⊆ U := Finset.erase_subset s U
  have hw1t : w1 t = w s + w t := by simp [w1]
  have hw1_ne : ∀ x, x ≠ t → w1 x = w x := by
    intro x hx; simp [w1, hx]
  have hUD' : Disjoint U1 D1 := by
    rw [Finset.disjoint_left]
    intro x hxU hxD
    rw [Finset.mem_erase] at hxU
    rw [Finset.mem_insert] at hxD
    rcases hxD with rfl | hxD
    · exact hxU.1 rfl
    · exact Finset.disjoint_left.mp hUD hxU.2 hxD
  have hun : U1 ∪ D1 = U ∪ D := by
    ext x
    simp only [U1, D1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro (⟨hxs, hxU⟩ | rfl | hxD)
      · exact Or.inl hxU
      · exact Or.inl hs
      · exact Or.inr hxD
    · rintro (hxU | hxD)
      · by_cases hx : x = s
        · rw [hx]; exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨hx, hxU⟩
      · exact Or.inr (Or.inr hxD)
  have hwpos1 : ∀ x ∈ U1, 1 ≤ w1 x := by
    intro x hx
    rw [Finset.mem_erase] at hx
    by_cases hxt : x = t
    · rw [hxt, hw1t]; have := hwpos t ht; have := hwpos s hs; omega
    · rw [hw1_ne x hxt]; exact hwpos x hx.2
  have hwP1 : ∀ x ∈ U1, w1 x ≤ P := by
    intro x hx
    rw [Finset.mem_erase] at hx
    by_cases hxt : x = t
    · rw [hxt, hw1t]; exact hmerge
    · rw [hw1_ne x hxt]; exact hwP x hx.2
  have hsum1 : ∑ x ∈ U1, w1 x = R := by
    have h1 := Finset.add_sum_erase U1 w1 htU1
    have h2 := Finset.add_sum_erase U w hs
    have h3 := Finset.add_sum_erase (U.erase s) w htU1
    have hrest : ∑ x ∈ U1.erase t, w1 x = ∑ x ∈ (U.erase s).erase t, w x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_erase] at hx
      rw [hw1_ne x hx.1]
    rw [hrest] at h1
    have h1' : ∑ x ∈ U1, w1 x = w1 t + ∑ x ∈ (U.erase s).erase t, w x := h1.symm
    rw [h1', hw1t]
    calc (w s + w t) + ∑ x ∈ (U.erase s).erase t, w x
        = w s + (w t + ∑ x ∈ (U.erase s).erase t, w x) := by ring
      _ = w s + ∑ x ∈ U.erase s, w x := by rw [h3]
      _ = ∑ x ∈ U, w x := h2
      _ = R := hsum
  have hrep1 : ∀ x ∈ U1, a x ≤ w1 x := by
    intro x hx
    rw [Finset.mem_erase] at hx
    by_cases hxt : x = t
    · rw [hxt, hw1t]; have := hrep t ht; have := hrep s hs; omega
    · rw [hw1_ne x hxt]; exact hrep x hx.2
  have hcard : U1.card < U.card := Finset.card_erase_lt_of_mem hs
  -- splitting the σ-sum
  have hsumSig_split : ∑ x ∈ U, sigma K (w x) =
      sigma K (w s) + sigma K (w t) +
        ∑ x ∈ (U.erase s).erase t, sigma K (w x) := by
    rw [← Finset.add_sum_erase U _ hs, ← Finset.add_sum_erase (U.erase s) _ htU1]
    ring
  have hsumSig_new : ∑ x ∈ U1, sigma K (w1 x) =
      sigma K (w s + w t) +
        ∑ x ∈ (U.erase s).erase t, sigma K (w x) := by
    have h1 := Finset.add_sum_erase U1 (fun x => sigma K (w1 x)) htU1
    have hrest : ∑ x ∈ U1.erase t, sigma K (w1 x) =
        ∑ x ∈ (U.erase s).erase t, sigma K (w x) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_erase] at hx
      rw [hw1_ne x hx.1]
    rw [hrest, hw1t] at h1
    exact h1.symm
  set gain := sigma K (w s) + sigma K (w t) - sigma K (w s + w t) with hgain
  have hgain_le : sigma K (w s + w t) ≤ sigma K (w s) + sigma K (w t) :=
    sigma_add_le (by omega : 1 ≤ K) (w s) (w t)
  have hgain_eq : sigma K (w s) + sigma K (w t) =
      sigma K (w s + w t) + gain := by
    dsimp [gain]; omega
  have hexcess : sigmaExcess K P R w U = sigmaExcess K P R w1 U1 + gain := by
    unfold sigmaExcess
    have hwsig := congrArg (fun z => P + z) hsumSig_split
    -- avoid natural subtraction by using the fact gain absorbs the difference
    have hP: 1 ≤ K := hK
    have hle_sig : sigma K (w s + w t) ≤ sigma K (w s) + sigma K (w t) := hgain_le
    have hsum_old : P + ∑ x ∈ U, sigma K (w x) =
        P + (sigma K (w s) + sigma K (w t) +
          ∑ x ∈ (U.erase s).erase t, sigma K (w x)) := by rw [hsumSig_split]
    have hsum_new : P + ∑ x ∈ U1, sigma K (w1 x) =
        P + (sigma K (w s + w t) +
          ∑ x ∈ (U.erase s).erase t, sigma K (w x)) := by rw [hsumSig_new]
    -- all terms at least sigma(K+1)R
    have hbound_old : sigma (K + 1) R ≤ P + ∑ x ∈ U, sigma K (w x) :=
      sigma_partition_bound w U ⟨s, hs⟩ hsum hwP
    have hbound_new : sigma (K + 1) R ≤ P + ∑ x ∈ U1, sigma K (w1 x) :=
      sigma_partition_bound w1 U1 ⟨t, htU1⟩ hsum1 hwP1
    have hA : P + ∑ x ∈ U, sigma K (w x) =
        P + ∑ x ∈ U1, sigma K (w1 x) + gain := by
      rw [hsum_old, hsum_new, hgain_eq]
      omega
    omega
  have hgain_ge_charge : sigma K (w s) ≤ K * gain := by
    have hg := sigma_gain (d := K) hK (hwpos s hs) hsmall
    -- σ(ws) + K σ(ws+wt) ≤ K(σ(ws)+σ(wt))
    have hKmul : K * (sigma K (w s) + sigma K (w t)) =
        K * sigma K (w s + w t) + K * gain := by
      rw [hgain_eq, Nat.mul_add]
    have hg' : sigma K (w s) + K * sigma K (w s + w t) ≤
        K * (sigma K (w s) + sigma K (w t)) := by
      simpa [Nat.add_comm] using hg
    have hstep : sigma K (w s) + K * sigma K (w s + w t) ≤
        K * sigma K (w s + w t) + K * gain := by
      rw [← hKmul]
      exact hg'
    omega
  have hgain_ge_one : 1 ≤ gain := by
    have hsone : 1 ≤ sigma K (w s) := by
      have hmono := Arrangement.sigma_mono K (hwpos s hs : 1 ≤ w s)
      rw [sigma_one hK] at hmono
      exact le_trans hK hmono
    have := Nat.le_trans hsone hgain_ge_charge
    have hKpos : 0 < K := hK
    -- K * gain ≥ 1 implies gain ≥ 1
    by_contra h0
    have hg0 : gain = 0 := by omega
    rw [hg0, Nat.mul_zero] at this
    omega
  have hcharge : sigma K (a s) ≤ K * gain := by
    have hmono := Arrangement.sigma_mono K (hrep s hs)
    exact le_trans hmono hgain_ge_charge
  -- budget inequality from the exact excess update
  have hbudget : (∑ x ∈ D1, sigma K (a x)) + K * sigmaExcess K P R w1 U1 ≤
      (∑ x ∈ D, sigma K (a x)) + K * sigmaExcess K P R w U := by
    have hD1 : ∑ x ∈ D1, sigma K (a x) =
        sigma K (a s) + ∑ x ∈ D, sigma K (a x) := by
      dsimp [D1]; rw [Finset.sum_insert hsD]
    have hbudget0 : sigma K (a s) ≤ K * gain := hcharge
    rw [hD1]
    -- from hexcess: K * old = K * new + K * gain
    have hKold : K * sigmaExcess K P R w U =
        K * sigmaExcess K P R w1 U1 + K * gain := by
      rw [hexcess, Nat.mul_add]
    omega
  exact ⟨hUD', hun, hwpos1, hwP1, hsum1, hrep1, hcard, hexcess,
    hgain_ge_one, hcharge, hbudget⟩


lemma sum_sigma_slice_active {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) :
    ∑ s ∈ activeSlices S, sigma K (sliceAt S s).card =
      ∑ s : Fin n, sigma K (sliceAt S s).card := by
  refine Finset.sum_subset (f := fun s => sigma K (sliceAt S s).card)
    (s₁ := activeSlices S) (s₂ := Finset.univ) (Finset.subset_univ _) ?_
  intro s _ hs
  simp only [activeSlices, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have h0 : (sliceAt S s).card = 0 := by omega
  rw [h0, sigma_zero]

lemma deltaLast_eq_sigmaExcess {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) :
    deltaLast S = sigmaExcess K (projectionPool S).card S.card
      (fun s => (sliceAt S s).card) (activeSlices S) := by
  unfold deltaLast sigmaExcess
  rw [sum_sigma_slice_active]

lemma deltaLast_le_deltaDef {n K : ℕ} (S : Finset (ArrVertex n (K + 1)))
    (hS : 1 ≤ S.card) :
    deltaLast S ≤ deltaDef S := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp hS
  obtain ⟨v0, hv0⟩ := hSne
  have hnpos : 0 < n := by have := (v0.1 (Fin.last K)).isLt; omega
  have hun : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hnpos⟩, Finset.mem_univ _⟩
  obtain ⟨s0, -, hmaxx⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin n)) (fun s => (sliceAt S s).card) hun
  have hmax : ∀ s : Fin n, (sliceAt S s).card ≤ (sliceAt S s0).card :=
    fun s => hmaxx s (Finset.mem_univ _)
  have hdec := sigma_deficit_decomposition S s0 hmax
  have hP := card_sliceAt_le_pool S s0
  have hT := sigma_le_max_add_sum S s0 hmax
  have hDelta : deltaDef S = sum_unique_roots S - sigma (K + 1) S.card := rfl
  unfold deltaLast
  rw [hDelta, hdec]
  omega

/-- Generic finite merge sequence for true `σ`. -/
lemma sigma_merge_aux {ι : Type*} [DecidableEq ι] {K : ℕ} (hK : 1 ≤ K)
    (T : Finset ι) (a : ι → ℕ) (P R delta0 : ℕ) :
    ∀ (n : ℕ) (U D : Finset ι) (w : ι → ℕ), U.card = n →
      Disjoint U D → U ∪ D = T →
      (∀ x ∈ U, 1 ≤ w x) → (∀ x ∈ U, w x ≤ P) →
      (∑ x ∈ U, w x = R) → (∀ x ∈ U, a x ≤ w x) →
      (∑ x ∈ D, sigma K (a x)) + K * sigmaExcess K P R w U ≤ K * delta0 →
      sigmaExcess K P R w U + D.card ≤ delta0 →
      ∃ (U' D' : Finset ι) (w' : ι → ℕ),
        Disjoint U' D' ∧ U' ∪ D' = T ∧
        (∀ x ∈ U', 1 ≤ w' x) ∧ (∀ x ∈ U', w' x ≤ P) ∧
        (∑ x ∈ U', w' x = R) ∧ (∀ x ∈ U', a x ≤ w' x) ∧
        (∀ x ∈ U', ∀ y ∈ U', x ≠ y → P < w' x + w' y) ∧
        (∑ x ∈ D', sigma K (a x)) ≤ K * delta0 ∧
        sigmaExcess K P R w' U' + D'.card ≤ delta0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U D w hcard hUD hunion hwpos hwP hsum hrep hbudget hcount
    by_cases hpair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → P < w x + w y
    · refine ⟨U, D, w, hUD, hunion, hwpos, hwP, hsum, hrep, hpair, ?_, hcount⟩
      have hE := Nat.le_add_right (sigmaExcess K P R w U) D.card
      have hnonneg : 0 ≤ sigmaExcess K P R w U := Nat.zero_le _
      omega
    · push Not at hpair
      obtain ⟨s, hs, t, ht, hst, hnot⟩ := hpair
      have hleP : w s + w t ≤ P := by omega
      have go : ∀ (s t : ι), s ∈ U → t ∈ U → s ≠ t →
          w s ≤ w t → w s + w t ≤ P →
          ∃ (U' D' : Finset ι) (w' : ι → ℕ),
            Disjoint U' D' ∧ U' ∪ D' = T ∧
            (∀ x ∈ U', 1 ≤ w' x) ∧ (∀ x ∈ U', w' x ≤ P) ∧
            (∑ x ∈ U', w' x = R) ∧ (∀ x ∈ U', a x ≤ w' x) ∧
            (∀ x ∈ U', ∀ y ∈ U', x ≠ y → P < w' x + w' y) ∧
            (∑ x ∈ D', sigma K (a x)) ≤ K * delta0 ∧
            sigmaExcess K P R w' U' + D'.card ≤ delta0 := by
        intro s t hs ht hst hsmall hmerge
        let U1 : Finset ι := U.erase s
        let D1 : Finset ι := insert s D
        let w1 : ι → ℕ := Function.update w t (w s + w t)
        have hstep := sigma_merge_step_invariants (K := K) hK a P R U D w s t
          hs ht hst hsmall hmerge hUD hwpos hwP hsum hrep
        dsimp only at hstep
        obtain ⟨hUD1, hun1, hwp1, hwP1, hsum1, hrep1, hcard1, hex, hgain1,
          hcharge1, hbd1⟩ := hstep
        have hcard1' : U1.card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hs
        have hbd1' : (∑ x ∈ D1, sigma K (a x)) + K * sigmaExcess K P R w1 U1 ≤
            K * delta0 := le_trans hbd1 hbudget
        have hD1card : D1.card = D.card + 1 := by
          dsimp [D1]
          have hsD : s ∉ D := fun h => Finset.disjoint_left.mp hUD hs h
          rw [Finset.card_insert_of_notMem hsD]
        have hcount1 : sigmaExcess K P R w1 U1 + D1.card ≤ delta0 := by
          rw [hD1card]
          have : sigmaExcess K P R w U = sigmaExcess K P R w1 U1 +
              (sigma K (w s) + sigma K (w t) - sigma K (w s + w t)) := hex
          omega
        exact ih U1.card hcard1' U1 D1 w1 rfl hUD1 (hun1.trans hunion)
          hwp1 hwP1 hsum1 hrep1 hbd1' hcount1
      by_cases hsmall : w s ≤ w t
      · exact go s t hs ht hst hsmall hleP
      · have hts : w t ≤ w s := by omega
        exact go t s ht hs (Ne.symm hst) hts (by omega)


/-- **Lemma 2 (true-deficit merging).**  On every slice family there is a set
`D` of discarded slices whose total `σ_k` weight is at most `k δ_q`, while the
surviving merged partition has no two parts summing to at most `P_q`, and its
residual excess is at most `δ_q - |D|`. -/
theorem trueMergeLast {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n (K + 1))) (hS : 1 ≤ S.card) :
    ∃ (U' D' : Finset (Fin n)) (w' : Fin n → ℕ),
      Disjoint U' D' ∧ U' ∪ D' = activeSlices S ∧
      (∀ x ∈ U', 1 ≤ w' x) ∧
      (∀ x ∈ U', w' x ≤ (projectionPool S).card) ∧
      (∑ x ∈ U', w' x = S.card) ∧
      (∀ x ∈ U', (sliceAt S x).card ≤ w' x) ∧
      (∀ x ∈ U', ∀ y ∈ U', x ≠ y →
        (projectionPool S).card < w' x + w' y) ∧
      D' ⊆ activeSlices S ∧
      (∑ x ∈ D', sigma K (sliceAt S x).card) ≤ K * deltaLast S ∧
      sigmaExcess K (projectionPool S).card S.card w' U' + D'.card ≤ deltaLast S ∧
      sigmaExcess K (projectionPool S).card S.card w' U' ≤
        deltaLast S - D'.card ∧
      ((activeSlices S).card - D'.card) * (projectionPool S).card <
        2 * S.card := by
  classical
  set P := (projectionPool S).card
  set R := S.card
  set a : Fin n → ℕ := fun s => (sliceAt S s).card
  have hactive_ne : (activeSlices S).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sum_slice_active S
    rw [h] at this
    simp at this
    omega
  have hrun := sigma_merge_aux (K := K) hK (activeSlices S) a P R (deltaLast S)
    (activeSlices S).card (activeSlices S) ∅
    (fun s => (sliceAt S s).card) rfl (by simp) (by simp)
    (fun s hs => by have := (mem_activeSlices.mp hs); omega)
    (fun s _ => card_sliceAt_le_pool S s)
    (sum_slice_active S)
    (fun _ _ => le_rfl)
    (by
      rw [Finset.sum_empty, zero_add, deltaLast_eq_sigmaExcess])
    (by
      rw [Finset.card_empty, add_zero, deltaLast_eq_sigmaExcess])
  obtain ⟨U', D', w', hUD', hun', hwp', hwP', hsum', hrep', hpair', hcharge, hcount⟩ := hrun
  have hDsub : D' ⊆ activeSlices S := by
    intro x hx
    have hxT : x ∈ activeSlices S := by
      rw [← hun']
      exact Finset.mem_union_right _ hx
    exact hxT
  have hnonneg : 0 ≤ sigmaExcess K P R w' U' := Nat.zero_le _
  have hcharge' : (∑ x ∈ D', sigma K (sliceAt S x).card) ≤ K * deltaLast S := by
    dsimp [a] at hcharge ⊢
    have hKg : 0 ≤ K * sigmaExcess K P R w' U' := Nat.zero_le _
    omega
  have hres : sigmaExcess K P R w' U' ≤ deltaLast S - D'.card := by
    have hDle : D'.card ≤ deltaLast S := by omega
    omega
  -- cardinality and pairwise bound
  have hcardT : U'.card + D'.card = (activeSlices S).card := by
    have := congrArg Finset.card hun'
    rw [Finset.card_union_of_disjoint hUD'] at this
    exact this
  have hcarddiff : (activeSlices S).card - D'.card = U'.card := by
    have hsubD := Finset.card_le_card hDsub
    omega
  have hpair_bound : U'.card * P < 2 * R := by
    by_cases hU0 : U'.card = 0
    · have hsum0 : ∑ x ∈ U', w' x = 0 := by simp [Finset.card_eq_zero.mp hU0]
      rw [hsum'] at hsum0
      omega
    have hUpos : 0 < U'.card := Nat.pos_of_ne_zero hU0
    by_cases hU1 : U'.card = 1
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hU1
      subst hx
      have hsumx : w' x = R := by simpa using hsum'
      have hxle : w' x ≤ P := hwP' x (by simp)
      have hPR : P ≤ R := card_pool_le S
      rw [Finset.card_singleton, one_mul]
      omega
    have hU2 : 2 ≤ U'.card := by omega
    set b := U'.card
    have hterm : ∀ x ∈ U', ∀ y ∈ U'.erase x,
        P + 1 ≤ w' x + w' y := by
      intro x hx y hy
      rw [Finset.mem_erase] at hy
      have := hpair' x hx y hy.2 (Ne.symm hy.1)
      omega
    have hge : ∑ x ∈ U', ∑ y ∈ U'.erase x, (P + 1) ≤
        ∑ x ∈ U', ∑ y ∈ U'.erase x, (w' x + w' y) := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      exact hterm x hx y hy
    have hL : ∑ x ∈ U', ∑ y ∈ U'.erase x, (P + 1) =
        b * (b - 1) * (P + 1) := by
      have hinner : ∀ x ∈ U', ∑ y ∈ U'.erase x, (P + 1) =
          (b - 1) * (P + 1) := by
        intro x hx
        rw [Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
      change b * ((b - 1) * (P + 1)) = b * (b - 1) * (P + 1)
      exact (Nat.mul_assoc b (b - 1) (P + 1)).symm
    have hRsum : ∑ x ∈ U', ∑ y ∈ U'.erase x, (w' x + w' y) =
        2 * (b - 1) * R := by
      have hinner : ∀ x ∈ U',
          ∑ y ∈ U'.erase x, (w' x + w' y) =
            (b - 1) * w' x + (R - w' x) := by
        intro x hx
        rw [Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_erase_of_mem hx, smul_eq_mul]
        have hle : w' x ≤ R := by
          rw [← hsum']
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
        congr 1
        have h := Finset.add_sum_erase U' w' hx
        rw [hsum'] at h
        omega
      rw [Finset.sum_congr rfl hinner]
      have h1 : ∑ x ∈ U', (b - 1) * w' x = (b - 1) * R := by
        rw [← Finset.mul_sum, hsum']
      have hle : ∀ x ∈ U', w' x ≤ R := by
        intro x hx
        rw [← hsum']
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
      have h2 : ∑ x ∈ U', (R - w' x) = (b - 1) * R := by
        rw [Finset.sum_tsub_distrib _ hle]
        rw [Finset.sum_const, smul_eq_mul, hsum']
        change b * R - R = (b - 1) * R
        exact (Nat.sub_one_mul b R).symm
      rw [Finset.sum_add_distrib, h1, h2]
      rw [← two_mul ((b - 1) * R), Nat.mul_assoc]
    have hineq : b * (b - 1) * (P + 1) ≤ 2 * (b - 1) * R := by
      rw [← hL, ← hRsum]
      exact hge
    have hb1pos : 0 < b - 1 := by omega
    have hineq' : (b - 1) * (b * (P + 1)) ≤ (b - 1) * (2 * R) := by
      have hl : (b - 1) * (b * (P + 1)) = b * (b - 1) * (P + 1) := by ac_rfl
      have hr : (b - 1) * (2 * R) = 2 * (b - 1) * R := by ac_rfl
      rw [hl, hr]
      exact hineq
    have hcancel : b * (P + 1) ≤ 2 * R := Nat.le_of_mul_le_mul_left hineq' hb1pos
    have : b * P < b * (P + 1) := by
      have hbpos : 0 < b := hUpos
      exact Nat.mul_lt_mul_of_pos_left (show P < P + 1 by omega) hbpos
    omega
  refine ⟨U', D', w', hUD', hun', hwp', hwP', hsum', hrep', hpair',
    hDsub, hcharge', hcount, hres, ?_⟩
  rw [hcarddiff]
  exact hpair_bound


/-! ## Pairing a surviving partition (for Lemma 8) -/

section Pairing

variable {α : Type*}

/-- Sizes obtained by pairing consecutive parts of a list. -/
def pairWeights (w : α → ℕ) : List α → List ℕ
  | [] => []
  | [x] => [w x]
  | x :: y :: t => (w x + w y) :: pairWeights w t

/-- Total `σ`-gain from pairing consecutive parts. -/
def pairGain (K : ℕ) (w : α → ℕ) : List α → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: t =>
      (sigma K (w x) + sigma K (w y) - sigma K (w x + w y)) +
        pairGain K w t

/-- Number of paired entries whose both weights exceed `P/2`. -/
def goodCount (P : ℕ) (w : α → ℕ) : List α → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: t =>
      (if P < 2 * w x ∧ P < 2 * w y then 1 else 0) + goodCount P w t

lemma pairWeights_sum (w : α → ℕ) : ∀ l : List α,
    (pairWeights w l).sum = (l.map w).sum
  | [] => by simp [pairWeights]
  | [_] => by simp [pairWeights]
  | x :: y :: t => by
      simp only [pairWeights, List.sum_cons, List.map_cons]
      rw [pairWeights_sum w t]
      omega

lemma pairWeights_le (w : α → ℕ) (P : ℕ) : ∀ l : List α,
    (∀ x ∈ l, w x ≤ P) → ∀ z ∈ pairWeights w l, z ≤ 2 * P
  | [], _, z, hz => by simp [pairWeights] at hz
  | [x], h, z, hz => by
      simp only [pairWeights, List.mem_singleton] at hz
      subst hz
      have := h x (by simp)
      omega
  | x :: y :: t, h, z, hz => by
      simp only [pairWeights, List.mem_cons] at hz
      rcases hz with rfl | hz
      · have hx := h x (by simp)
        have hy := h y (by simp)
        omega
      · exact pairWeights_le w P t (fun a ha => h a (by simp [ha])) z hz

lemma sigma_pairWeights_gain (K : ℕ) (hK : 1 ≤ K) (w : α → ℕ) :
    ∀ l : List α,
      (l.map (fun x => sigma K (w x))).sum =
        ((pairWeights w l).map (sigma K)).sum + pairGain K w l
  | [] => by simp [pairWeights, pairGain]
  | [_] => by simp [pairWeights, pairGain]
  | x :: y :: t => by
      simp only [List.map_cons, List.sum_cons, pairWeights, pairGain]
      have hadd : sigma K (w x + w y) ≤ sigma K (w x) + sigma K (w y) :=
        sigma_add_le hK (w x) (w y)
      have ih := sigma_pairWeights_gain K hK w t
      omega

/-- At most one part can be at most `P/2` when every two distinct parts sum
to more than `P`. -/
lemma goodCount_no_bad {P : ℕ} {w : α → ℕ} :
    ∀ l : List α, l.Nodup →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ¬(2 * w x ≤ P ∧ 2 * w y ≤ P)) →
      (∀ x ∈ l, P < 2 * w x) →
      l.length ≤ 2 * goodCount P w l + 1
  | [], _, _, _ => by simp
  | [x], _, _, _ => by simp [goodCount]
  | x :: y :: t, hnd, hbad, hgood => by
      have hpair : P < 2 * w x ∧ P < 2 * w y :=
        ⟨hgood x (by simp), hgood y (by simp)⟩
      have htgood : ∀ z ∈ t, P < 2 * w z := fun z hz => hgood z (by simp [hz])
      have htnd : t.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
      have htb : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ¬(2 * w a ≤ P ∧ 2 * w b ≤ P) :=
        fun a ha b hb hne => hbad a (by simp [ha]) b (by simp [hb]) hne
      have ih := goodCount_no_bad t htnd htb htgood
      simp only [goodCount, ite_eq_left hpair, List.length_cons] at ih ⊢
      omega

lemma goodCount_bound {P : ℕ} {w : α → ℕ} :
    ∀ l : List α, l.Nodup →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ¬(2 * w x ≤ P ∧ 2 * w y ≤ P)) →
      l.length ≤ 2 * goodCount P w l + 3
  | [], _, _ => by simp
  | [x], _, _ => by simp [goodCount]
  | [x, y], _, _ => by simp [goodCount]
  | x :: y :: z :: t, hnd, hbad => by
      have hnd_tail := List.nodup_cons.mp hnd
      have hnd_yrest := List.nodup_cons.mp hnd_tail.2
      have hnd_rest : (z :: t).Nodup := hnd_yrest.2
      have hbad_rest : ∀ a ∈ z :: t, ∀ b ∈ z :: t, a ≠ b →
          ¬(2 * w a ≤ P ∧ 2 * w b ≤ P) := by
        intro a ha b hb hne
        exact hbad a (by simp [ha]) b (by simp [hb]) hne
      by_cases hxy : P < 2 * w x ∧ P < 2 * w y
      · have ih := goodCount_bound (z :: t) hnd_rest hbad_rest
        simp only [goodCount, List.length_cons, ite_eq_left hxy] at ih ⊢
        omega
      · have hx_bad_or : 2 * w x ≤ P ∨ 2 * w y ≤ P := by
          by_contra h
          push Not at h
          exact hxy ⟨h.1, h.2⟩
        have hy_not_rest : y ∉ (z :: t) := hnd_yrest.1
        have hrest_good : ∀ a ∈ z :: t, P < 2 * w a := by
          intro a ha
          have hane_x : a ≠ x := by
            intro h
            subst h
            exact hnd_tail.1 (by simp [ha])
          have hane_y : a ≠ y := by
            intro h; subst h; exact hy_not_rest ha
          by_contra hle
          have ha_bad : 2 * w a ≤ P := by omega
          rcases hx_bad_or with hxb | hyb
          · exact hbad x (by simp) a (by simp [ha]) (Ne.symm hane_x) ⟨hxb, ha_bad⟩
          · exact hbad y (by simp) a (by simp [ha]) (Ne.symm hane_y) ⟨hyb, ha_bad⟩
        have ih := goodCount_no_bad (z :: t) hnd_rest hbad_rest hrest_good
        simp only [goodCount, List.length_cons, ite_eq_right hxy] at ih ⊢
        omega

lemma sigma_pair_gain_real {K P x y : ℕ} (hK : 1 ≤ K)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hgood : P < 2 * x ∧ P < 2 * y) :
    (P / 2 : ℝ) ^ (((K : ℝ) - 1) / (K : ℝ)) ≤
      ((sigma K x + sigma K y - sigma K (x + y) : ℕ) : ℝ) := by
  classical
  set a := min x y
  set b := max x y
  have ha1 : 1 ≤ a := by
    dsimp [a]; rcases le_total x y with h | h
    · rw [min_eq_left h]; exact hx
    · rw [min_eq_right h]; exact hy
  have hle : a ≤ b := min_le_max
  have hab : a + b = x + y := by
    dsimp [a, b]; omega
  have hsumσ : sigma K a + sigma K b = sigma K x + sigma K y := by
    dsimp [a, b]
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; omega
  have hgain := sigma_gain (d := K) hK ha1 hle
  have hba : b + a = a + b := Nat.add_comm b a
  rw [hba] at hgain
  have hswap : sigma K b + sigma K a = sigma K a + sigma K b := Nat.add_comm _ _
  rw [hswap, hab, hsumσ] at hgain
  -- hgain : σ a + K σ(x+y) ≤ K (σ x + σ y)
  have hgain_int : sigma K a ≤ K * (sigma K x + sigma K y - sigma K (x + y)) := by
    have hleadd : sigma K (x + y) ≤ sigma K x + sigma K y :=
      sigma_add_le hK x y
    have hgain_part : sigma K (x + y) +
        (sigma K x + sigma K y - sigma K (x + y)) = sigma K x + sigma K y := by
      omega
    have hdist : K * (sigma K x + sigma K y) =
        K * sigma K (x + y) +
          K * (sigma K x + sigma K y - sigma K (x + y)) := by
      calc K * (sigma K x + sigma K y)
          = K * (sigma K (x + y) +
              (sigma K x + sigma K y - sigma K (x + y))) := by rw [hgain_part]
        _ = K * sigma K (x + y) +
              K * (sigma K x + sigma K y - sigma K (x + y)) := Nat.mul_add _ _ _
    omega
  have hlow := sigma_lower_real hK ha1
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hgainR : (sigma K a : ℝ) ≤ (K : ℝ) *
      ((sigma K x + sigma K y - sigma K (x + y) : ℕ) : ℝ) := by
    exact_mod_cast hgain_int
  have hpow_le : (a : ℝ) ^ (((K : ℝ) - 1) / (K : ℝ)) ≤
      ((sigma K x + sigma K y - sigma K (x + y) : ℕ) : ℝ) := by
    have hdiv : (K : ℝ) * (a : ℝ) ^ (((K : ℝ) - 1) / (K : ℝ)) ≤
        (K : ℝ) * ((sigma K x + sigma K y - sigma K (x + y) : ℕ) : ℝ) :=
      le_trans hlow hgainR
    exact (mul_le_mul_iff_right₀ hKpos).mp hdiv
  have hhalf_lt : (P / 2 : ℝ) ≤ (a : ℝ) := by
    have h2a : P < 2 * a := by
      dsimp [a]
      rcases le_total x y with h | h
      · rw [min_eq_left h]; exact hgood.1
      · rw [min_eq_right h]; exact hgood.2
    have : (P : ℝ) < 2 * (a : ℝ) := by exact_mod_cast h2a
    linarith
  have hexp : (0 : ℝ) ≤ ((K : ℝ) - 1) / (K : ℝ) := by
    apply div_nonneg
    · have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    · positivity
  exact le_trans (Real.rpow_le_rpow (by positivity) hhalf_lt hexp) hpow_le

lemma pairGain_ge_good {K P : ℕ} (hK : 1 ≤ K) (w : α → ℕ) :
    ∀ l : List α, (∀ x ∈ l, 1 ≤ w x) →
      (goodCount P w l : ℝ) * (P / 2 : ℝ) ^ (((K : ℝ) - 1) / (K : ℝ)) ≤
        (pairGain K w l : ℝ)
  | [], _ => by simp [goodCount, pairGain]
  | [x], _ => by simp [goodCount, pairGain]
  | x :: y :: t, hpos => by
      have ih := pairGain_ge_good (P := P) hK w t (fun z hz => hpos z (by simp [hz]))
      have hx := hpos x (by simp)
      have hy := hpos y (by simp)
      by_cases hgood : P < 2 * w x ∧ P < 2 * w y
      · have hpair := sigma_pair_gain_real hK hx hy hgood
        simp only [goodCount, pairGain, ite_eq_left hgood, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul]
        have hpair' : (P / 2 : ℝ) ^ (((K : ℝ) - 1) / (K : ℝ)) ≤
            ((sigma K (w x) + sigma K (w y) - sigma K (w x + w y) : ℕ) : ℝ) := hpair
        nlinarith
      · simp only [goodCount, pairGain, ite_eq_right hgood, zero_add]
        have hle : pairGain K w t ≤
            (sigma K (w x) + sigma K (w y) - sigma K (w x + w y)) +
              pairGain K w t :=
          Nat.le_add_left (pairGain K w t)
            (sigma K (w x) + sigma K (w y) - sigma K (w x + w y))
        have hleR : (pairGain K w t : ℝ) ≤
            ((sigma K (w x) + sigma K (w y) - sigma K (w x + w y) +
              pairGain K w t : ℕ) : ℝ) := by exact_mod_cast hle
        exact le_trans ih hleR

end Pairing


lemma list_exists_max_nat : ∀ L : List ℕ, L ≠ [] →
    ∃ a ∈ L, ∀ x ∈ L, x ≤ a
  | [], h => absurd rfl h
  | x :: t, _ => by
      by_cases ht : t = []
      · subst ht
        exact ⟨x, by simp, by intro y hy; simp at hy; omega⟩
      · obtain ⟨a, ha, hmax⟩ := list_exists_max_nat t ht
        by_cases hxa : x ≤ a
        · exact ⟨a, by simp [ha], by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hyt
            · omega
            · exact hmax y hyt⟩
        · refine ⟨x, by simp, ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hyt
          · exact le_rfl
          · have := hmax y hyt
            omega

lemma sigma_list_partition_bound {K : ℕ} (L : List ℕ)
    (P : ℕ) (hP : ∀ x ∈ L, x ≤ P) :
    sigma (K + 1) L.sum ≤ P + (L.map (sigma K)).sum := by
  cases L with
  | nil => simp [sigma_zero]
  | cons x xs =>
      obtain ⟨a, ha, hmax⟩ := list_exists_max_nat (x :: xs) (by simp)
      have hT := T24_all (K + 1) (by omega) a (x :: xs) ha hmax
      have hsumMap : ((x :: xs).map (sigma ((K + 1) - 1))).sum =
          ((x :: xs).map (sigma K)).sum := by
        congr 1
      rw [hsumMap] at hT
      have haP := hP a ha
      omega


lemma half_rpow_pow {K P : ℕ} (hK : 1 ≤ K) :
    (((P : ℝ) / 2) ^ (1 / (K : ℝ))) ^ K = (P : ℝ) / 2 := by
  have hKne : (K : ℝ) ≠ 0 := by positivity
  have hx : (0 : ℝ) ≤ (P : ℝ) / 2 := by positivity
  calc (((P : ℝ) / 2) ^ (1 / (K : ℝ))) ^ K
      = (((P : ℝ) / 2) ^ (1 / (K : ℝ))) ^ ((K : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ = ((P : ℝ) / 2) ^ ((1 / (K : ℝ)) * (K : ℝ)) := by
          rw [← Real.rpow_mul hx]
    _ = (P : ℝ) / 2 := by
          have h1 : (1 / (K : ℝ)) * (K : ℝ) = 1 := by field_simp
          rw [h1, Real.rpow_one]

lemma half_rpow_pos {K P : ℕ} (hP : 1 ≤ P) :
    0 < ((P : ℝ) / 2) ^ (1 / (K : ℝ)) := by
  apply Real.rpow_pos_of_pos
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  positivity

lemma half_rpow_le_P {K P : ℕ} (hK : 1 ≤ K) (hP : 1 ≤ P) :
    ((P : ℝ) / 2) ^ (1 / (K : ℝ)) ≤ (P : ℝ) := by
  set w : ℝ := ((P : ℝ) / 2) ^ (1 / (K : ℝ)) with hwdef
  have hwK : w ^ K = (P : ℝ) / 2 := by
    dsimp [w]
    exact half_rpow_pow hK
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  by_cases hw : w ≤ 1
  · exact le_trans hw hP1
  · have hw1 : 1 ≤ w := le_of_lt (not_le.mp hw)
    have hpow : w ≤ w ^ K := by
      have := pow_le_pow_right₀ hw1 hK
      simpa using this
    rw [hwK] at hpow
    have hhalf : (P : ℝ) / 2 ≤ (P : ℝ) := by linarith
    exact le_trans hpow hhalf

lemma half_rpow_mul_gain {K P : ℕ} (hK : 1 ≤ K) (hP : 1 ≤ P) :
    (((P : ℝ) / 2) ^ (1 / (K : ℝ))) *
      (((P : ℝ) / 2) ^ (((K : ℝ) - 1) / (K : ℝ))) = (P : ℝ) / 2 := by
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hx : (0 : ℝ) < (P : ℝ) / 2 := by positivity
  have hexp : 1 / (K : ℝ) + (((K : ℝ) - 1) / (K : ℝ)) = 1 := by
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
    field_simp
    ring
  rw [← Real.rpow_add hx, hexp, Real.rpow_one]

lemma root_bound_of_small {K P R b' : ℕ} (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hb4 : 4 ≤ b') (hbR : b' * P < 2 * R)
    (hsmall : ((b' - 3 : ℕ) : ℝ) <
      8 * ((P : ℝ) / 2) ^ (1 / (K : ℝ))) :
    ((b' - 3 : ℕ) : ℝ) ≤
      8 * (R : ℝ) ^ (1 / ((K + 1 : ℕ) : ℝ)) := by
  set m : ℕ := b' - 3 with hm
  have hm1 : 1 ≤ m := by omega
  have hb_eq : b' = m + 3 := by omega
  set x : ℝ := (P : ℝ) / 2 with hxdef
  set w : ℝ := x ^ (1 / (K : ℝ)) with hwdef
  set g : ℝ := x ^ (((K : ℝ) - 1) / (K : ℝ)) with hgdef
  have hxpos : 0 < x := by
    have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    dsimp [x]; positivity
  have hwpos : 0 < w := by
    dsimp [w]; exact Real.rpow_pos_of_pos hxpos _
  have hwK : w ^ K = x := by
    dsimp [w, x]
    exact half_rpow_pow hK
  have hm8 : (m : ℝ) / 8 < w := by
    have := hsmall
    dsimp [m, w, x] at this
    linarith
  have hpowlt : ((m : ℝ) / 8) ^ K < x := by
    rw [← hwK]
    exact pow_lt_pow_left₀ hm8 (by positivity : 0 ≤ (m : ℝ) / 8) (by omega : K ≠ 0)
  have hbRr : (b' : ℝ) * (P : ℝ) < 2 * (R : ℝ) := by exact_mod_cast hbR
  have hbpos : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast (show 0 < b' by omega)
  have hRgt : ((m : ℝ) + 3) * ((m : ℝ) / 8) ^ K < (R : ℝ) := by
    have hbm : (b' : ℝ) = (m : ℝ) + 3 := by
      rw [hb_eq]; simp
    have hbx : (b' : ℝ) * x = (b' : ℝ) * (P : ℝ) / 2 := by
      dsimp [x]; ring
    have hmul := mul_lt_mul_of_pos_left hpowlt hbpos
    calc ((m : ℝ) + 3) * ((m : ℝ) / 8) ^ K
        = (b' : ℝ) * ((m : ℝ) / 8) ^ K := by rw [hbm]
      _ < (b' : ℝ) * x := hmul
      _ = (b' : ℝ) * (P : ℝ) / 2 := hbx
      _ < (R : ℝ) := by linarith
  -- clear the division by `8^K`
  have hRclear : ((m : ℝ) + 3) * (m : ℝ) ^ K <
      (R : ℝ) * (8 : ℝ) ^ K := by
    have hdiv : ((m : ℝ) / 8) ^ K = (m : ℝ) ^ K / (8 : ℝ) ^ K := by
      rw [div_pow]
    rw [hdiv] at hRgt
    have h8K : (0 : ℝ) < (8 : ℝ) ^ K := by positivity
    have hRgt' : (((m : ℝ) + 3) * (m : ℝ) ^ K) / (8 : ℝ) ^ K < (R : ℝ) := by
      simpa [mul_div_assoc] using hRgt
    exact (div_lt_iff₀ h8K).mp hRgt'
  have hR8 : 8 * (((m : ℝ) + 3) * (m : ℝ) ^ K) <
      (R : ℝ) * (8 : ℝ) ^ (K + 1) := by
    have := mul_lt_mul_of_pos_left hRclear (by norm_num : (0 : ℝ) < 8)
    calc 8 * (((m : ℝ) + 3) * (m : ℝ) ^ K)
        < 8 * ((R : ℝ) * (8 : ℝ) ^ K) := this
      _ = (R : ℝ) * (8 : ℝ) ^ (K + 1) := by
          rw [pow_succ]
          ring
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hmK_nonneg : (0 : ℝ) ≤ (m : ℝ) ^ K := by positivity
  have hstep : (m : ℝ) ^ (K + 1) ≤ 8 * (((m : ℝ) + 3) * (m : ℝ) ^ K) := by
    rw [pow_succ']
    have hmle : (m : ℝ) ≤ 8 * ((m : ℝ) + 3) := by linarith
    calc (m : ℝ) * (m : ℝ) ^ K
        ≤ (8 * ((m : ℝ) + 3)) * (m : ℝ) ^ K :=
          mul_le_mul_of_nonneg_right hmle hmK_nonneg
      _ = 8 * (((m : ℝ) + 3) * (m : ℝ) ^ K) := by ring
  have hmpow : (m : ℝ) ^ (K + 1) < (8 : ℝ) ^ (K + 1) * (R : ℝ) := by
    have := lt_of_le_of_lt hstep hR8
    simpa [mul_comm, mul_assoc, mul_left_comm] using this
  -- take the `(K+1)`-st root
  have hexp_nonneg : (0 : ℝ) ≤ 1 / ((K + 1 : ℕ) : ℝ) := by positivity
  have htake := Real.rpow_le_rpow (by positivity) (le_of_lt hmpow) hexp_nonneg
  have hlhs : ((m : ℝ) ^ (K + 1)) ^ (1 / ((K + 1 : ℕ) : ℝ)) = (m : ℝ) := by
    rw [← Real.rpow_natCast (m : ℝ) (K + 1), ← Real.rpow_mul hm_nonneg]
    have h1 : ((K + 1 : ℕ) : ℝ) * (1 / ((K + 1 : ℕ) : ℝ)) = 1 := by
      have : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    rw [h1, Real.rpow_one]
  have hrhs : ((8 : ℝ) ^ (K + 1) * (R : ℝ)) ^ (1 / ((K + 1 : ℕ) : ℝ)) =
      (8 : ℝ) * (R : ℝ) ^ (1 / ((K + 1 : ℕ) : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (8 : ℝ) (K + 1), ← Real.rpow_mul (by positivity)]
    have h1 : ((K + 1 : ℕ) : ℝ) * (1 / ((K + 1 : ℕ) : ℝ)) = 1 := by
      have : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    rw [h1, Real.rpow_one]
  rw [hlhs, hrhs] at htake
  exact htake


/-- **Lemma 8 (true-deficit slice count).**  In dimension `K+1`
(`K ≥ 1`), the number of nonempty last-coordinate slices satisfies
`b_q ≤ 3 + 8 |S|^(1/(K+1)) + 8 δ_q`. -/
theorem slices_card_le_true {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n (K + 1))) (hS : 1 ≤ S.card) :
    ((activeSlices S).card : ℝ) ≤
      3 + 8 * (S.card : ℝ) ^ (1 / ((K + 1 : ℕ) : ℝ)) +
        8 * (deltaLast S : ℝ) := by
  classical
  set P := (projectionPool S).card with hPdef
  set R := S.card with hRdef
  have hP1 : 1 ≤ P := by
    -- `S` nonempty gives a vertex, hence at least one projection
    have hSne : S.Nonempty := Finset.card_pos.mp hS
    obtain ⟨v, hv⟩ := hSne
    have : projLast v ∈ projectionPool S := Finset.mem_image.mpr ⟨v, hv, rfl⟩
    exact Finset.card_pos.mpr ⟨projLast v, this⟩
  obtain ⟨U', D', w', hUD', hun', hwp', hwP', hsum', hrep', hpair',
    hDsub, hcharge', hcount, hres, hlast⟩ :=
    trueMergeLast hK S hS
  let l : List (Fin n) := U'.toList
  have hlen : l.length = U'.card := by simp [l]
  have hnodup : l.Nodup := Finset.nodup_toList U'
  have hposL : ∀ x ∈ l, 1 ≤ w' x := by
    intro x hx
    exact hwp' x (Finset.mem_toList.mp hx)
  have hlePL : ∀ x ∈ l, w' x ≤ P := by
    intro x hx
    exact hwP' x (Finset.mem_toList.mp hx)
  have hsumL : (l.map w').sum = R := by
    rw [show l = U'.toList from rfl, Finset.sum_map_toList]
    exact hsum'
  have hbadL : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ¬(2 * w' x ≤ P ∧ 2 * w' y ≤ P) := by
    intro x hx y hy hne hbad
    have hxU : x ∈ U' := Finset.mem_toList.mp hx
    have hyU : y ∈ U' := Finset.mem_toList.mp hy
    have hp := hpair' x hxU y hyU hne
    omega
  -- pairing gain
  let p : List ℕ := pairWeights w' l
  let G : ℕ := pairGain K w' l
  let g : ℕ := goodCount P w' l
  have hsumP : p.sum = R := by
    rw [show p = pairWeights w' l from rfl, pairWeights_sum]
    exact hsumL
  have hle2P : ∀ z ∈ p, z ≤ 2 * P := by
    intro z hz
    exact pairWeights_le w' P l hlePL z hz
  have hlenU : 4 ≤ U'.card → l ≠ [] := by
    intro h hnil
    have : l.length = 0 := by simp [hnil]
    rw [hlen] at this
    omega
  have hExnonneg : 0 ≤ (sigmaExcess K P R w' U' : ℝ) := by
    exact_mod_cast Nat.zero_le _
  -- bound on `U'.card` by `3 + 8 hEx + 8 root`
  have hb'bound : (U'.card : ℝ) ≤
      3 + 8 * (R : ℝ) ^ (1 / ((K + 1 : ℕ) : ℝ)) +
        8 * (sigmaExcess K P R w' U' : ℝ) := by
    by_cases hb3 : U'.card ≤ 3
    · have hroot : 0 ≤ (R : ℝ) ^ (1 / ((K + 1 : ℕ) : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg R) _
      have hh : 0 ≤ (sigmaExcess K P R w' U' : ℝ) := by positivity
      have hb' : (U'.card : ℝ) ≤ 3 := by exact_mod_cast hb3
      linarith
    · have hb4 : 4 ≤ U'.card := by omega
      have hlne : l ≠ [] := hlenU hb4
      -- partition inequality for the paired list
      have hSigPair : sigma (K + 1) R ≤
          2 * P + (p.map (sigma K)).sum := by
        have h := sigma_list_partition_bound (K := K) p (2 * P) hle2P
        rw [hsumP] at h
        exact h
      -- relate `U`-sum and `paired`-sum plus gain
      have hgainSplit : ∑ x ∈ U', sigma K (w' x) =
          (p.map (sigma K)).sum + G := by
        have h := sigma_pairWeights_gain K hK w' l
        rw [← Finset.sum_map_toList U' (fun x => sigma K (w' x))]
        exact h
      have hGP : G ≤ sigmaExcess K P R w' U' + P := by
        unfold sigmaExcess
        rw [hgainSplit]
        omega
      have hGP_real : (G : ℝ) ≤ (sigmaExcess K P R w' U' : ℝ) + P := by
        exact_mod_cast hGP
      -- good-pair count: `(U'.card - 3) ≤ 2 g`
      have hgcountNat : U'.card - 3 ≤ 2 * g := by
        have h := goodCount_bound (P := P) (w := w') l hnodup hbadL
        have hlenb : l.length = U'.card := hlen
        rw [hlenb] at h
        omega
      let m : ℕ := U'.card - 3
      have hm_eq : U'.card = m + 3 := by dsimp [m]; omega
      have hmg : (m : ℝ) ≤ 2 * (g : ℝ) := by
        have := hgcountNat
        dsimp [m] at this ⊢
        exact_mod_cast this
      let w0 : ℝ := (P / 2 : ℝ) ^ (1 / (K : ℝ))
      let R0 : ℝ := (P / 2 : ℝ) ^ (((K : ℝ) - 1) / (K : ℝ))
      have hwpos : 0 < w0 := by
        dsimp [w0]
        exact half_rpow_pos (K := K) hP1
      have hR0nonneg : 0 ≤ R0 := by
        dsimp [R0]
        exact Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg P) (by norm_num)) _
      have hwP : w0 ≤ P := by dsimp [w0]; exact half_rpow_le_P hK hP1
      have hgain_lower : (g : ℝ) * R0 ≤ (G : ℝ) := by
        dsimp [g, G, R0]
        exact pairGain_ge_good (P := P) hK w' l hposL
      by_cases hcase : 8 * w0 ≤ (m : ℝ)
      · -- large surviving-count: residual excess alone pays for `m`
        have hmulwr : w0 * R0 = (P : ℝ) / 2 := by
          dsimp [w0, R0]
          exact half_rpow_mul_gain hK hP1
        have hR0eq : R0 = (P : ℝ) / (2 * w0) := by
          field_simp [ne_of_gt hwpos]
          linarith [hmulwr]
        have hPpos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
        have hmG : ((m : ℝ) / 2) * R0 ≤ (G : ℝ) := by
          have hhalf : (m : ℝ) / 2 ≤ (g : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_right hhalf hR0nonneg |>.trans hgain_lower
        have hmPineq : (P : ℝ) + (m : ℝ) / 8 ≤
            (m : ℝ) * (P : ℝ) / (4 * w0) := by
          rw [le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) hwpos)]
          have h4w : 4 * w0 ≤ (m : ℝ) / 2 := by linarith
          have h1 : (4 * w0) * (P : ℝ) ≤ ((m : ℝ) / 2) * P :=
            mul_le_mul_of_nonneg_right h4w (le_of_lt hPpos)
          have h2 : w0 * ((m : ℝ) / 2) ≤ (P : ℝ) * ((m : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hwP (by positivity)
          nlinarith
        have hmG' : (m : ℝ) * (P : ℝ) / (4 * w0) ≤ (G : ℝ) := by
          calc (m : ℝ) * (P : ℝ) / (4 * w0)
              = ((m : ℝ) / 2) * ((P : ℝ) / (2 * w0)) := by field_simp; ring
            _ = ((m : ℝ) / 2) * R0 := by rw [hR0eq]
            _ ≤ (G : ℝ) := hmG
        have hEx_ge : (m : ℝ) / 8 ≤ (sigmaExcess K P R w' U' : ℝ) := by
          have hGgeP : (P : ℝ) + (m : ℝ) / 8 ≤ (G : ℝ) :=
            le_trans hmPineq hmG'
          linarith [hGP_real]
        have hle8 : (m : ℝ) ≤ 8 * (sigmaExcess K P R w' U' : ℝ) := by linarith
        have hroot : 0 ≤ (R : ℝ) ^ (1 / ((K + 1 : ℕ) : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg R) _
        have hbm : (U'.card : ℝ) = (m : ℝ) + 3 := by
          rw [hm_eq]; simp
        rw [hbm]
        nlinarith
      · -- small surviving-count: count bound via `|S|^(1/(K+1))`
        have hsmall : (m : ℝ) < 8 * w0 := by linarith
        have hbR' : U'.card * P < 2 * R := by
          have hcardUnion := congrArg Finset.card hun'
          rw [Finset.card_union_of_disjoint hUD'] at hcardUnion
          have hdiff : (activeSlices S).card - D'.card = U'.card := by
            have hDle : D'.card ≤ (activeSlices S).card := Finset.card_le_card hDsub
            omega
          rw [hdiff] at hlast
          exact hlast
        have hrootbound : (m : ℝ) ≤
            8 * (R : ℝ) ^ (1 / ((K + 1 : ℕ) : ℝ)) := by
          have hsmall' : (m : ℝ) < 8 * ((P : ℝ) / 2) ^ (1 / (K : ℝ)) := by
            simpa [w0] using hsmall
          have := root_bound_of_small hK hP1 hb4 hbR' hsmall'
          simpa [m] using this
        have hbm : (U'.card : ℝ) = (m : ℝ) + 3 := by
          rw [hm_eq]; simp
        rw [hbm]
        linarith
  -- add the discarded slices `D'`
  have hcardUnion := congrArg Finset.card hun'
  rw [Finset.card_union_of_disjoint hUD'] at hcardUnion
  have hcountR : (sigmaExcess K P R w' U' : ℝ) + (D'.card : ℝ) ≤ (deltaLast S : ℝ) := by
    exact_mod_cast hcount
  have hDnonneg : (0 : ℝ) ≤ (D'.card : ℝ) := by positivity
  have hbcast : ((activeSlices S).card : ℝ) = (U'.card : ℝ) + (D'.card : ℝ) := by
    exact_mod_cast hcardUnion.symm
  rw [hbcast]
  have hDle8 : (D'.card : ℝ) ≤ 8 * (D'.card : ℝ) := by linarith
  -- combine
  have hsum : (U'.card : ℝ) + (D'.card : ℝ) ≤
      3 + 8 * (R : ℝ) ^ (1 / ((K + 1 : ℕ) : ℝ)) +
        8 * (deltaLast S : ℝ) := by
    have h1 : (D'.card : ℝ) ≤ 8 * (sigmaExcess K P R w' U' : ℝ) +
        8 * (D'.card : ℝ) := by linarith [hExnonneg]
    linarith [hb'bound, hcountR, hDle8, hExnonneg]
  simpa [R] using hsum


end

end Arrangement
