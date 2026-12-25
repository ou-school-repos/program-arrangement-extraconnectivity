import Arrangement.LevRudnevAttain
import Arrangement.EseqAttainmentResearch

/-!
# Bounds on the slope threshold for fixed `K`

`2 X(W) ≤ (Σ_p |π_p W|)²` for every set `W`, so at maximum defect
`2 C_max ≤ σ_K(R)²`.  With the diagonal lower bound this gives
`2 (R² - R) ≤ σ_K(R)² + 2 μ*(K,R) · cube K R`.  Since `cube K R ≤ K R` and
`σ_K(R) = o(R)` for fixed `K`, `μ*(K,R)` grows at least linearly in `R`.
Applying the same root bound at every defect level gives
`μ*(K,R) ≤ (σ_K(R)² + 2σ_K(R) + cube K R + 1)/2`, which is `O(R^(2-2/K))`.
-/

namespace Arrangement

open Finset Classical

/-- Every cross collision is seen by an ordered pair of coordinate boundaries. -/
theorem two_mul_cross_collisions_le_overlaps {n k : ℕ} (W : Finset (ArrVertex n k)) :
    2 * cross_collisions W ≤ ∑ x ∈ (Finset.univ : Finset (Fin k)).offDiag,
      (coord_boundary W x.1 ∩ coord_boundary W x.2).card := by
  set E := Finset.univ.filter (fun v => v ∉ W ∧ ∃ u ∈ W, arr_adjacent u v) with hE
  set M : ArrVertex n k → Finset (Fin k) :=
    fun w => Finset.univ.filter (fun p => w ∈ coord_boundary W p) with hM
  have hsub : ∀ p, coord_boundary W p ⊆ E := by
    intro p w hw
    simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨hwW, v, hv, hd⟩ := hw
    simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hwW, v, hv, ?_⟩
    unfold arr_adjacent
    rw [Finset.card_eq_one]
    refine ⟨p, ?_⟩
    have hoff : ∀ q, q ≠ p → w.val q = v.val q := fun q hq => congrFun hd ⟨q, hq⟩
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hq
      exact h (hoff q hq).symm
    · rintro rfl h
      apply hwW
      have : w = v := by
        apply Subtype.ext; funext r
        by_cases hr : r = q
        · rw [hr]; exact h.symm
        · exact hoff r hr
      rwa [this]
  have htotal : total_coord_edges W = ∑ w ∈ E, (M w).card := by
    unfold total_coord_edges
    have h1 : ∀ p, (coord_boundary W p).card =
        ∑ w ∈ E, if w ∈ coord_boundary W p then 1 else 0 := by
      intro p
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub p)]
      simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_boole]
    simp [hM]
  have hX : cross_collisions W ≤ ∑ w ∈ E, ((M w).card - 1) := by
    unfold cross_collisions
    have hext : external_neighbors W = E.card := rfl
    rw [htotal, hext]
    have : ∑ w ∈ E, (M w).card ≤ ∑ w ∈ E, (((M w).card - 1) + 1) :=
      Finset.sum_le_sum (fun _ _ => by omega)
    rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones] at this
    exact Nat.sub_le_iff_le_add.mpr this
  have hpair : ∀ w, 2 * ((M w).card - 1) ≤ (M w).offDiag.card := by
    intro w
    rw [Finset.offDiag_card]
    rcases Nat.lt_or_ge (M w).card 2 with h | h
    · omega
    · obtain ⟨j, hj⟩ : ∃ j, (M w).card = j + 2 := ⟨(M w).card - 2, by omega⟩
      have h2 : (j + 2) * (j + 2) = j * j + 4 * j + 4 := by ring
      rw [hj, h2]; omega
  have hswap : ∑ w ∈ E, (M w).offDiag.card =
      ∑ x ∈ (Finset.univ : Finset (Fin k)).offDiag,
        (E.filter (fun w => w ∈ coord_boundary W x.1 ∧ w ∈ coord_boundary W x.2)).card := by
    have h1 : ∀ w, (M w).offDiag.card = ∑ x ∈ (Finset.univ : Finset (Fin k)).offDiag,
        if w ∈ coord_boundary W x.1 ∧ w ∈ coord_boundary W x.2 then 1 else 0 := by
      intro w
      rw [Finset.sum_boole]
      simp only [Nat.cast_id]
      congr 1
      ext x
      simp only [hM, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_boole]; simp
  have hcap : ∀ x ∈ (Finset.univ : Finset (Fin k)).offDiag,
      E.filter (fun w => w ∈ coord_boundary W x.1 ∧ w ∈ coord_boundary W x.2)
        = coord_boundary W x.1 ∩ coord_boundary W x.2 := by
    intro x _
    ext w
    simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun h => h.2, fun h => ⟨hsub _ h.1, h⟩⟩
  calc 2 * cross_collisions W ≤ ∑ w ∈ E, 2 * ((M w).card - 1) := by
        rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hX
    _ ≤ ∑ w ∈ E, (M w).offDiag.card := Finset.sum_le_sum (fun w _ => hpair w)
    _ = _ := by
        rw [hswap]; exact Finset.sum_congr rfl (fun x hx => by rw [hcap x hx])

/-- The overlap of two coordinate boundaries injects into pairs of roots. -/
theorem overlap_add_card_le {n k : ℕ} (W : Finset (ArrVertex n k)) {p q : Fin k}
    (hne : p ≠ q) :
    (coord_boundary W p ∩ coord_boundary W q).card + W.card ≤
      unique_roots p W * unique_roots q W := by
  have hinj : Function.Injective (fun w : ArrVertex n k => (drop_pos w p, drop_pos w q)) := by
    intro w w' h
    simp only [Prod.mk.injEq] at h
    apply Subtype.ext; funext r
    by_cases hr : r = p
    · subst hr
      exact congrFun h.2 ⟨r, hne⟩
    · exact congrFun h.1 ⟨r, hr⟩
  have hdisj : Disjoint (coord_boundary W p ∩ coord_boundary W q) W := by
    rw [Finset.disjoint_left]
    intro w hw hwW
    simp only [coord_boundary, Finset.mem_inter, Finset.mem_filter] at hw
    exact hw.1.2.1 hwW
  rw [← Finset.card_union_of_disjoint hdisj]
  unfold unique_roots
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn _ ?_ hinj.injOn
  intro w hw
  rw [Finset.mem_coe, Finset.mem_union] at hw
  rw [Finset.mem_coe, Finset.mem_product]
  rcases hw with hw | hw
  · simp only [coord_boundary, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and] at hw
    obtain ⟨⟨_, v, hv, hd⟩, ⟨_, v', hv', hd'⟩⟩ := hw
    exact ⟨Finset.mem_image.mpr ⟨v, hv, hd.symm⟩, Finset.mem_image.mpr ⟨v', hv', hd'.symm⟩⟩
  · exact ⟨Finset.mem_image_of_mem _ hw, Finset.mem_image_of_mem _ hw⟩

/-- Cross collisions are bounded by pairs of coordinate roots. -/
theorem two_mul_cross_collisions_le_sq {n k : ℕ} (W : Finset (ArrVertex n k)) :
    2 * cross_collisions W ≤ (sum_unique_roots W) ^ 2 := by
  set a : Fin k → ℕ := fun p => unique_roots p W with ha
  have hsum : sum_unique_roots W = ∑ p, a p := rfl
  calc 2 * cross_collisions W
      ≤ ∑ x ∈ (Finset.univ : Finset (Fin k)).offDiag,
          (coord_boundary W x.1 ∩ coord_boundary W x.2).card :=
        two_mul_cross_collisions_le_overlaps W
    _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin k)).offDiag, a x.1 * a x.2 := by
        apply Finset.sum_le_sum
        intro x hx
        have := overlap_add_card_le W (Finset.mem_offDiag.mp hx).2.2
        simp only [ha]; omega
    _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin k)) ×ˢ Finset.univ, a x.1 * a x.2 := by
        apply Finset.sum_le_sum_of_subset
        intro x _; simp
    _ = (sum_unique_roots W) ^ 2 := by
        rw [hsum, sq, Finset.sum_mul_sum, Finset.sum_product]

lemma sum_unique_roots_le {n k : ℕ} (W : Finset (ArrVertex n k)) :
    sum_unique_roots W ≤ W.card * k := by
  have : sum_unique_roots W ≤ ∑ _p : Fin k, W.card :=
    Finset.sum_le_sum (fun p _ => Finset.card_image_le)
  simpa [Nat.mul_comm] using this

/-- At every defect level `2 C_d ≤ (R K - d)²`. -/
theorem two_mul_collisionMax_le (K R d : ℕ) :
    2 * collisionMax K R d ≤ (R * K - d) ^ 2 := by
  have h : collisionMax K R d ≤ (R * K - d) ^ 2 / 2 := by
    unfold collisionMax
    apply Finset.sup_le
    intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
    obtain ⟨hc, hd⟩ := hW
    have hX := two_mul_cross_collisions_le_sq W
    have hsur : sum_unique_roots W ≤ R * K - d := by
      have := sum_unique_roots_le W
      rw [hc] at this
      unfold DefectVal at hd
      omega
    have := Nat.pow_le_pow_left hsur 2
    omega
  omega

/-- **Sub-quadratic slope upper bound** (for fixed `K ≥ 3`: `O(R^(2-2/K))`). -/
theorem slope_upper_bound {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    slopeThreshold K R ≤ (sigma K R ^ 2 + 2 * sigma K R + cube K R + 1) / 2 := by
  apply slopeThreshold_min
  intro d _ hlt
  rw [maxRealizedDefect_eq_cube hK hR] at hlt ⊢
  have hC := two_mul_collisionMax_le K R d
  have hKR : R * K = sigma K R + cube K R := by
    have := sigma_le_mul K R
    unfold cube
    rw [Nat.mul_comm R K]; omega
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, cube K R = d + Δ := ⟨cube K R - d, by omega⟩
  have hsq : (R * K - d) ^ 2 ≤ Δ * (sigma K R ^ 2 + 2 * sigma K R + cube K R) := by
    have e : R * K - d = sigma K R + Δ := by omega
    have h1 : sigma K R ^ 2 ≤ Δ * sigma K R ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : Δ * Δ ≤ Δ * cube K R := Nat.mul_le_mul_left _ (by omega)
    rw [e]; nlinarith
  have hμ : sigma K R ^ 2 + 2 * sigma K R + cube K R ≤
      2 * ((sigma K R ^ 2 + 2 * sigma K R + cube K R + 1) / 2) := by omega
  have h3 := Nat.mul_le_mul_left Δ hμ
  have e2 : cube K R - d = Δ := by omega
  rw [e2]
  have : 2 * collisionMax K R d ≤
      2 * ((sigma K R ^ 2 + 2 * sigma K R + cube K R + 1) / 2 * Δ) := by
    calc 2 * collisionMax K R d ≤ (R * K - d) ^ 2 := hC
      _ ≤ Δ * (sigma K R ^ 2 + 2 * sigma K R + cube K R) := hsq
      _ ≤ Δ * (2 * ((sigma K R ^ 2 + 2 * sigma K R + cube K R + 1) / 2)) := h3
      _ = _ := by ring
  omega

/-- At maximum defect the collision count is at most `σ_K(R)² / 2`. -/
theorem two_mul_collisionMax_top_le {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    2 * collisionMax K R (maxRealizedDefect K R) ≤ sigma K R ^ 2 := by
  have h : collisionMax K R (maxRealizedDefect K R) ≤ sigma K R ^ 2 / 2 := by
    unfold collisionMax
    apply Finset.sup_le
    intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
    obtain ⟨hc, hd⟩ := hW
    rw [maxRealizedDefect_eq_cube hK hR] at hd
    have hX := two_mul_cross_collisions_le_sq W
    have hsur : sum_unique_roots W ≤ sigma K R := by
      unfold DefectVal cube at hd
      have h1 := sigma_le_mul K R
      have h2 : sum_unique_roots W ≤ R * K := by
        have : sum_unique_roots W ≤ ∑ _p : Fin K, W.card :=
          Finset.sum_le_sum (fun p _ => Finset.card_image_le)
        simpa [hc, Nat.mul_comm] using this
      have e : K * R = R * K := Nat.mul_comm _ _
      have h3 : sigma K R < R * K ∨ sigma K R = R * K := by omega
      rcases h3 with h3 | h3 <;> omega
    have := Nat.pow_le_pow_left hsur 2
    omega
  omega

/-- **Linear slope lower bound.** -/
theorem slope_lower_bound {K R : ℕ} (hK : 2 ≤ K) (hR : 1 ≤ R) :
    2 * (R * R - R) ≤ sigma K R ^ 2 + 2 * (slopeThreshold K R * cube K R) := by
  have h1 := charging_le_top_add_slopeThreshold_mul (k := K) (R := R) hK
  have h2 := two_mul_collisionMax_top_le (K := K) (by omega) hR
  rw [maxRealizedDefect_eq_cube (by omega) hR] at h1 h2
  omega

/-- **Large deficits already have linear slope.** If the deficit `Δ` satisfies
`σ² ≤ R Δ`, then `C_d ≤ μ Δ` with `μ = (R + 2σ + cube + 1)/2 = O((K+3) R)`. -/
theorem collisionMax_le_of_large_deficit {K R d : ℕ} (hd : d < cube K R)
    (hbig : sigma K R ^ 2 ≤ R * (cube K R - d)) :
    collisionMax K R d ≤ (R + 2 * sigma K R + cube K R + 1) / 2 * (cube K R - d) := by
  have hC := two_mul_collisionMax_le K R d
  have hKR : R * K = sigma K R + cube K R := by
    have := sigma_le_mul K R
    unfold cube
    rw [Nat.mul_comm R K]; omega
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, cube K R = d + Δ := ⟨cube K R - d, by omega⟩
  have e2 : cube K R - d = Δ := by omega
  rw [e2] at hbig ⊢
  have hsq : (R * K - d) ^ 2 ≤ Δ * (R + 2 * sigma K R + cube K R) := by
    have e : R * K - d = sigma K R + Δ := by omega
    have h2 : Δ * Δ ≤ Δ * cube K R := Nat.mul_le_mul_left _ (by omega)
    rw [e]; nlinarith
  have hμ : R + 2 * sigma K R + cube K R ≤
      2 * ((R + 2 * sigma K R + cube K R + 1) / 2) := by omega
  have h3 := Nat.mul_le_mul_left Δ hμ
  have : 2 * collisionMax K R d ≤
      2 * ((R + 2 * sigma K R + cube K R + 1) / 2 * Δ) := by
    calc 2 * collisionMax K R d ≤ (R * K - d) ^ 2 := hC
      _ ≤ Δ * (R + 2 * sigma K R + cube K R) := hsq
      _ ≤ Δ * (2 * ((R + 2 * sigma K R + cube K R + 1) / 2)) := h3
      _ = _ := by ring
  omega

/-- The cube-order defect agrees with the binary value `E_seq` exactly on the two-band range. -/
theorem sigma_add_E_seq_eq_iff {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    sigma K R + E_seq R = K * R ↔ R ≤ 3 * 2 ^ (K - 1) := by
  rw [← maxRealizedDefect_eq_E_seq_iff hK hR, maxRealizedDefect_eq_cube hK hR]
  have := sigma_le_mul K R
  unfold cube
  omega

end Arrangement
