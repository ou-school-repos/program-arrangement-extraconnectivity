import Arrangement.ProfileBridge
import Arrangement.EseqAttainmentResearch
import Arrangement.MaxDefectCollisions
import Arrangement.FractureGap

/-!
# Finite-hull slope threshold and frozen-hull reductions

Proofs moved out of the `Claims` digest: the slope-threshold minimizer criteria,
the exact frozen-hull reduction, and the power-of-two slope bound. `Claims`
restates these statements by their full types and delegates here.
-/

namespace Arrangement.HullThreshold

open Arrangement Arrangement.Claims Finset

/-- **Conditional exact eventual threshold.** Suppose `H` is a reference
`R`-set with maximum defect `Dmax`, `H` maximizes collisions among all
maximum-defect `R`-sets, and the collision gain of every lower-defect set is
bounded by `μ` per unit of defect lost:
`X(S) ≤ X(H) + μ·(Dmax − D(S))`. Then once `μ ≤ m+1`, `H` minimizes the
boundary. No classification of extremizers is assumed. -/
theorem max_defect_minimizer_of_slope_bound {n k R Dmax μ : ℕ}
    (hnk : k ≤ n) {H : Finset (ArrVertex n k)} (hHcard : H.card = R)
    (hHdef : R * k - sum_unique_roots H = Dmax)
    (hDmax : ∀ S : Finset (ArrVertex n k), S.card = R →
      R * k - sum_unique_roots S ≤ Dmax)
    (hcoll : ∀ S : Finset (ArrVertex n k), S.card = R →
      R * k - sum_unique_roots S = Dmax →
      cross_collisions S ≤ cross_collisions H)
    (hslope : ∀ S : Finset (ArrVertex n k), S.card = R →
      R * k - sum_unique_roots S < Dmax →
      cross_collisions S ≤ cross_collisions H +
        μ * (Dmax - (R * k - sum_unique_roots S)))
    (hμ : μ ≤ n - k + 1) :
    ∀ S : Finset (ArrVertex n k), S.card = R →
      external_neighbors H ≤ external_neighbors S := by
  intro S hS
  have hHid := score_identity H hHcard hnk
  have hSid := score_identity S hS hnk
  by_cases hmax : R * k - sum_unique_roots S = Dmax
  · have hXle := hcoll S hS hmax
    rw [hHdef] at hHid
    have hSid' : external_neighbors S + (n - k + 1) * Dmax +
        cross_collisions S = R * k * (n - k) := by
      simpa [hmax] using hSid
    omega
  · have hDSle := hDmax S hS
    have hlt : R * k - sum_unique_roots S < Dmax := by omega
    have hXle := hslope S hS hlt
    let dS := R * k - sum_unique_roots S
    let Δ := Dmax - dS
    have hdadd : dS + Δ = Dmax := Nat.add_sub_of_le hDSle
    have hΔmul : μ * Δ ≤ (n - k + 1) * Δ := Nat.mul_le_mul_right Δ hμ
    have hscore : (n - k + 1) * dS + cross_collisions S ≤
        (n - k + 1) * Dmax + cross_collisions H := by
      have h1 : (n - k + 1) * dS + cross_collisions S ≤
          (n - k + 1) * dS + (cross_collisions H + μ * Δ) :=
        Nat.add_le_add_left hXle _
      have h2 : (n - k + 1) * dS + (cross_collisions H + μ * Δ) ≤
          (n - k + 1) * Dmax + cross_collisions H := by
        have hmul : (n - k + 1) * dS + (n - k + 1) * Δ =
            (n - k + 1) * Dmax := by
          rw [← Nat.mul_add, hdadd]
        omega
      exact le_trans h1 h2
    rw [hHdef] at hHid
    dsimp [dS] at hscore
    omega

/-- **Strict version.** If the slope threshold is strict, `μ < m+1`, then every
strictly lower-defect `R`-set has strictly larger boundary than `H`. -/
theorem max_defect_strict_of_slope_bound {n k R Dmax μ : ℕ}
    (hnk : k ≤ n) {H : Finset (ArrVertex n k)} (hHcard : H.card = R)
    (hHdef : R * k - sum_unique_roots H = Dmax)
    (hDmax : ∀ S : Finset (ArrVertex n k), S.card = R →
      R * k - sum_unique_roots S ≤ Dmax)
    (hslope : ∀ S : Finset (ArrVertex n k), S.card = R →
      R * k - sum_unique_roots S < Dmax →
      cross_collisions S ≤ cross_collisions H +
        μ * (Dmax - (R * k - sum_unique_roots S)))
    (hμ : μ < n - k + 1) :
    ∀ S : Finset (ArrVertex n k), S.card = R →
      R * k - sum_unique_roots S < Dmax →
      external_neighbors H < external_neighbors S := by
  intro S hS hlt
  have hHid := score_identity H hHcard hnk
  have hSid := score_identity S hS hnk
  have hDSle := hDmax S hS
  have hXle := hslope S hS hlt
  let dS := R * k - sum_unique_roots S
  let Δ := Dmax - dS
  have hdadd : dS + Δ = Dmax := Nat.add_sub_of_le hDSle
  have hΔpos : 0 < Δ := by
    dsimp [Δ, dS]
    omega
  have hμle : μ + 1 ≤ n - k + 1 := by omega
  have hΔmul : μ * Δ + Δ ≤ (n - k + 1) * Δ := by
    have h := Nat.mul_le_mul_right Δ hμle
    rw [Nat.add_mul, Nat.one_mul] at h
    exact h
  have hscore : (n - k + 1) * dS + cross_collisions S <
      (n - k + 1) * Dmax + cross_collisions H := by
    have h1 : (n - k + 1) * dS + cross_collisions S ≤
        (n - k + 1) * dS + (cross_collisions H + μ * Δ) :=
      Nat.add_le_add_left hXle _
    have h2 : (n - k + 1) * dS + (cross_collisions H + μ * Δ) <
        (n - k + 1) * Dmax + cross_collisions H := by
      have hmul : (n - k + 1) * dS + (n - k + 1) * Δ =
          (n - k + 1) * Dmax := by
        rw [← Nat.mul_add, hdadd]
      omega
    exact lt_of_le_of_lt h1 h2
  rw [hHdef] at hHid
  dsimp [dS] at hscore
  omega

/-- **Finite-hull threshold theorem.** For `n ≥ k·R` (`k > 0`), let `H` be an
embedding of a maximum-defect, collision-maximizing `R`-set in the frozen
alphabet `A(k·R,k)`. If the least finite-hull slope `μ*(k,R)` is at most
`n−k+1`, then `H` minimizes the boundary in `A(n,k)`. If the inequality is
strict, every strictly lower-defect `R`-set has strictly larger boundary. -/
theorem max_defect_minimizer_at_slopeThreshold {n k R : ℕ}
    (hk : 0 < k) (hnk : k ≤ n) (hkR : k * R ≤ n)
    (hexN : ∃ V : Finset (ArrVertex n k), V.card = R)
    (hμ : slopeThreshold k R ≤ n - k + 1) :
    ∃ H : Finset (ArrVertex n k),
      H.card = R ∧
      DefectVal R H = maxRealizedDefect k R ∧
      cross_collisions H = collisionMax k R (maxRealizedDefect k R) ∧
      (∀ S : Finset (ArrVertex n k), S.card = R →
        external_neighbors H ≤ external_neighbors S) ∧
      (slopeThreshold k R < n - k + 1 →
        ∀ S : Finset (ArrVertex n k), S.card = R →
          DefectVal R S < maxRealizedDefect k R →
          external_neighbors H < external_neighbors S) := by
  classical
  obtain ⟨V, hV⟩ := hexN
  obtain ⟨W0, hW0card, -, -⟩ := alphabet_freezing hk V hV
  obtain ⟨H0, hH0card, hH0def, hH0X⟩ :=
    exists_maxDefect_collisionMax (k := k) (R := R) ⟨W0, hW0card⟩
  let H : Finset (ArrVertex n k) := H0.image (embedVertex hkR)
  have hHcard : H.card = R := by
    dsimp [H]
    rw [Finset.card_image_of_injective _ (embedVertex_injective hkR)]
    exact hH0card
  have hHroots : sum_unique_roots H = sum_unique_roots H0 :=
    sum_unique_roots_embed hkR H0
  have hHX : cross_collisions H = cross_collisions H0 :=
    cross_collisions_embed hkR H0
  have hHdefVal : DefectVal R H = maxRealizedDefect k R := by
    unfold DefectVal
    rw [hHroots]
    exact hH0def
  have hHXeq : cross_collisions H = collisionMax k R (maxRealizedDefect k R) := by
    rw [hHX, hH0X]
  -- Defect of a set is unchanged by freezing/relabeling.
  have hDmax : ∀ S : Finset (ArrVertex n k), S.card = R →
      DefectVal R S ≤ maxRealizedDefect k R := by
    intro S hS
    obtain ⟨W, hWcard, hWroots, -⟩ := alphabet_freezing hk S hS
    have hD : DefectVal R S = DefectVal R W := by
      unfold DefectVal
      rw [hWroots]
    rw [hD]
    exact maxRealizedDefect_upper W hWcard
  have hcoll : ∀ S : Finset (ArrVertex n k), S.card = R →
      DefectVal R S = maxRealizedDefect k R →
      cross_collisions S ≤ cross_collisions H := by
    intro S hS hSdef
    obtain ⟨W, hWcard, hWroots, hWX⟩ := alphabet_freezing hk S hS
    have hD : DefectVal R S = DefectVal R W := by
      unfold DefectVal
      rw [hWroots]
    have hWdef : DefectVal R W = maxRealizedDefect k R := hD.symm.trans hSdef
    have hWle : cross_collisions W ≤
        collisionMax k R (maxRealizedDefect k R) := by
      unfold collisionMax
      apply Finset.le_sup
      simp [hWcard, hWdef]
    calc
      cross_collisions S = cross_collisions W := hWX.symm
      _ ≤ collisionMax k R (maxRealizedDefect k R) := hWle
      _ = cross_collisions H := hHXeq.symm
  have hslope : ∀ S : Finset (ArrVertex n k), S.card = R →
      DefectVal R S < maxRealizedDefect k R →
      cross_collisions S ≤ cross_collisions H +
        slopeThreshold k R *
          (maxRealizedDefect k R - DefectVal R S) := by
    intro S hS hlt
    obtain ⟨W, hWcard, hWroots, hWX⟩ := alphabet_freezing hk S hS
    have hD : DefectVal R S = DefectVal R W := by
      unfold DefectVal
      rw [hWroots]
    have hfeas : FeasibleDefect k R (DefectVal R S) :=
      ⟨W, hWcard, hD.symm⟩
    have hspec := slopeThreshold_spec k R (DefectVal R S) hfeas hlt
    have hWle : cross_collisions W ≤ collisionMax k R (DefectVal R S) := by
      unfold collisionMax
      apply Finset.le_sup
      simp [hWcard, hD.symm]
    calc
      cross_collisions S = cross_collisions W := hWX.symm
      _ ≤ collisionMax k R (DefectVal R S) := hWle
      _ ≤ collisionMax k R (maxRealizedDefect k R) +
            slopeThreshold k R *
              (maxRealizedDefect k R - DefectVal R S) := hspec
      _ = cross_collisions H +
            slopeThreshold k R *
              (maxRealizedDefect k R - DefectVal R S) := by rw [hHXeq]
  refine ⟨H, hHcard, hHdefVal, hHXeq, ?_, ?_⟩
  · exact max_defect_minimizer_of_slope_bound hnk hHcard hHdefVal
      hDmax hcoll hslope hμ
  · intro hltμ S hS hlt
    exact max_defect_strict_of_slope_bound hnk hHcard hHdefVal
      hDmax hslope hltμ S hS hlt

/-- **Unconditional existence form of the finite-hull threshold theorem.**
For `n ≥ k·R`, no separate existence hypothesis is needed. -/
theorem max_defect_minimizer_at_slopeThreshold_unconditional {n k R : ℕ}
    (hk : 0 < k) (hnk : k ≤ n) (hkR : k * R ≤ n)
    (hμ : slopeThreshold k R ≤ n - k + 1) :
    ∃ H : Finset (ArrVertex n k),
      H.card = R ∧
      DefectVal R H = maxRealizedDefect k R ∧
      cross_collisions H = collisionMax k R (maxRealizedDefect k R) ∧
      (∀ S : Finset (ArrVertex n k), S.card = R →
        external_neighbors H ≤ external_neighbors S) := by
  obtain ⟨W, hW⟩ := exists_finset_card_kR hk R
  have hexN : ∃ V : Finset (ArrVertex n k), V.card = R := by
    refine ⟨W.image (embedVertex hkR), ?_⟩
    rw [Finset.card_image_of_injective _ (embedVertex_injective hkR), hW]
  obtain ⟨H, hHcard, hHdef, hHX, hmin, -⟩ :=
    max_defect_minimizer_at_slopeThreshold hk hnk hkR hexN hμ
  exact ⟨H, hHcard, hHdef, hHX, hmin⟩

/-- **Exact frozen-hull reduction.** For `n ≥ max(k, k·R)` (`0 < k`), the
boundary profile is determined with equality by the single finite support
function `frozenMaxScore` on `R`-sets in `A(k·R,k)`. No witness or slope
hypothesis is needed. -/
theorem frozen_hull_exact {n k R : ℕ} (hk : 0 < k) (hnk : k ≤ n)
    (hkR : k * R ≤ n) :
    boundary_profile R n k + frozenMaxScore k R (n - k + 1) =
      R * k * (n - k) := by
  classical
  obtain ⟨W₀, hW₀⟩ := exists_finset_card_kR hk R
  have hne : (Finset.univ.powersetCard R :
      Finset (Finset (ArrVertex (k * R) k))).Nonempty :=
    ⟨W₀, Finset.mem_powersetCard_univ.mpr hW₀⟩
  obtain ⟨W, hWmem, hWsup⟩ := Finset.exists_mem_eq_sup _ hne
    (fun W : Finset (ArrVertex (k * R) k) =>
      (n - k + 1) * (R * k - sum_unique_roots W) + cross_collisions W)
  have hWcard : W.card = R := Finset.mem_powersetCard_univ.mp hWmem
  let V := W.image (embedVertex hkR)
  have hVcard : V.card = R := by
    rw [Finset.card_image_of_injective _ (embedVertex_injective hkR), hWcard]
  have hloc := alphabet_localization hkR W
  have hVid := score_identity V hVcard hnk
  have hup : boundary_profile R n k ≤ external_neighbors V :=
    boundary_profile_le V hVcard
  have hlow := profile_lower_of_frozen_bound hk hnk ⟨V, hVcard⟩
    (B := frozenMaxScore k R (n - k + 1)) (fun U hU => by
      unfold frozenMaxScore
      exact Finset.le_sup
        (f := fun W : Finset (ArrVertex (k * R) k) =>
          (n - k + 1) * (R * k - sum_unique_roots W) + cross_collisions W)
        (Finset.mem_powersetCard_univ.mpr hU))
  rw [hloc.1, hloc.2] at hVid
  change frozenMaxScore k R (n - k + 1) = _ at hWsup
  omega


/-- **Power-of-two slope bound.** For `2 ≤ d ≤ k`, the fracture gap and the
zero-collision box top give `μ*(k,2^d) ≤ ceil((4^d-2^d)/(d-1))`. -/
theorem slopeThreshold_power_two {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d)
    (hdk : d ≤ k) :
    slopeThreshold k (2 ^ d) ≤
      (2 ^ d * 2 ^ d - 2 ^ d + (d - 1) - 1) / (d - 1) := by
  have hR : 1 ≤ 2 ^ d := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hmax : maxRealizedDefect k (2 ^ d) = E_seq (2 ^ d) := by
    apply (maxRealizedDefect_eq_E_seq_iff (by omega) hR).2
    have hpow : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hdk
    have htop : 2 ^ k ≤ 3 * 2 ^ (k - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [show 2 ^ (j + 1) = 2 * 2 ^ j by rw [pow_succ]; ring,
        show j + 1 - 1 = j by omega]
      omega
    omega
  have hgap : ∀ e : ℕ, FeasibleDefect k (2 ^ d) e →
      e < maxRealizedDefect k (2 ^ d) →
      e + (d - 1) ≤ maxRealizedDefect k (2 ^ d) := by
    intro e hfe helt
    rcases hfe with ⟨W, hWcard, hWdef⟩
    have hdef : PaperLevel.defect W = e := by
      simpa [PaperLevel.defect, DefectVal, hWcard] using hWdef
    have hnotbox : ¬ PaperLevel.IsBox d W := by
      intro hbox
      have heq := (power_of_two_fracture_gap (k * 2 ^ d) k d W hWcard).1.mpr hbox
      have heqE : e = E_seq (2 ^ d) := by
        calc
          e = PaperLevel.defect W := hdef.symm
          _ = E_seq (2 ^ d) := heq
      omega
    have hg := (power_of_two_fracture_gap (k * 2 ^ d) k d W hWcard).2 hnotbox
    rw [hdef] at hg
    rw [hmax]
    exact hg
  have htopcoll : collisionMax k (2 ^ d) (maxRealizedDefect k (2 ^ d)) = 0 := by
    rw [hmax]
    exact collisionMax_pow_two_of_le (by omega) hdk
  have hs := slopeThreshold_le_gap k (2 ^ d) (d - 1) (by omega) hgap
  rw [htopcoll] at hs
  simpa [Nat.sub_sub] using hs


end Arrangement.HullThreshold
