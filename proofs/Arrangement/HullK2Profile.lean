import Arrangement.HullK2General
import Arrangement.ProfileBridge

/-!
# The exact boundary profile of `A(n,2)`

Combining the exact `k = 2` hull (`HullK2General`) with alphabet freezing gives a
closed form for `Φ_{n,2}(R)` once `n ≥ 2R`.
-/

namespace Arrangement

open Finset

/-- `s*` is within `1` of `2√R`: `(s*−1)² < 4R`. -/
lemma sStar_pred_sq_lt {R : ℕ} (hR : 1 ≤ R) :
    (sStar R - 1) * (sStar R - 1) < 4 * R := by
  by_contra h
  have h2 := two_le_sStar hR
  have := sStar_min (R := R) (s := sStar R - 1) (by omega)
  omega

/-- The `k = 2` slope threshold never exceeds `2R − 1`. -/
theorem slopeThreshold_two_le {R : ℕ} (hR : 2 ≤ R) :
    slopeThreshold 2 R ≤ 2 * R - 1 := by
  have hR1 : 1 ≤ R := by omega
  rw [slopeThreshold_two hR]
  have hs2 : sStar R ≤ 2 * R - 1 := sStar_min (by
    obtain ⟨t, ht⟩ : ∃ t, R = t + 2 := ⟨R - 2, by omega⟩
    subst ht
    have : 2 * (t + 2) - 1 = 2 * t + 3 := by omega
    rw [this]
    nlinarith)
  have hDpos : 0 < 2 * R - sStar R := by omega
  apply ceil_le_of_le_mul hDpos
  have hlt := sStar_pred_sq_lt hR1
  have hge := sStar_spec R
  have h2 := two_le_sStar hR1
  obtain ⟨t, ht⟩ : ∃ t, sStar R = t + 1 := ⟨sStar R - 1, by omega⟩
  have hRG := R_le_G_sStar R
  have hx : R * R - R - (G (sStar R) - R) ≤ R * R - R := by omega
  refine le_trans hx ?_
  rw [ht] at hlt hge ⊢
  simp only [Nat.add_sub_cancel] at hlt
  obtain ⟨u, rfl⟩ : ∃ u, R = u + 2 := ⟨R - 2, by omega⟩
  by_cases hu : u = 0
  · subst hu
    have : t ≤ 2 := by nlinarith
    have h3 : 2 ≤ t := by
      by_contra hc
      have : t ≤ 1 := by omega
      nlinarith
    have : t = 2 := by omega
    subst this
    decide
  · have hu1 : 1 ≤ u := by omega
    have hD : 2 * (u + 2) - (t + 1) = 2 * u + 3 - t := by omega
    rw [hD]
    have htle : t ≤ 2 * u + 3 := by nlinarith
    obtain ⟨w, hw⟩ : ∃ w, 2 * u + 3 = t + w := ⟨2 * u + 3 - t, by omega⟩
    have hDw : 2 * u + 3 - t = w := by omega
    rw [hDw]
    have : (2 * (u + 2) - 1) = 2 * u + 3 := by omega
    rw [this]
    have hsimp : (u + 2) * (u + 2) - (u + 2) = u * u + 3 * u + 2 := by
      have : (u + 2) * (u + 2) = u * u + 4 * u + 4 := by ring
      omega
    rw [hsimp]
    nlinarith

/-- **Exact boundary profile of `A(n,2)`.** For `R ≥ 2` and `n ≥ 2R`,
`Φ_{n,2}(R) = 2R(n−2) − (n−1)(2R − s*) − (⌊s*²/4⌋ − R)`, with `s* = ⌈2√R⌉`. -/
theorem boundary_profile_two {n R : ℕ} (hR : 2 ≤ R) (hn : 2 * R ≤ n) :
    boundary_profile R n 2 =
      R * 2 * (n - 2) - ((n - 1) * (2 * R - sStar R) + (G (sStar R) - R)) := by
  classical
  have hR1 : 1 ≤ R := by omega
  have hkR : 2 * R ≤ n := hn
  have hnk : 2 ≤ n := by omega
  obtain ⟨W, hWc, hWU, hWX⟩ := exists_top_set_k2 hR1
  have hCmax := collisionMax_two_top hR1
  have hDmax := maxRealizedDefect_two hR1
  have hRG := R_le_G_sStar R
  have hXupper := collisions_add_card_le_G W hWc
  rw [hWU] at hXupper
  have hXW : cross_collisions W = G (sStar R) - R := by omega
  let V₀ := W.image (embedVertex hkR)
  have hV₀c : V₀.card = R := by
    rw [Finset.card_image_of_injective _ (embedVertex_injective hkR), hWc]
  have hloc := alphabet_localization hkR W
  have hs2 := sStar_le_two_mul hR1
  have hdef : DefectVal R V₀ = maxRealizedDefect 2 R := by
    unfold DefectVal
    rw [hloc.1, hWU, hDmax]
    omega
  have hcoll : cross_collisions V₀ =
      collisionMax 2 R (maxRealizedDefect 2 R) := by
    rw [hloc.2, hDmax, hCmax, hXW]
  have hμ : slopeThreshold 2 R ≤ n - 2 + 1 := by
    have := slopeThreshold_two_le hR
    omega
  have hprof := exact_profile_at_slopeThreshold_of_witness
    (by norm_num : 0 < 2) hnk V₀ hV₀c hdef hcoll hμ
  have hid := score_identity V₀ hV₀c hnk
  have hUV : sum_unique_roots V₀ = sStar R := by rw [hloc.1, hWU]
  rw [hprof]
  rw [hUV, hloc.2, hXW] at hid
  have hn1 : n - 2 + 1 = n - 1 := by omega
  rw [hn1] at hid
  have hmul : (n - 1) * (R * 2 - sStar R) = (n - 1) * (2 * R - sStar R) := by
    congr 1; omega
  rw [hmul] at hid
  omega

end Arrangement
