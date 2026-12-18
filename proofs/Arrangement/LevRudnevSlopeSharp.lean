import Arrangement.LevRudnevSlopeLinear
import Arrangement.KappaAllG

/-!
# Consequences of the linear slope bound

* `R ≤ 2K·μ*(K,R)` for all `R > (K·2^K)^K`, so `μ* = Θ_K(R)`;
* `C_max(K,R)` at maximum defect is at most `2K(K-1)R`;
* the exact profile holds at slack linear in `R`.
-/

namespace Arrangement

open Finset Classical

/-- **Linear slope lower bound**, at every large volume. -/
theorem slope_linear_lower_bound {K R : ℕ} (hK : 2 ≤ K) (hR : (K * 2 ^ K) ^ K < R) :
    R ≤ 2 * K * slopeThreshold K R := by
  have hR1 : 1 ≤ R := by omega
  set B := K * 2 ^ K with hB
  have hB8 : 8 ≤ B := by
    have : 2 ^ 2 ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
    calc 8 = 2 * 2 ^ 2 := by norm_num
      _ ≤ B := Nat.mul_le_mul hK this
  have hBR : B ≤ R := le_of_lt (lt_of_le_of_lt (Nat.le_self_pow (by omega) B) hR)
  set t := Nat.findGreatest (fun u => u ^ K < R) R with ht
  have hBt : B ≤ t := Nat.le_findGreatest hBR hR
  have htK : t ^ K < R :=
    Nat.findGreatest_spec (P := fun u => u ^ K < R) hBR hR
  have htR : t + 1 ≤ R := by
    have := Nat.le_self_pow (show K ≠ 0 by omega) t
    omega
  have hup : R ≤ (t + 1) ^ K := by
    have := Nat.findGreatest_is_greatest (P := fun u => u ^ K < R) (n := R)
      (k := t + 1) (by omega) htR
    omega
  have hchain : chainSize K (K * (t + 1)) = (t + 1) ^ K := by
    have := chainSize_eq (n := K) (s := t + 1) (i := 0) (by omega) (by omega)
    simpa using this
  have hsig : sigma K R ≤ K * (t + 1) ^ (K - 1) := by
    refine (sigma_mono K hup).trans (le_of_eq ?_)
    rw [← hchain, sigma_closed (by omega) (Nat.le_mul_of_pos_right K (by omega))]
    unfold bsig
    rw [Nat.mul_div_cancel_left _ (by omega : 0 < K), Nat.mul_mod_right]
    simp [boxSigma]
  have h2sig : 2 * sigma K R < R := by
    have h1 : (t + 1) ^ (K - 1) ≤ 2 ^ (K - 1) * t ^ (K - 1) := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) _
    have h2 : 2 * 2 ^ (K - 1) = 2 ^ K := by
      rw [← pow_succ']; congr 1; omega
    have h3 : t * t ^ (K - 1) = t ^ K := by
      rw [← pow_succ']; congr 1; omega
    calc 2 * sigma K R ≤ 2 * (K * (2 ^ (K - 1) * t ^ (K - 1))) :=
          Nat.mul_le_mul_left _ (hsig.trans (Nat.mul_le_mul_left _ h1))
      _ = B * t ^ (K - 1) := by rw [hB, ← h2]; ring
      _ ≤ t * t ^ (K - 1) := Nat.mul_le_mul_right _ hBt
      _ < R := by rw [h3]; exact htK
  have hlow := slope_lower_bound hK hR1
  have hc : cube K R ≤ K * R := Nat.sub_le _ _
  have hsq : 4 * sigma K R ^ 2 ≤ R * R := by
    have := Nat.mul_le_mul h2sig.le h2sig.le
    calc 4 * sigma K R ^ 2 = (2 * sigma K R) * (2 * sigma K R) := by ring
      _ ≤ R * R := this
  have hmul : slopeThreshold K R * cube K R ≤ slopeThreshold K R * (K * R) :=
    Nat.mul_le_mul_left _ hc
  have h3R : 3 * R ≤ R * R := Nat.mul_le_mul_right R (by omega)
  have key : R * R ≤ R * (2 * K * slopeThreshold K R) := by
    have e : R * (2 * K * slopeThreshold K R) = 2 * (slopeThreshold K R * (K * R)) := by
      ring
    omega
  exact Nat.le_of_mul_le_mul_left key (by omega)

/-- **Top collisions are linear in `R`** for fixed `K`. -/
theorem collisionMax_top_le_linear {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    collisionMax K R (maxRealizedDefect K R) ≤ 2 * (K * K - K) * R := by
  unfold collisionMax
  apply Finset.sup_le
  intro W hW
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
  obtain ⟨hc, hd⟩ := hW
  rw [maxRealizedDefect_eq_cube hK hR] at hd
  have hX := two_mul_cross_collisions_le_deficit W
  have hsur : sum_unique_roots W - sigma K W.card = 0 := by
    have h1 := sum_unique_roots_le W
    have h2 := sigma_le_mul K R
    have e : K * R = R * K := Nat.mul_comm _ _
    rw [hc] at h1 ⊢
    unfold DefectVal cube at hd
    omega
  rw [hsur, hc] at hX
  have e : (K * K - K) * (4 * R + 0 ^ 2) = 2 * (2 * (K * K - K) * R) := by
    simp; ring
  omega

/-- An `R`-set exists over the frozen alphabet. -/
lemma exists_card_frozen {K R : ℕ} (hK : 1 ≤ K) :
    ∃ W : Finset (ArrVertex (K * R) K), W.card = R := by
  let f : Fin R → ArrVertex (K * R) K := fun i =>
    ⟨fun p => finProdFinEquiv (p, i), fun a b h => by
      simpa using congrArg Prod.fst (finProdFinEquiv.injective h)⟩
  have hf : Function.Injective f := by
    intro i j h
    have := congrFun (congrArg Subtype.val h) ⟨0, by omega⟩
    simpa [f] using congrArg Prod.snd (finProdFinEquiv.injective this)
  exact ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf]; simp⟩

/-- **Exact profile at slack linear in `R`.** -/
theorem exact_profile_linear_slack {n K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hn : K * R ≤ n)
    (hslack : ((K * K - K) * (4 * R + cube K R) + 1) / 2 ≤ n - K + 1) :
    boundary_profile R n K + K * R +
        collisionMax K R (maxRealizedDefect K R) =
      (n - K + 1) * sigma K R := by
  have hKn : K ≤ n := le_trans (Nat.le_mul_of_pos_right K (by omega)) hn
  -- a maximum-defect set of maximal collision over the frozen alphabet
  obtain ⟨W₀, hW₀⟩ := exists_card_frozen (K := K) (R := R) hK
  have hne : (Finset.univ.filter (fun W : Finset (ArrVertex (K * R) K) =>
      W.card = R)).Nonempty := ⟨W₀, by simp [hW₀]⟩
  obtain ⟨W₁, hW₁, htop⟩ := Finset.exists_mem_eq_sup _ hne (DefectVal R)
  have hne' : (Finset.univ.filter (fun W : Finset (ArrVertex (K * R) K) =>
      W.card = R ∧ DefectVal R W = maxRealizedDefect K R)).Nonempty := by
    refine ⟨W₁, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW₁ ⊢
    refine ⟨hW₁, ?_⟩
    unfold maxRealizedDefect
    exact htop.symm
  obtain ⟨W, hW, hmax⟩ := Finset.exists_mem_eq_sup _ hne' cross_collisions
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
  obtain ⟨hc, hd⟩ := hW
  set V := W.image (embedVertex hn) with hV
  have hVc : V.card = R := by
    rw [hV, Finset.card_image_of_injective _ (embedVertex_injective hn), hc]
  have hU : sum_unique_roots V = sum_unique_roots W := sum_unique_roots_embed hn W
  have hX : cross_collisions V = collisionMax K R (maxRealizedDefect K R) := by
    rw [hV, cross_collisions_embed hn W]
    unfold collisionMax
    exact hmax.symm
  have hDV : DefectVal R V = maxRealizedDefect K R := by
    unfold DefectVal at hd ⊢; rw [hU]; exact hd
  have hμ : slopeThreshold K R ≤ n - K + 1 :=
    le_trans (slope_linear_upper_bound hK hR) hslack
  have hprof := exact_profile_at_slopeThreshold_of_witness (by omega) hKn V hVc hDV hX hμ
  have hid := score_identity V hVc hKn
  rw [← hprof, hX] at hid
  have hUσ : sum_unique_roots V = sigma K R := by
    rw [maxRealizedDefect_eq_cube hK hR] at hDV
    have h1 := sum_unique_roots_le_rk R V hVc
    have h2 := sigma_le_mul K R
    have e : K * R = R * K := Nat.mul_comm _ _
    unfold DefectVal cube at hDV
    omega
  have hsig := sigma_le_mul K R
  rw [hUσ] at hid
  obtain ⟨m, hm⟩ : ∃ m, n = K + m := ⟨n - K, by omega⟩
  have em : n - K = m := by omega
  rw [em] at hid ⊢
  obtain ⟨c, hcc⟩ : ∃ c, R * K = sigma K R + c :=
    ⟨R * K - sigma K R, by rw [Nat.mul_comm R K]; omega⟩
  rw [hcc, Nat.add_sub_cancel_left] at hid
  rw [Nat.mul_comm K R, hcc]
  have e1 : (sigma K R + c) * m = sigma K R * m + c * m := by ring
  have e2 : (m + 1) * c = c * m + c := by ring
  have e3 : (m + 1) * sigma K R = sigma K R * m + sigma K R := by ring
  omega

end Arrangement
