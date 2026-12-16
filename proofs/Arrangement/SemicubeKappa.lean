import Arrangement.SemicubeBox
import Arrangement.KappaAllG
import Arrangement.LargeSlackKappa

/-!
# The exact profile and the `g`-extra connectivity plateau at semi-cubes

For `M = (s+1)^i s^(K-i)`, `K ≥ 3`, `d < s` and `m ≥ (MK)^4`:
`Φ_{K+m,K}(M-d) = Φ_{K+m,K}(M) + d` and
`κ_g(A(K+m,K)) = (m+1) σ_K(M) - MK` for every `M-s ≤ g < M`.
-/

namespace Arrangement

open ExtraConnectivity

variable {K s i d m : ℕ}

lemma semicube_ge (hi : i < K) : s ≤ (s + 1) ^ i * s ^ (K - i) := by
  have h1 : s ≤ s ^ (K - i) := Nat.le_self_pow (by omega) _
  have h2 : 1 ≤ (s + 1) ^ i := Nat.one_le_pow _ _ (by omega)
  have := Nat.mul_le_mul h2 h1
  omega

lemma sigma_at_semicube (hi : i < K) (hd : d < s) :
    sigma K ((s + 1) ^ i * s ^ (K - i) - d) = boxSigma K s i := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have h := sigma_semicube_sub n s i d hi hd
  rw [chainSize_eq (by omega) hi, bsig_eq (by omega) hi] at h
  exact h

/-- Exact profile just below a semi-cube. -/
lemma profile_semicube (hK : 3 ≤ K) (hi : i < K) (hd : d < s)
    (hm : ((s + 1) ^ i * s ^ (K - i) * K) ^ 4 ≤ m) :
    boundary_profile ((s + 1) ^ i * s ^ (K - i) - d) (K + m) K +
        K * ((s + 1) ^ i * s ^ (K - i) - d) + (K - 1) * d =
      (m + 1) * boxSigma K s i := by
  set M := (s + 1) ^ i * s ^ (K - i) with hM
  have hsM : s ≤ M := semicube_ge hi
  set R := M - d with hR
  have hR1 : 1 ≤ R := by omega
  have hRM : R ≤ M := by omega
  have hsig : sigma K R = boxSigma K s i := sigma_at_semicube hi hd
  have hcube : cube K R ≤ K * R := by unfold cube; omega
  have hmKM : M * K ≤ m := le_trans (Nat.le_self_pow (by omega) _) hm
  have hn : K * R ≤ K + m := by
    have h1 : K * R ≤ K * M := Nat.mul_le_mul_left _ hRM
    have h2 : K * M = M * K := Nat.mul_comm _ _
    omega
  have hslack : ((K * K - K) * (4 * R + cube K R) + 1) / 2 ≤ K + m - K + 1 := by
    have h1 : (K * K - K) * (4 * R + cube K R) ≤ K * K * (M * (K + 4)) := by
      apply Nat.mul_le_mul (Nat.sub_le _ _)
      have h2 : K * R ≤ K * M := Nat.mul_le_mul_left _ hRM
      have h3 : M * (K + 4) = K * M + 4 * M := by ring
      omega
    have h4 : K * K * (M * (K + 4)) ≤ (M * K) ^ 4 := by
      have h5 : K + 4 ≤ K * K := by nlinarith
      have h6 : M ≤ M ^ 4 := Nat.le_self_pow (by omega) _
      calc K * K * (M * (K + 4)) ≤ K * K * (M ^ 4 * (K * K)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h6 h5)
        _ = (M * K) ^ 4 := by ring
    omega
  have h := exact_profile_linear_slack (n := K + m) (K := K) (R := R) (by omega) hR1 hn hslack
  rw [collisionMax_semicube hK hi hd, hsig, show K + m - K + 1 = m + 1 by omega] at h
  exact h

/-- **The profile rises by exactly the deficit.** -/
theorem profile_below_semicube (hK : 3 ≤ K) (hi : i < K) (hd : d < s)
    (hm : ((s + 1) ^ i * s ^ (K - i) * K) ^ 4 ≤ m) :
    boundary_profile ((s + 1) ^ i * s ^ (K - i) - d) (K + m) K =
      boundary_profile ((s + 1) ^ i * s ^ (K - i)) (K + m) K + d := by
  have h1 := profile_semicube hK hi hd hm
  have h0 := profile_semicube (d := 0) hK hi (by omega) hm
  simp only [Nat.sub_zero, Nat.mul_zero, Nat.add_zero] at h0
  have hsM : s ≤ (s + 1) ^ i * s ^ (K - i) := semicube_ge hi
  set M := (s + 1) ^ i * s ^ (K - i)
  have h2 : K * M = K * (M - d) + K * d := by
    rw [← Nat.mul_add]; congr 1; omega
  have h3 : K * d = (K - 1) * d + d := by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  omega

lemma sigma_succ_semicube (hK : 3 ≤ K) (hs : 1 ≤ s) (hi : i < K) :
    sigma K ((s + 1) ^ i * s ^ (K - i) + 1) = boxSigma K s i + (K - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 2 := ⟨K - 2, by omega⟩
  have hN : 0 < n + 2 := by omega
  have ht : n + 2 ≤ (n + 2) * s + i :=
    le_trans (Nat.le_mul_of_pos_right _ hs) (Nat.le_add_right _ _)
  have hc : chainSize (n + 2) ((n + 2) * s + i) = (s + 1) ^ i * s ^ (n + 2 - i) :=
    chainSize_eq hN hi
  have hlt := chainSize_succ_lt hN ht
  have h := sigma_shell (n := n) (t := (n + 2) * s + i)
    (x := chainSize (n + 2) ((n + 2) * s + i) + 1) ht (by omega) (by omega)
  rw [Nat.add_sub_cancel_left, sigma_closed hN ht, bsig_eq hN hi, sigma_one (by omega), hc] at h
  rw [h]; omega

/-- **The `g`-extra connectivity plateau below every semi-cube.** -/
theorem kappa_semicube_plateau {g : ℕ} (hK : 3 ≤ K) (hs : 1 ≤ s) (hi : i < K)
    (hg1 : (s + 1) ^ i * s ^ (K - i) - s ≤ g) (hg2 : g < (s + 1) ^ i * s ^ (K - i))
    (hm : ((s + 1) ^ i * s ^ (K - i) * K) ^ 4 ≤ m) :
    kappa g (K + m) K =
      (((m + 1) * boxSigma K s i - (s + 1) ^ i * s ^ (K - i) * K : ℕ) : ℕ∞) := by
  have h0 := profile_semicube (d := 0) hK hi (by omega) hm
  have hdown := fun d (hd : d < s) => profile_below_semicube (d := d) hK hi hd hm
  have hsM : s ≤ (s + 1) ^ i * s ^ (K - i) := semicube_ge hi
  have hsig : sigma K ((s + 1) ^ i * s ^ (K - i)) = boxSigma K s i := by
    simpa using sigma_at_semicube (d := 0) hi (by omega : 0 < s)
  have hsucc := sigma_succ_semicube hK hs hi
  set M := (s + 1) ^ i * s ^ (K - i) with hM
  simp only [Nat.sub_zero, Nat.mul_zero, Nat.add_zero] at h0
  have hcomm : K * M = M * K := Nat.mul_comm _ _
  set LB := (m + 1) * boxSigma K s i - M * K with hLB
  have hPhi : boundary_profile M (K + m) K = LB := by omega
  have hM1 : 1 ≤ M := by omega
  set B0 := M * K with hB0
  have hB3 : 3 ≤ B0 := le_trans hK (Nat.le_mul_of_pos_left _ hM1)
  have hB2 : B0 ^ 2 ≤ B0 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  apply le_antisymm
  · refine le_trans (kappa_mono (show g ≤ M - 1 by omega)) ?_
    have hmm : (M - 1 + 1) * (K + 1) ≤ m := by
      rw [show M - 1 + 1 = M by omega]
      have h1 : M * (K + 1) ≤ B0 ^ 2 := by
        have h2 : K + 1 ≤ K * K := by nlinarith
        calc M * (K + 1) ≤ M * M * (K * K) :=
              Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hM1) h2
          _ = B0 ^ 2 := by rw [hB0]; ring
      omega
    have := kappa_le_sigma (K := K) (m := m) (g := M - 1) (by omega) hmm
    rw [show M - 1 + 1 = M by omega, hsig] at this
    exact this
  · obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    have hsmall : boxSigma (k + 1) s i ≤ B0 := by
      rw [← hsig, hB0, Nat.mul_comm M]; exact sigma_le_mul (k + 1) M
    rw [show k + 1 + m = (k + m) + 1 by omega]
    have hmk : k + m - k = m := by omega
    apply kappa_ge_of_capped_profile (n' := k + m) (k := k) (g := g) (by omega) B0 (by omega)
      (by rw [hmk]; omega)
    · have h1 : (m + 1) * boxSigma (k + 1) s i ≤ (m + 1) * B0 := Nat.mul_le_mul_left _ hsmall
      have h2 : (m + 1) * B0 = B0 * m + B0 := by ring
      rw [hmk]; omega
    intro r hr1 hr4
    rw [show k + m + 1 = k + 1 + m by omega]
    rcases Nat.lt_or_ge M r with hrM | hrM
    swap
    · have := hdown (M - r) (by omega)
      rw [show M - (M - r) = r by omega] at this
      omega
    have hrm : r ≤ m := by omega
    have hexs : ∃ V : Finset (ArrVertex (k + 1 + m) (k + 1)), V.card = r := by
      have hc : Fintype.card (ArrVertex (k + 1 + m) (k + 1)) =
          Nat.descFactorial (k + 1 + m) (k + 1) := card_arrVertex_eq _ _
      have hp : (k + 1 + m + 1 - (k + 1)) ^ (k + 1) ≤
          Nat.descFactorial (k + 1 + m) (k + 1) := Nat.pow_sub_le_descFactorial _ _
      rw [show k + 1 + m + 1 - (k + 1) = m + 1 by omega] at hp
      have h2 : m + 1 ≤ (m + 1) ^ (k + 1) := Nat.le_self_pow (by omega) _
      have : r ≤ (Finset.univ : Finset (ArrVertex (k + 1 + m) (k + 1))).card := by
        rw [Finset.card_univ, hc]; omega
      obtain ⟨V, -, hV⟩ := Finset.exists_subset_card_eq this
      exact ⟨V, hV⟩
    refine le_csInf ?_ ?_
    · obtain ⟨V, hV⟩ := hexs
      exact ⟨_, V, hV, rfl⟩
    rintro b ⟨V, hV, rfl⟩
    have hid := score_identity V hV (show k + 1 ≤ k + 1 + m by omega)
    rw [show k + 1 + m - (k + 1) = m by omega] at hid
    have hU := sum_unique_roots_le_card_mul V
    rw [hV] at hU
    have hX := cross_collision_bound_factor_one V
    rw [hV] at hX
    have hX' : cross_collisions V ≤ r * r := le_trans hX (Nat.sub_le _ _)
    have hsr : boxSigma (k + 1) s i + 2 ≤ sum_unique_roots V := by
      have h1 := sigma_le_sum_unique_roots V
      rw [hV] at h1
      have h2 := sigma_mono (k + 1) (show M + 1 ≤ r by omega)
      omega
    obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hU
    rw [show r * (k + 1) - sum_unique_roots V = D by omega] at hid
    have h1 : (m + 1) * (boxSigma (k + 1) s i + 2) ≤ (m + 1) * sum_unique_roots V :=
      Nat.mul_le_mul_left _ hsr
    have h2 : r * (k + 1) * m + r * (k + 1) =
        (m + 1) * sum_unique_roots V + (m + 1) * D := by
      rw [← Nat.mul_add, ← hD]; ring
    have h3 : (m + 1) * (boxSigma (k + 1) s i + 2) =
        (m + 1) * boxSigma (k + 1) s i + 2 * m + 2 := by ring
    -- the slack pays for the roots and collisions of a small set
    have h4 : r * r + r * (k + 1) ≤ B0 ^ 4 := by
      have hr : r ≤ B0 * B0 := by rw [← sq]; omega
      have h5 : r * r ≤ (B0 ^ 2 / 4) * (B0 ^ 2 / 4) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hq : B0 ^ 2 / 4 * 4 ≤ B0 ^ 2 := Nat.div_mul_le_self _ _
      have hkB : k + 1 ≤ B0 := Nat.le_mul_of_pos_left _ hM1
      have h6 : r * (k + 1) ≤ (B0 ^ 2 / 4) * B0 := Nat.mul_le_mul (by omega) hkB
      have h7 : (B0 ^ 2 / 4) * B0 ≤ (B0 ^ 2 / 4) * B0 ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
      have h8 : B0 ^ 4 = B0 ^ 2 * B0 ^ 2 := by ring
      set q := B0 ^ 2 / 4
      have h9 := Nat.mul_le_mul hq hq
      have h10 := Nat.mul_le_mul_right (B0 ^ 2) hq
      have h11 : q * 4 * (q * 4) = 16 * (q * q) := by ring
      have h12 : q * 4 * B0 ^ 2 = 4 * (q * B0 ^ 2) := by ring
      omega
    omega

end Arrangement
