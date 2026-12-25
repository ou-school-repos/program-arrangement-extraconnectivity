import Arrangement.KappaExact
import Arrangement.HammingCollisionMax
import Arrangement.PlateauHamming

/-!
# Unconditional exact `κ_g` at large slack

`kappa_exact_of_collisions` with its collision-maximality hypothesis discharged by
`hamming_collision_max` (which rests on `cross_collisions_le_Xi`).
-/

namespace Arrangement.ExtraConnectivity

open Arrangement Arrangement.Claims

theorem kappa_exact_closed {n' k g : ℕ} (hk : 2 ≤ k) (hg : g + 1 ≤ 2 ^ (k + 1))
    (hne : g + 1 ≠ 2 ^ (k + 1) - 1) (hm : ((g + 1) * (k + 1)) ^ 4 ≤ n' - k) :
    kappa g (n' + 1) (k + 1) = (hamming_profile (g + 1) (n' + 1) (k + 1) : ℕ∞) := by
  have hemb : can_embed_hypercube (g + 1) (n' + 1) (k + 1) := by
    unfold can_embed_hypercube
    have hbl : bit_length g ≤ k + 1 := by
      unfold bit_length
      rw [Nat.size_le]
      omega
    have hB : (g + 1) * (k + 1) ≤ ((g + 1) * (k + 1)) ^ 4 :=
      Nat.le_self_pow (by norm_num) _
    have hRK : g + 1 ≤ (g + 1) * (k + 1) := by nlinarith
    have hKK : k + 1 ≤ (g + 1) * (k + 1) := by nlinarith
    have : g + 1 - 1 = g := by omega
    rw [this]
    constructor <;> omega
  exact kappa_exact_of_collisions hk hg hne hm
    (hamming_collision_max (by omega) hg hemb)

/-- **Unconditional eventual Hamming exactness.** Across the binary range
`R ≤ 2^K`, the profile satisfies `Φ = H` once `R² − R < N − K + 1`. -/
theorem eventual_hamming_exact {N K R : ℕ}
    (h : can_embed_hypercube R N K)
    (hlarge : R * R - R < N - K + 1) :
    boundary_profile R N K = hamming_profile R N K := by
  have hRle : R ≤ 2 ^ K := by
    by_cases hR0 : R = 0
    · subst R
      exact Nat.zero_le _
    · have hRpos : 1 ≤ R := by omega
      have hlt := Nat.lt_size_self (R - 1)
      have hbit : Nat.size (R - 1) = bit_length (R - 1) := rfl
      rw [hbit] at hlt
      have hpow : 2 ^ bit_length (R - 1) ≤ 2 ^ K :=
        Nat.pow_le_pow_right (by norm_num) h.2
      omega
  show boundary_profile R N K = hamming_profile R N K
  refine (_root_.Arrangement.eventual_hamming_exact_iff (R := R) (n := N) (k := K)
    h hlarge).mpr ?_
  intro V hV hVr W hW hWext hWr
  by_cases hK : 1 ≤ K
  · exact hamming_collision_max hK hRle h V hV hVr W hW hWext hWr
  · have hK0 : K = 0 := by omega
    subst K
    have hzero : cross_collisions V = 0 := by
      rw [cross_collisions_eq_sum]
      apply Finset.sum_eq_zero
      intro w _
      have hm : mult V w = 0 := by
        unfold mult
        simp
      omega
    rw [hzero]
    exact Nat.zero_le _

/-- **Unified unconditional closed form for `κ_g` across the binary range.**
For `k ≥ 2`, `g + 1 ≤ 2^(k+1)`, and the stated slack, `κ_g(A(n'+1,k+1))` is the
Hamming profile of `g+1`, except at the cube-closure volume `g+1 = 2^(k+1) − 1`
where it is the Hamming profile of the cube `2^(k+1)` (the plateau value).
The plateau branch uses its natural hypothesis `hplateau`; outside that branch
the slack is `((g+1)(k+1))^4`. -/
theorem kappa_binary_range_closed {n' k g : ℕ} (hk : 2 ≤ k)
    (hg : g + 1 ≤ 2 ^ (k + 1))
    (hm : ((g + 1) * (k + 1)) ^ 4 ≤ n' - k)
    (hplateau : g + 1 = 2 ^ (k + 1) - 1 →
      (2 ^ (k + 1) * (k + 1)) ^ 4 ≤ n' - k) :
    kappa g (n' + 1) (k + 1) =
      if g + 1 = 2 ^ (k + 1) - 1 then
        (hamming_profile (2 ^ (k + 1)) (n' + 1) (k + 1) : ℕ∞)
      else
        (hamming_profile (g + 1) (n' + 1) (k + 1) : ℕ∞) := by
  by_cases hne : g + 1 = 2 ^ (k + 1) - 1
  · rw [ite_eq_left hne]
    have h1le : 1 ≤ ((g + 1) * (k + 1)) ^ 4 := by
      have : 1 ≤ (g + 1) * (k + 1) := by nlinarith
      exact Nat.one_le_pow _ _ this
    have hle : 1 ≤ n' - k := le_trans h1le hm
    have hkn : k ≤ n' := by omega
    have hj : 1 ≤ k - 1 := by omega
    have hhm2 : (2 ^ ((k - 1 + 1) + 1) * ((k - 1 + 1) + 1)) ^ 4
        ≤ n' - (k - 1 + 1) := by
      simpa [show k - 1 + 1 = k by omega] using hplateau hne
    have hplat := (kappa_plateau_hamming (n' := n') (j := k - 1) hj hhm2).1
    have hdim : (k - 1 + 1) + 1 = k + 1 := by omega
    have hgval : g = 2 ^ (k + 1) - 2 := by omega
    rw [hgval]
    simpa [hdim, show 2 ^ ((k - 1 + 1) + 1) = 2 ^ (k + 1) by congr 1] using hplat
  · rw [ite_eq_right hne]
    exact kappa_exact_closed hk hg hne hm

end Arrangement.ExtraConnectivity
