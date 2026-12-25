import Arrangement.MaxDefectCollisions

/-!
# Arithmetic for the cube-closure plateau

At volume `2^k - 1`, the frozen Hamming ball has exactly `k - 1`
cross-collisions. This is the one-unit boundary offset from the full cube.
-/

namespace Arrangement

lemma popcount_two_pow_sub_one (k : ℕ) : popcount (2 ^ k - 1) = k := by
  induction k with
  | zero => simp [popcount_zero]
  | succ k ih =>
      have harg : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
        rw [pow_succ]
        have hp : 0 < 2 ^ k := pow_pos (by norm_num) k
        omega
      rw [harg, popcount_odd, ih]

/-- The Hamming-ball collision constant at the predecessor of a power of two. -/
theorem C_constant_pow_two_sub_one {k : ℕ} (hk : 1 ≤ k) :
    C_constant (2 ^ k - 1) = E_seq (2 ^ k - 1) + k - 1 := by
  set N := 2 ^ k
  set R := N - 1
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hRadd : R + 1 = N := by dsimp [R, N]; omega
  have hhalfpos : 0 < 2 ^ (k - 1) := by positivity
  have hpow : N = 2 ^ (k - 1) + 2 ^ (k - 1) := by
    dsimp [N]
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_succ]
    ring
  have hRsplit : R = 2 ^ (k - 1) + (2 ^ (k - 1) - 1) := by
    dsimp [R]
    rw [hpow]
    omega
  have hbit : bit_length R = k := by
    rw [hRsplit]
    exact bit_length_two_pow_add hk (by omega)
  have hpop : popcount R = k := by
    dsimp [R, N]
    exact popcount_two_pow_sub_one k
  have hErec : E_seq N = E_seq R + popcount R := by
    rw [← hRadd]
    rfl
  have hLrec : sum_bit_length N = sum_bit_length R + bit_length R := by
    rw [← hRadd]
    rfl
  have hLpow := sum_bit_length_pow k
  have hEpow := E_seq_pow k
  have hC := C_constant_add_E_seq R
  have htarget : R + sum_bit_length R = 2 * E_seq R + k := by
    change 2 * E_seq N = k * N at hEpow
    change sum_bit_length N + N = k * N + 1 at hLpow
    rw [hErec] at hEpow
    rw [hLrec] at hLpow
    dsimp [R] at hRadd
    omega
  rw [C_constant_def]
  have hC' : C_constant R + E_seq R = (R - 1) + sum_bit_length R := hC
  omega

/-- In the frozen alphabet, `HB_(2^k-1)` has collision count `k-1`. -/
theorem cross_collisions_hamming_ball_pow_two_sub_one {k : ℕ} (hk : 2 ≤ k) :
    cross_collisions
      (hamming_ball_subset (2 ^ k - 1) (k * (2 ^ k - 1)) k
        (bit_length (2 ^ k - 2)) (by
          have hp4 : 4 ≤ 2 ^ k := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
          have hbit : bit_length (2 ^ k - 1 - 1) ≤ k := by
            rw [show 2 ^ k - 1 - 1 = 2 ^ k - 2 by omega]
            have hlt : 2 ^ k - 2 < 2 ^ k := by omega
            rw [bit_length_eq_size]
            exact Nat.size_le.mpr (by omega)
          exact hbit)
        (by
          have hp4 : 4 ≤ 2 ^ k := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
          have hR : 2 ≤ 2 ^ k - 1 := by
            have : 2 ≤ 2 ^ k := by omega
            omega
          have : k + bit_length (2 ^ k - 2) ≤ k * (2 ^ k - 1) := by
            have hb : bit_length (2 ^ k - 2) ≤ k := by
              rw [bit_length_eq_size]
              exact Nat.size_le.mpr (by omega)
            nlinarith
          exact this)) = k - 1 := by
  have hR : 1 ≤ 2 ^ k - 1 := by
    have : 2 ≤ 2 ^ k - 1 := by
      have hp4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have hp : 2 ≤ 2 ^ k := by omega
      omega
    omega
  have hdim : bit_length ((2 ^ k - 1) - 1) ≤ k := by
    rw [show (2 ^ k - 1) - 1 = 2 ^ k - 2 by omega, bit_length_eq_size]
    have hp4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact Nat.size_le.mpr (by omega)
  have hnk : k + bit_length ((2 ^ k - 1) - 1) ≤ k * (2 ^ k - 1) := by
    have hR' : 2 ≤ 2 ^ k - 1 := by
      have hp4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have hp : 2 ≤ 2 ^ k := by omega
      omega
    nlinarith [hdim, hk]
  have hk1 : 1 ≤ k := by omega
  have hformula := cross_collisions_hamming_ball_frozen hk1 hR hdim
  have hC := C_constant_pow_two_sub_one hk1
  have hsub : (2 ^ k - 1) - 1 = 2 ^ k - 2 := by omega
  calc
    cross_collisions
        (hamming_ball_subset (2 ^ k - 1) (k * (2 ^ k - 1)) k
          (bit_length (2 ^ k - 2)) (by
            have hbit : bit_length (2 ^ k - 1 - 1) ≤ k := by
              rw [hsub]
              exact hdim
            exact hbit)
          (by
            have hR' : 1 ≤ 2 ^ k - 1 := hR
            have hb : k + bit_length (2 ^ k - 2) ≤ k * (2 ^ k - 1) := by
              simpa [hsub] using hnk
            exact hb)) = C_constant (2 ^ k - 1) - E_seq (2 ^ k - 1) := by
      simpa [hsub] using hformula
    _ = k - 1 := by rw [hC]; omega

end Arrangement
