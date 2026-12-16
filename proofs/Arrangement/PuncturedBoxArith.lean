import Arrangement.MaxDefectCollisions
import Arrangement.CubeClosureArithmetic

/-!
# Two-slice arithmetic for punctured boxes

At volume `2^(j+2) − 1` (so `K = j+2`), two positive slices `a₁ = 2^(j+1)+u`,
`a₂ = 2^(j+1)−1−u` (`u ≤ 2^j`) attain the maximum defect `E(2^(j+2)−1)` only when
`u = 0`, i.e. `(a₁,a₂) = (2^(j+1), 2^(j+1)−1)`.  Exact deficit:
`(j+1)·u − E(u) − E(u+1)`.
-/

namespace Arrangement

lemma popcount_add_one_le (u : ℕ) (h : 2 ≤ u) : popcount u + 1 ≤ u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    have hd := popcount_div_two u
    by_cases h4 : u < 4
    · interval_cases u <;> simp [popcount]
    · have := ih (u / 2) (by omega) (by omega)
      omega

/-- Strict deficit for `u ≥ 1`. -/
lemma two_slice_deficit_pos (j u : ℕ) (hj : 1 ≤ j) (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ j) :
    E_seq (2 ^ (j + 1) + u) + E_seq (2 ^ (j + 1) - 1 - u) + (2 ^ (j + 1) - 1 - u)
      < E_seq (2 ^ (j + 2) - 1) := by
  have hP : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have hP2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ]; ring
  have hpos : 0 < 2 ^ j := pow_pos (by norm_num) j
  have hu' : u ≤ 2 ^ (j + 1) := by omega
  have h1 := E_two_pow_add' (j + 1) u hu'
  have h2 := E_complement (j + 1) (u + 1) (by omega)
  have h3 : E_seq (2 ^ (j + 2)) = E_seq (2 ^ (j + 2) - 1) + (j + 2) := by
    have : 2 ^ (j + 2) = (2 ^ (j + 2) - 1) + 1 := by omega
    conv_lhs => rw [this]
    simp only [E_seq]
    rw [popcount_two_pow_sub_one]
  have h4 := E_two_pow_succ (j + 1)
  have h5 : E_seq (u + 1) = E_seq u + popcount u := by simp [E_seq]
  have h6 : 2 ^ (j + 1) - 1 - u = 2 ^ (j + 1) - (u + 1) := by omega
  rw [h6]
  have h7 := two_mul_E_seq_le_pow j u (by omega)
  have h8 : 2 * E_seq u + popcount u < (j + 1) * u := by
    by_cases hu2 : u = 1
    · subst hu2
      simp [E_seq, popcount]
      omega
    · have := popcount_add_one_le u (by omega)
      nlinarith
  have h2' : E_seq (2 ^ (j + 1) - (u + 1)) + (j + 1) * (u + 1)
      = E_seq (2 ^ (j + 1)) + E_seq (u + 1) := by exact_mod_cast h2
  have hrw : 2 ^ (j + 1 + 1) = 2 ^ (j + 2) := rfl
  rw [hrw] at h4
  have hle : u + 1 ≤ 2 ^ (j + 1) := by omega
  have hsub : 2 ^ (j + 1) - (u + 1) + (u + 1) = 2 ^ (j + 1) := by omega
  nlinarith
end Arrangement
