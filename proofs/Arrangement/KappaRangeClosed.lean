import Arrangement.KappaBinaryClosed
import Arrangement.PlateauHamming

/-!
# Exact `κ_g` on the whole range `g + 1 ≤ 2^K` at large slack

Combines `kappa_exact_closed` with the plateau theorem `kappa_plateau_hamming`.
For tuple length `K = k + 1 ≥ 3`, slack `≥ (2^K · K)^4`, and `g + 1 ≤ 2^K`:
`κ_g = H(g+1)`, except at `g + 1 = 2^K − 1`, where `κ_g = H(2^K)`.
-/

namespace Arrangement.ExtraConnectivity

open Arrangement Arrangement.Claims

theorem kappa_range_closed {n' j g : ℕ} (hj : 1 ≤ j) (hg : g + 1 ≤ 2 ^ ((j + 1) + 1))
    (hm : (2 ^ ((j + 1) + 1) * ((j + 1) + 1)) ^ 4 ≤ n' - (j + 1)) :
    kappa g (n' + 1) ((j + 1) + 1) =
      (if g + 1 = 2 ^ ((j + 1) + 1) - 1
        then hamming_profile (2 ^ ((j + 1) + 1)) (n' + 1) ((j + 1) + 1)
        else hamming_profile (g + 1) (n' + 1) ((j + 1) + 1) : ℕ) := by
  by_cases h : g + 1 = 2 ^ ((j + 1) + 1) - 1
  · rw [ite_eq_left h]
    have hg' : g = 2 ^ ((j + 1) + 1) - 2 := by omega
    rw [hg']
    exact (kappa_plateau_hamming hj hm).1
  · rw [ite_eq_right h]
    have hm' : ((g + 1) * ((j + 1) + 1)) ^ 4 ≤ n' - (j + 1) :=
      le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hg) 4) hm
    exact kappa_exact_closed (k := j + 1) (by omega) hg h hm'

end Arrangement.ExtraConnectivity
