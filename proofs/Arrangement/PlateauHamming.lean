import Arrangement.PlateauClosed
import Arrangement.CubeClosureArithmetic

/-!
# Plateau value as the Hamming profile of `2^K`

`|∂Q_K| = hamming_profile (2^K)`, so the plateau equals the Hamming value at the cube.
-/

namespace Arrangement.ExtraConnectivity

open Arrangement

/-- At a power of two the collision constant equals `E(2^k)` (the cube has no collisions). -/
theorem C_constant_pow_two {k : ℕ} (_hk : 1 ≤ k) : C_constant (2 ^ k) = E_seq (2 ^ k) := by
  have hL := sum_bit_length_pow k
  have hE := E_seq_pow k
  have hN : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [C_constant_def]
  omega

/-- **Plateau at the Hamming value.** `κ_{2^K−2} = κ_{2^K−1} = hamming_profile (2^K)`
for `K = j+2 ≥ 3` and slack `m ≥ (2^K K)^4`. -/
theorem kappa_plateau_hamming {n' j : ℕ} (hj : 1 ≤ j)
    (hm : (2 ^ ((j + 1) + 1) * ((j + 1) + 1)) ^ 4 ≤ n' - (j + 1)) :
    kappa (2 ^ ((j + 1) + 1) - 2) (n' + 1) ((j + 1) + 1) =
        (hamming_profile (2 ^ ((j + 1) + 1)) (n' + 1) ((j + 1) + 1) : ℕ∞) ∧
    kappa (2 ^ ((j + 1) + 1) - 1) (n' + 1) ((j + 1) + 1) =
        (hamming_profile (2 ^ ((j + 1) + 1)) (n' + 1) ((j + 1) + 1) : ℕ∞) := by
  obtain ⟨B, hB, hcard, h1, h2⟩ := kappa_plateau_closed hj hm
  have hN : 2 ≤ 2 ^ ((j + 1) + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm1 : 1 ≤ n' - (j + 1) := by
    have : 1 ≤ (2 ^ ((j + 1) + 1) * ((j + 1) + 1)) ^ 4 :=
      Nat.one_le_pow _ _ (by nlinarith)
    omega
  have hsc := box_external_neighbors hB hcard (by omega : (j + 1) + 1 ≤ n' + 1)
  have hnm : n' + 1 - ((j + 1) + 1) = n' - (j + 1) := by omega
  rw [hnm] at hsc
  have hC := C_constant_pow_two (k := (j + 1) + 1) (by omega)
  have hE := E_seq_pow ((j + 1) + 1)
  have hEle : E_seq (2 ^ ((j + 1) + 1)) ≤ 2 ^ ((j + 1) + 1) * ((j + 1) + 1) := by
    have : (j + 1) + 1 ≥ 1 := by omega
    nlinarith
  have hext : external_neighbors B = hamming_profile (2 ^ ((j + 1) + 1)) (n' + 1) ((j + 1) + 1) := by
    unfold hamming_profile
    rw [hC, Nat.sub_mul, hnm]
    have e : E_seq (2 ^ ((j + 1) + 1)) * (n' - (j + 1)) ≤ 2 ^ ((j + 1) + 1) * ((j + 1) + 1) * (n' - (j + 1)) :=
      Nat.mul_le_mul_right _ hEle
    have hd : (n' - (j + 1) + 1) * E_seq (2 ^ ((j + 1) + 1)) =
        E_seq (2 ^ ((j + 1) + 1)) * (n' - (j + 1)) + E_seq (2 ^ ((j + 1) + 1)) := by ring
    rw [hd] at hsc
    generalize E_seq (2 ^ ((j + 1) + 1)) * (n' - (j + 1)) = A at *
    generalize 2 ^ ((j + 1) + 1) * ((j + 1) + 1) * (n' - (j + 1)) = T at *
    omega
  rw [hext] at h1 h2
  exact ⟨h1, h2⟩

end Arrangement.ExtraConnectivity
