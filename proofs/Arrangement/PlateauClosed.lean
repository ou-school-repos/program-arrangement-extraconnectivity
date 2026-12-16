import Arrangement.PuncturedBox
import Arrangement.HammingKappa

/-!
# Unconditional cube-closure plateau

Combines `kappa_plateau` (conditional on `X ≤ K−1` at maximum defect) with the
punctured-box rigidity of `PuncturedBox`, and `exists_box` for the cube `Q_K`.
-/

namespace Arrangement.ExtraConnectivity

open Arrangement

/-- Maximum-defect `(2^K−1)`-sets in `A(N,K)`, `K = j+2 ≥ 3`, have `≤ K−1` cross-collisions. -/
theorem hX_of_rigidity {N j : ℕ} (hj : 1 ≤ j)
    (W : Finset (ArrVertex N ((j + 1) + 1))) (hW : W.card = 2 ^ ((j + 1) + 1) - 1)
    (hD : DefectVal (2 ^ ((j + 1) + 1) - 1) W = E_seq (2 ^ ((j + 1) + 1) - 1)) :
    cross_collisions W ≤ j + 1 := by
  have hD' : Claims.PaperLevel.defect W = E_seq W.card := by
    unfold Claims.PaperLevel.defect
    unfold DefectVal at hD
    rw [hW]; exact hD
  obtain ⟨B, v0, hB, hv0, rfl⟩ := punctured_is_box_erase hj W hW hD'
  have := cross_collisions_erase_box_le hB hv0
  omega

/-- **Cube-closure plateau, unconditional.** For `K = k+1 ≥ 3` and slack
`m ≥ (2^K K)^4`: `κ_{2^K−2} = κ_{2^K−1} = |∂Q_K|`. -/
theorem kappa_plateau_closed {n' j : ℕ} (hj : 1 ≤ j)
    (hm : (2 ^ ((j + 1) + 1) * ((j + 1) + 1)) ^ 4 ≤ n' - (j + 1)) :
    ∃ B : Finset (ArrVertex (n' + 1) ((j + 1) + 1)),
      Claims.PaperLevel.IsBox ((j + 1) + 1) B ∧ B.card = 2 ^ ((j + 1) + 1) ∧
      kappa (2 ^ ((j + 1) + 1) - 2) (n' + 1) ((j + 1) + 1) = (external_neighbors B : ℕ∞) ∧
      kappa (2 ^ ((j + 1) + 1) - 1) (n' + 1) ((j + 1) + 1) = (external_neighbors B : ℕ∞) := by
  have h2 : 2 ≤ 2 ^ ((j + 1) + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbig : 2 * (j + 2) ≤ (2 ^ ((j + 1) + 1) * ((j + 1) + 1)) ^ 4 := by
    have h1 : 1 ≤ 2 ^ ((j + 1) + 1) * ((j + 1) + 1) := by nlinarith
    have : 2 ^ ((j + 1) + 1) * ((j + 1) + 1) ≤ (2 ^ ((j + 1) + 1) * ((j + 1) + 1)) ^ 4 :=
      Nat.le_self_pow (by norm_num) _
    nlinarith
  have hKd : (j + 1) + 1 + ((j + 1) + 1) ≤ n' + 1 := by omega
  obtain ⟨B, hB, hcard⟩ := exists_box (n := n' + 1) (K := (j + 1) + 1) (d := (j + 1) + 1)
    le_rfl hKd
  have hX : ∀ W : Finset (ArrVertex (n' + 1) ((j + 1) + 1)),
      W.card = 2 ^ ((j + 1) + 1) - 1 →
      DefectVal (2 ^ ((j + 1) + 1) - 1) W = E_seq (2 ^ ((j + 1) + 1) - 1) →
      cross_collisions W ≤ j + 1 := fun W hW hD => hX_of_rigidity hj W hW hD
  refine ⟨B, hB, hcard, kappa_plateau (by omega) hB hcard hm hX, ?_⟩
  exact kappa_pow_two_exact (by omega) (by omega) hB hcard hm
end Arrangement.ExtraConnectivity
