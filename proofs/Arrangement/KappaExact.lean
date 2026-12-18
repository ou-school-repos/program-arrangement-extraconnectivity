import Arrangement.HammingKappa
import Arrangement.EventualProfile

/-!
# Exact `κ_g` at large slack

`kappa_sandwich_large_slack` pins `κ_g` between `Φ(g+1)` and the Hamming value `H(g+1)`.
`Φ = H` is equivalent (`eventual_hamming_exact_iff_collisions`) to the Hamming ball
maximizing cross-collisions among maximum-defect sets (`hcol`).  The collision
maximality theorem `Arrangement.hamming_collision_max` (HammingCollisionMax.lean) discharges `hcol`;
the unconditional result is `kappa_exact_closed` (KappaBinaryClosed.lean).
-/

namespace Arrangement.ExtraConnectivity

open Arrangement Arrangement.Claims

theorem kappa_exact_of_collisions {n' k g : ℕ} (hk : 2 ≤ k) (hg : g + 1 ≤ 2 ^ (k + 1))
    (hne : g + 1 ≠ 2 ^ (k + 1) - 1) (hm : ((g + 1) * (k + 1)) ^ 4 ≤ n' - k)
    (hcol : ∀ V : Finset (ArrVertex (n' + 1) (k + 1)), V.card = g + 1 →
        sum_unique_roots V = (g + 1) * (k + 1) - E_seq (g + 1) →
        ∀ W : Finset (ArrVertex (n' + 1) (k + 1)), W.card = g + 1 →
          external_neighbors W = hamming_profile (g + 1) (n' + 1) (k + 1) →
          sum_unique_roots W = (g + 1) * (k + 1) - E_seq (g + 1) →
          cross_collisions V ≤ cross_collisions W) :
    kappa g (n' + 1) (k + 1) = (hamming_profile (g + 1) (n' + 1) (k + 1) : ℕ∞) := by
  obtain ⟨hlow, hup, -⟩ := kappa_sandwich_large_slack hk hg hne hm
  have hbl : bit_length g ≤ k + 1 := by
    unfold bit_length
    rw [Nat.size_le]
    omega
  have hB : (g + 1) * (k + 1) ≤ ((g + 1) * (k + 1)) ^ 4 := by
    have : 1 ≤ (g + 1) * (k + 1) := by nlinarith
    exact Nat.le_self_pow (by norm_num) _
  have hRK : g + 1 ≤ (g + 1) * (k + 1) := by nlinarith
  have hKK : k + 1 ≤ (g + 1) * (k + 1) := by nlinarith
  have hemb : can_embed_hypercube (g + 1) (n' + 1) (k + 1) := by
    unfold can_embed_hypercube
    have : g + 1 - 1 = g := by omega
    rw [this]
    constructor <;> omega
  have hsq : (g + 1) * (g + 1) ≤ ((g + 1) * (k + 1)) ^ 4 := by
    have h1 : (g + 1) * (g + 1) ≤ ((g + 1) * (k + 1)) * ((g + 1) * (k + 1)) :=
      Nat.mul_le_mul hRK hRK
    have h2 : ((g + 1) * (k + 1)) * ((g + 1) * (k + 1)) ≤ ((g + 1) * (k + 1)) ^ 4 := by
      have : ((g + 1) * (k + 1)) ^ 4 = ((g + 1) * (k + 1)) ^ 2 * ((g + 1) * (k + 1)) ^ 2 := by ring
      nlinarith [Nat.one_le_pow 2 ((g + 1) * (k + 1)) (by nlinarith)]
    omega
  have hlarge : (g + 1) * (g + 1) - (g + 1) < n' + 1 - (k + 1) + 1 := by omega
  have hΦ := (_root_.Arrangement.eventual_hamming_exact_iff (n := n' + 1) (k := k + 1) (g + 1) hemb hlarge).mpr hcol
  rw [hΦ] at hlow
  exact le_antisymm hup hlow

end Arrangement.ExtraConnectivity
