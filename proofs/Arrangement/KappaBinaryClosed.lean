import Arrangement.KappaExact
import Arrangement.HammingCollisionMax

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

end Arrangement.ExtraConnectivity
