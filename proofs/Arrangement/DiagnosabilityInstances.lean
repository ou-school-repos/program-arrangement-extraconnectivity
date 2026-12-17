import Arrangement.DiagnosabilityBridge
import Arrangement.KappaRangeClosed
import Mathlib.Tactic

/-!
# Unconditional PMC diagnosability families in the binary range

Combines the unconditional exact `κ_g` theorem on the binary range with the
Hamming-ball PMC bridge.  For `k ≥ 3`, non-plateau volumes `g + 1 ≤ 2^k`
(`g + 1 ≠ 2^k - 1`), and large slack, the exact `g`-extra conditional
diagnosability of `A(n,k)` is `κ_g(A(n,k)) + g`.  This includes arbitrarily
large `g` and the cube-completion volume `g = 2^k - 1`; the plateau volume
`g = 2^k - 2` is handled separately by the jump theorem.
-/

namespace Arrangement.DiagnosabilityInstances
open Arrangement Arrangement.Diagnosability

/-- **Unconditional binary-band PMC diagnosability.** For every non-plateau
volume `g + 1 ≤ 2^k` (`g + 1 ≠ 2^k - 1`) and slack `(2^k k)^4 ≤ n - k`, the
Hamming-ball boundary attains `κ_g`, so exact PMC `g`-extra conditional
diagnosability equals `κ_g(A(n,k)) + g` once the vertex count exceeds twice
the threshold. -/
theorem exact_diagnosability_binary_nonplateau {n k g : ℕ}
    (hk : 3 ≤ k) (hn : k + 2 ≤ n) (hn2 : 2 * k ≤ n)
    (hg : g + 1 ≤ 2 ^ k) (hne : g + 1 ≠ 2 ^ k - 1)
    (hslack : (2 ^ k * k) ^ 4 ≤ n - k)
    (hV : 2 * (hamming_profile (g + 1) n k + g) < Fintype.card (ArrVertex n k)) :
    IsExactGExtraDiagnosability (Ank n k) g (kappaG (Ank n k) g + g) := by
  have hg0 : g + 1 - 1 = g := by omega
  have hbl : bit_length g ≤ k := by
    unfold bit_length
    rw [Nat.size_le]
    omega
  have hcond : can_embed_hypercube (g + 1) n k := by
    unfold can_embed_hypercube
    rw [hg0]
    exact ⟨by omega, hbl⟩
  have hmin : ExtraConnectivity.kappa g n k =
      (hamming_profile (g + 1) n k : ℕ∞) := by
    have h := Arrangement.ExtraConnectivity.kappa_range_closed
      (n' := n - 1) (j := k - 2) (g := g) (by omega)
      (by rw [show k - 2 + 1 + 1 = k by omega]; exact hg)
      (by
        have hsub : n - 1 - (k - 2 + 1) = n - k := by omega
        rw [hsub]
        simpa [show k - 2 + 1 + 1 = k by omega] using hslack)
    have hn' : n - 1 + 1 = n := by omega
    have hk' : (k - 2 + 1) + 1 = k := by omega
    rw [hn', hk'] at h
    rw [ite_eq_right hne] at h
    exact h
  exact exact_diagnosability_hamming_ball hk hn hcond hmin hV

end Arrangement.DiagnosabilityInstances
