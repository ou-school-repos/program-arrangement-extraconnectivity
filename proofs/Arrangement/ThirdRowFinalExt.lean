import Arrangement.ThirdRowFinal
import Arrangement.ThirdRowWitnessExt

/-!
# `λ_(2m+1+s)(A(k+m,k)) = W_s(k)` at `s ∈ {m - 2, m - 1}`, `k ≥ 3`

Together with `ThirdRowFinal` this covers every `1 ≤ s ≤ m - 1`.
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowFinalExt

open Finset Relation Arrangement Arrangement.EdgeConnectivity Arrangement.ThirdRowWindow
  Arrangement.ThirdRowMainExt Arrangement.ThirdRowWitnessExt
open scoped Classical

theorem third_row_extra_edge_connectivity_ext (m s k : ℕ) (hm : 4 ≤ m) (hs : m ≤ s + 2)
    (hsm : s + 1 ≤ m) (hk : 3 ≤ k) :
    IsLeast {c : ℕ | ∃ F : Finset (Sym2 (ArrVertex (k + m) k)),
        IsExtraEdgeCut (2 * m + 1 + s) F ∧ F.card = c} (W m s k).toNat := by
  classical
  have hW0 : 0 ≤ W m s k := by
    unfold W
    have : (2 * m + 2 + s : ℤ) * k * m ≥ (2 * m + 2 + s) * 2 * m := by
      have : (2 : ℤ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      have : (0 : ℤ) ≤ (2 * m + 2 + s) * m := by positivity
      nlinarith
    have hs' : (s : ℤ) ≤ m - 1 := by omega
    have hm' : (4 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hNbig : 2 * (2 * m + 1 + s + 1) ≤ (k + m).descFactorial k := by
    have h1 := descFactorial_ge_top_two (k + m) k (by omega) (by omega)
    have h2 : (m + 2) * (m + 1) ≤ (k + m) * (k + m - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : 2 * (2 * m + 1 + s + 1) ≤ (m + 2) * (m + 1) := by nlinarith
    exact h3.trans (h2.trans h1)
  refine isLeast_extraEdgeCut_of_witness (2 * m + 1 + s) _ hNbig
    (fun S h1 h2 => ?_) ?_
  · have := third_window_all_ext m s hm hs hsm k hk _ rfl S (by omega) h2
    omega
  · obtain ⟨S, hS, hb, hin, hout⟩ := witness_ext m s k hm hsm hk
    refine ⟨S, by omega, by omega, hin, fun x hx => ?_⟩
    obtain ⟨T, h1, h2, h3⟩ := hout x hx
    exact ⟨T, by omega, h2, h3⟩

end Arrangement.ThirdRowFinalExt
