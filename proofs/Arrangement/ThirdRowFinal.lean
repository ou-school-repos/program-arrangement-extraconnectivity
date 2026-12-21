import Arrangement.ThirdRowMain
import Arrangement.ThirdRowWitness

/-!
# `λ_(2m+1+s)(A(k+m,k)) = W_s(k)`

For `m ≥ 4`, `0 ≤ s ≤ m - 3`, `k ≥ 2`: the least edge cut leaving every component of
`A(k+m,k) - F` with at least `2m+1+s` ... words has exactly `W_s(k)` edges.
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowFinal

open Finset Relation Arrangement Arrangement.EdgeConnectivity Arrangement.ThirdRowWindow
  Arrangement.ThirdRowMain Arrangement.ThirdRowWitness
open scoped Classical

theorem third_row_extra_edge_connectivity (m s k : ℕ) (hm : 4 ≤ m) (hs : 0 ≤ s)
    (hsm : s + 3 ≤ m) (hk : 2 ≤ k) :
    IsLeast {c : ℕ | ∃ F : Finset (Sym2 (ArrVertex (k + m) k)),
        IsExtraEdgeCut (2 * m + 1 + s) F ∧ F.card = c} (W m s k).toNat := by
  classical
  have hW0 : 0 ≤ W m s k := by
    unfold W
    have : (2 * m + 2 + s : ℤ) * k * m ≥ (2 * m + 2 + s) * 2 * m := by
      have : (2 : ℤ) ≤ k := by exact_mod_cast hk
      have : (0 : ℤ) ≤ (2 * m + 2 + s) * m := by positivity
      nlinarith
    nlinarith
  have hNbig : 2 * (2 * m + 1 + s + 1) ≤ (k + m).descFactorial k := by
    have h1 := descFactorial_ge_top_two (k + m) k (by omega) (by omega)
    have h2 : (m + 2) * (m + 1) ≤ (k + m) * (k + m - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : 2 * (2 * m + 1 + s + 1) ≤ (m + 2) * (m + 1) := by nlinarith
    exact h3.trans (h2.trans h1)
  refine isLeast_extraEdgeCut_of_witness (2 * m + 1 + s) _ hNbig
    (fun S h1 h2 => ?_) ?_
  · have := third_window_all m s hm hs hsm k hk _ rfl S (by omega) h2
    omega
  · rcases eq_or_lt_of_le hk with h2 | h3
    · subst h2
      obtain ⟨S, hS, hb, hin, hout⟩ := base_set m s (2 + m) hm hs hsm (by omega)
      refine ⟨S, by omega, by omega, hin, fun x hx => ?_⟩
      have hx' : x ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, hx⟩
      refine ⟨univ \ S, ?_, sdiff_disjoint, fun y hy => ?_⟩
      · have hV : Fintype.card (ArrVertex (2 + m) 2) = (2 + m).descFactorial 2 :=
          card_arrVertex _ _
        rw [card_sdiff_of_subset (subset_univ _), card_univ, hV, hS]
        omega
      · exact ReflTransGen.mono (fun a b hab =>
          ⟨hab.1, (mem_sdiff.mp hab.2.1).2, (mem_sdiff.mp hab.2.2).2⟩) x y (hout x hx' y hy)
    · obtain ⟨S, hS, hb, hin, hout⟩ := witness_ge3 m s k hm hs hsm h3
      refine ⟨S, by omega, by omega, hin, fun x hx => ?_⟩
      obtain ⟨T, h1, h2, h3⟩ := hout x hx
      exact ⟨T, by omega, h2, h3⟩

/-- `λ_(2m+1)(A(k+m,k)) = twoLinesValue k m`: the `s = 0` instance of the third-row
theorem, i.e. the first two-parallel-lines value. -/
theorem two_lines_value_final (m k : ℕ) (hm : 4 ≤ m) (hk : 2 ≤ k) :
    IsLeast {c : ℕ | ∃ F : Finset (Sym2 (ArrVertex (k + m) k)),
        IsExtraEdgeCut (2 * m + 1) F ∧ F.card = c} (twoLinesValue k m) := by
  have hW : W m 0 k = ((twoLinesValue k m : ℕ) : ℤ) := by
    unfold W twoLinesValue
    push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 4 ≤ 2 * k),
      Nat.cast_sub (by omega : 4 ≤ k * 2)]
    ring
  have h := third_row_extra_edge_connectivity m 0 k hm (by omega) (by omega) hk
  rw [Nat.add_zero] at h
  rw [hW] at h
  simpa using h

end Arrangement.ThirdRowFinal
