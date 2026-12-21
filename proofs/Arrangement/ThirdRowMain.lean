import Arrangement.ThirdRowStep

/-!
# Third-row lower bound: the combined induction on `k`

For `m ≥ 4`, `1 ≤ s ≤ m - 3`, `k ≥ 2` and `S ⊆ V(A(k+m,k))` with `2m+2+s ≤ |S|` and
`2|S| ≤ |V|`, the edge boundary has at least `W_s(k)` edges.
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowMain

open Finset Arrangement Arrangement.EdgeSmall Arrangement.EdgeConnectivity
  Arrangement.ThirdRowWindow Arrangement.ThirdRowStep Arrangement.ThirdRowSlope
open scoped Classical

private lemma slope_wrap (m s j n : ℕ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m)
    (hn : n = m + (j + 1 + 2)) (S : Finset (ArrVertex n (j + 1 + 2)))
    (hlo : 2 * m + 2 + s ≤ S.card) (hhi : S.card ≤ 6 * m) :
    W m s (j + 3) ≤ ((edgeBdry S).card : ℤ) := by
  subst hn
  have := bdry_ge_W_slope m s j hm hs hsm S hlo hhi
  have h0 : (0 : ℤ) ≤ ((j : ℤ) * m) * (S.card - (2 * m + 2 + s)) :=
    mul_nonneg (by positivity) (by have : (2 * m + 2 + s : ℤ) ≤ S.card := by exact_mod_cast hlo
                                   linarith)
  linarith

private lemma small_wrap (m s k' n' : ℕ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m)
    (hk' : 2 ≤ k') (hn : n' = m + k') (S : Finset (ArrVertex (n' + 1) (k' + 1)))
    (hR : 6 * m ≤ S.card)
    (hsmall : ∀ (p : Fin (k' + 1)) (s' : Fin (n' + 1)),
      (sliceAt0 (front p S) s').card ≤ 2 * m + 1 + s) :
    W m s (k' + 1) ≤ ((edgeBdry S).card : ℤ) := by
  subst hn
  exact all_small_third m s k' hm hs hsm hk' S hR hsmall

theorem third_window_all (m s : ℕ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m) (k : ℕ)
    (hk : 2 ≤ k) :
    ∀ n, n = k + m → ∀ S : Finset (ArrVertex n k), 2 * m + 2 + s ≤ S.card →
      2 * S.card ≤ n.descFactorial k → W m s k ≤ ((edgeBdry S).card : ℤ) := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    intro n hn S hlo hhalf
    obtain rfl : n = 2 + m := hn
    have e : (2 + m).descFactorial 2 = (2 + m) * (m + 1) := by
      rw [show 2 + m = m + 2 by omega]
      simp [Nat.descFactorial_succ, Nat.mul_comm]
    exact window_two_third m s hm hs hsm S hlo (e ▸ hhalf)
  | succ k' hk' ih =>
    intro n hn S hlo hhalf
    obtain rfl : n = k' + m + 1 := by omega
    by_cases hle : S.card ≤ 6 * m
    · obtain ⟨j, rfl⟩ : ∃ j, k' = j + 2 := ⟨k' - 2, by omega⟩
      exact slope_wrap m s j (j + 2 + m + 1) hm hs hsm (by omega) S hlo hle
    by_cases hbig : ∃ (p : Fin (k' + 1)) (s' : Fin (k' + m + 1)),
        2 * m + 2 + s ≤ (sliceAt0 (front p S) s').card
    · obtain ⟨p, s', hs'⟩ := hbig
      have hhalf' : 2 * S.card ≤ (k' + m + 1) * (k' + m).descFactorial k' := by
        rwa [Nat.succ_descFactorial_succ] at hhalf
      have h := third_window_step m s k' hm hs hsm hk'
        (fun U h1 h2 => ih (k' + m) rfl U h1 h2) (front p S) (by rwa [card_front])
        ⟨s', hs'⟩
      rwa [card_edgeBdry_front] at h
    · push Not at hbig
      exact small_wrap m s k' (k' + m) hm hs hsm hk' (by omega) S (by omega)
        fun p s' => by have := hbig p s'; omega

end Arrangement.ThirdRowMain
