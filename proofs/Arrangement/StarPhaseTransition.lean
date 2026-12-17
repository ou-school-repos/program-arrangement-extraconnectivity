import Arrangement.GeneralKappa
import Arrangement.FullStarBasic

/-!
# The finite-alphabet Hamming/star phase transition

The full-star construction gives a general upper bound on `g`-extra connectivity
that competes with the Hamming-ball upper bound. At `(n, k, g) = (11, 6, 30)`
the full star has size `31 = 6 * 5 + 1` and boundary `450`, while the binary
Hamming-ball floor is `min (H 31) (H 32) = min 476 480 = 476`. Hence the literal
`GeneralKappaConjecture` is false already for `k = 6`.
-/

namespace Arrangement.GeneralPhase

open Arrangement Arrangement.ExtraConnectivity Arrangement.FullStar

/-- The full radius-one star gives the general upper bound
`κ_g(A(n,k)) ≤ binom(k,2) · (n-k)(n-k+1)` for `3 ≤ k < n` and `g ≤ k(n-k)`. -/
theorem kappa_le_star_bound {n k : ℕ} (hk : 3 ≤ k) (hkn : k < n) (g : ℕ)
    (hg : g ≤ k * (n - k)) :
    kappa g n k ≤
      ((Nat.choose k 2 * (n - k) * (n - k + 1) : ℕ) : ℕ∞) := by
  let v : ArrVertex n k :=
    ⟨fun p => ⟨p.val, by have := p.isLt; omega⟩, by
      intro p q h
      exact Fin.ext (congrArg (fun x : Fin n => x.val) h)⟩
  exact kappa_le_fullStar_formula hk hkn v g hg

private lemma hamming_profile_31_11_6 : hamming_profile 31 11 6 = 476 := by
  simp [hamming_profile, E_seq, popcount, C_constant, sum_bit_length, bit_length,
    show Nat.size 1 = 1 by decide, show Nat.size 2 = 2 by decide,
    show Nat.size 3 = 2 by decide, show Nat.size 4 = 3 by decide,
    show Nat.size 5 = 3 by decide, show Nat.size 6 = 3 by decide,
    show Nat.size 7 = 3 by decide, show Nat.size 8 = 4 by decide,
    show Nat.size 9 = 4 by decide, show Nat.size 10 = 4 by decide,
    show Nat.size 11 = 4 by decide, show Nat.size 12 = 4 by decide,
    show Nat.size 13 = 4 by decide, show Nat.size 14 = 4 by decide,
    show Nat.size 15 = 4 by decide, show Nat.size 16 = 5 by decide,
    show Nat.size 17 = 5 by decide, show Nat.size 18 = 5 by decide,
    show Nat.size 19 = 5 by decide, show Nat.size 20 = 5 by decide,
    show Nat.size 21 = 5 by decide, show Nat.size 22 = 5 by decide,
    show Nat.size 23 = 5 by decide, show Nat.size 24 = 5 by decide,
    show Nat.size 25 = 5 by decide, show Nat.size 26 = 5 by decide,
    show Nat.size 27 = 5 by decide, show Nat.size 28 = 5 by decide,
    show Nat.size 29 = 5 by decide, show Nat.size 30 = 5 by decide]

private lemma hamming_profile_32_11_6 : hamming_profile 32 11 6 = 480 := by
  simp [hamming_profile, E_seq, popcount, C_constant, sum_bit_length, bit_length,
    show Nat.size 1 = 1 by decide, show Nat.size 2 = 2 by decide,
    show Nat.size 3 = 2 by decide, show Nat.size 4 = 3 by decide,
    show Nat.size 5 = 3 by decide, show Nat.size 6 = 3 by decide,
    show Nat.size 7 = 3 by decide, show Nat.size 8 = 4 by decide,
    show Nat.size 9 = 4 by decide, show Nat.size 10 = 4 by decide,
    show Nat.size 11 = 4 by decide, show Nat.size 12 = 4 by decide,
    show Nat.size 13 = 4 by decide, show Nat.size 14 = 4 by decide,
    show Nat.size 15 = 4 by decide, show Nat.size 16 = 5 by decide,
    show Nat.size 17 = 5 by decide, show Nat.size 18 = 5 by decide,
    show Nat.size 19 = 5 by decide, show Nat.size 20 = 5 by decide,
    show Nat.size 21 = 5 by decide, show Nat.size 22 = 5 by decide,
    show Nat.size 23 = 5 by decide, show Nat.size 24 = 5 by decide,
    show Nat.size 25 = 5 by decide, show Nat.size 26 = 5 by decide,
    show Nat.size 27 = 5 by decide, show Nat.size 28 = 5 by decide,
    show Nat.size 29 = 5 by decide, show Nat.size 30 = 5 by decide,
    show Nat.size 31 = 5 by decide]

private lemma kappa_30_11_6_le_450 : kappa 30 11 6 ≤ (450 : ℕ∞) := by
  have h := kappa_le_star_bound (n := 11) (k := 6) (by decide) (by decide) 30
    (by decide)
  norm_num at h ⊢
  exact h

/-- **The literal `GeneralKappaConjecture` is false.** At `(11,6,30)` the
Hamming floor is `476`, while the full star gives a `30`-extra cut of size
`450`. -/
theorem not_generalKappaConjecture : ¬ GeneralKappaConjecture := by
  intro h
  have hAt := h 11 6 30 (by decide) (by decide) (by decide)
  rw [show min 6 (11 - 6) = 5 by decide] at hAt
  have hinf : (⨅ r ∈ Finset.Icc (30 + 1) (2 ^ 5),
      (hamming_profile r 11 6 : ℕ∞)) = (476 : ℕ∞) := by
    rw [show Finset.Icc (30 + 1) (2 ^ 5) = ({31, 32} : Finset ℕ) by decide]
    simp only [Finset.iInf_insert, Finset.iInf_singleton,
      hamming_profile_31_11_6, hamming_profile_32_11_6]
    norm_num
  rw [hinf] at hAt
  have hle := kappa_30_11_6_le_450
  rw [hAt] at hle
  have hlt : (450 : ℕ∞) < 476 := by norm_num
  exact (not_lt_of_ge hle) hlt

end Arrangement.GeneralPhase
