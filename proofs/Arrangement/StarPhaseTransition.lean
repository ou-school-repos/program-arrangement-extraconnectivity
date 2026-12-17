import Arrangement.GeneralKappa
import Arrangement.FullStarBasic

/-!
# The finite-alphabet Hamming/star phase transition

The full-star construction gives a general upper bound on `g`-extra connectivity
that competes with the Hamming-ball upper bound. The literal
`GeneralKappaConjecture` is false for every `k ≥ 6`: at `(n,g) = (2k,k²)`, the
full star lies below every Hamming candidate in the range. The instance
`(11,6,30)` gives the concrete values `450 < min (476,480)`.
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

/-! ## Failure for every `k ≥ 6` at `(n, k, g) = (2k, k, k²)` -/

private lemma two_mul_E_seq_le : ∀ d r : ℕ, r ≤ 2 ^ d → 2 * E_seq r ≤ r * d := by
  intro d
  induction d with
  | zero =>
    intro r hr
    interval_cases r <;> simp [E_seq, popcount]
  | succ d ih =>
    intro r hr
    rcases le_total r (2 ^ d) with h | h
    · exact (ih r h).trans (Nat.mul_le_mul_left r (Nat.le_succ d))
    · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h
      have hx : x ≤ 2 ^ d := by rw [pow_succ] at hr; omega
      have hp := E_seq_pow d
      have hx' := ih x hx
      have hsplit : E_seq (2 ^ d + x) = E_seq (2 ^ d) + E_seq x + x := by
        have h := E_seq_sum_decomposition (d + 1) x (by simpa using hx)
        simpa using h
      rw [hsplit]
      nlinarith

private lemma popcount_mersenne : ∀ d : ℕ, popcount (2 ^ d - 1) = d := by
  intro d
  induction d with
  | zero => simp [popcount]
  | succ d ih =>
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [show 2 ^ (d + 1) - 1 = 2 * (2 ^ d - 1) + 1 by rw [pow_succ]; omega, popcount_odd, ih]

private lemma popcount_le_of_lt : ∀ d r : ℕ, r < 2 ^ d → popcount r ≤ d := by
  intro d
  induction d with
  | zero =>
    intro r hr
    obtain rfl : r = 0 := by simpa using hr
    simp [popcount]
  | succ d ih =>
    intro r hr
    rw [pow_succ] at hr
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' r
    · rw [popcount_even]; exact (ih m (by omega)).trans (Nat.le_succ d)
    · rw [popcount_odd]; exact Nat.succ_le_succ (ih m (by omega))

private lemma popcount_lt_of_lt : ∀ d r : ℕ, r + 1 < 2 ^ d → popcount r < d := by
  intro d
  induction d with
  | zero => intro r hr; simp at hr
  | succ d ih =>
    intro r hr
    rw [pow_succ] at hr
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' r
    · rw [popcount_even]; exact Nat.lt_succ_of_le (popcount_le_of_lt d m (by omega))
    · rw [popcount_odd]; exact Nat.succ_lt_succ (ih m (by omega))

private lemma sum_bit_length_le (d : ℕ) : ∀ r : ℕ, r ≤ 2 ^ d → sum_bit_length r ≤ r * d := by
  intro r
  induction r with
  | zero => simp [sum_bit_length]
  | succ r ih =>
    intro hr
    have hb : bit_length r ≤ d := Nat.size_le.2 (by omega)
    have := ih (by omega)
    rw [sum_bit_length, Nat.succ_mul]
    omega

/-- `H(r)` without truncated subtraction, at `n = 2k` inside the cube. -/
private lemma hamming_profile_two_mul {k r : ℕ} (hk : 4 ≤ k) (hr : 1 ≤ r) (hrk : r ≤ 2 ^ k) :
    (hamming_profile r (2 * k) k : ℤ) =
      ((r : ℤ) * k - E_seq r) * k - (((r : ℤ) - 1) + sum_bit_length r - E_seq r) := by
  have hE := two_mul_E_seq_le k r hrk
  have hS := sum_bit_length_le k r hrk
  have hCE := C_constant_add_E_seq r
  have h1 : E_seq r ≤ r * k := by omega
  have h2 : C_constant r ≤ (r * k - E_seq r) * k := by
    have hC : C_constant r ≤ r * (k + 1) := by rw [Nat.mul_succ]; omega
    have h3 : r * k ≤ 2 * (r * k - E_seq r) := by omega
    have h4 : r * (2 * (k + 1)) ≤ r * (k * k) := Nat.mul_le_mul_left r (by nlinarith)
    have h5 := Nat.mul_le_mul_right k h3
    nlinarith
  unfold hamming_profile
  rw [show 2 * k - k = k by omega, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_sub h1]
  have : (C_constant r : ℤ) = ((r : ℤ) - 1) + sum_bit_length r - E_seq r := by
    have h6 : ((C_constant r + E_seq r : ℕ) : ℤ) = ((r - 1 + sum_bit_length r : ℕ) : ℤ) := by
      rw [hCE]
    push_cast [hr] at h6
    omega
  rw [this]
  push_cast
  ring

private lemma hamming_profile_succ {k r : ℕ} (hk : 4 ≤ k) (hr : 1 ≤ r) (hrk : r + 1 ≤ 2 ^ k) :
    (hamming_profile (r + 1) (2 * k) k : ℤ) = hamming_profile r (2 * k) k +
      (((k : ℤ) - popcount r) * k - (1 + bit_length r - popcount r)) := by
  rw [hamming_profile_two_mul hk (by omega) hrk, hamming_profile_two_mul hk hr (by omega),
    E_seq, sum_bit_length]
  push_cast
  ring

private lemma hamming_profile_le_succ {k r : ℕ} (hk : 4 ≤ k) (hr : 1 ≤ r)
    (hrk : r + 1 < 2 ^ k) :
    hamming_profile r (2 * k) k ≤ hamming_profile (r + 1) (2 * k) k := by
  have h := hamming_profile_succ hk hr hrk.le
  have hp := popcount_lt_of_lt k r hrk
  have hb : bit_length r ≤ k := Nat.size_le.2 (by omega)
  have : (0 : ℤ) ≤ ((k : ℤ) - popcount r) * k - (1 + bit_length r - popcount r) := by
    have h1 : (1 : ℤ) ≤ (k : ℤ) - popcount r := by omega
    have h2 : (4 : ℤ) ≤ k := by exact_mod_cast hk
    have h3 : (bit_length r : ℤ) ≤ k := by exact_mod_cast hb
    nlinarith
  omega

/-- Inside the cube, `H` never drops below an earlier value `H(a)`, `a ≤ 2^k - 2`. -/
private lemma hamming_profile_mono_from {k a r : ℕ} (hk : 4 ≤ k) (ha : 1 ≤ a)
    (ha2 : a + 2 ≤ 2 ^ k) (har : a ≤ r) (hrk : r ≤ 2 ^ k) :
    hamming_profile a (2 * k) k ≤ hamming_profile r (2 * k) k := by
  have hlt : ∀ s, a ≤ s → s < 2 ^ k →
      hamming_profile a (2 * k) k ≤ hamming_profile s (2 * k) k := by
    intro s has
    induction s, has using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ s has ih =>
      intro hs
      exact (ih (by omega)).trans (hamming_profile_le_succ hk (by omega) hs)
  rcases hrk.lt_or_eq with h | rfl
  · exact hlt r har h
  · -- the last two steps: `H(2^k) - H(2^k - 2) = k - 3 ≥ 0`
    have h16 : 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
    obtain ⟨t, ht⟩ : ∃ t, 2 ^ k = t + 2 := ⟨2 ^ k - 2, by omega⟩
    refine (hlt t (by omega) (by omega)).trans ?_
    have s1 := hamming_profile_succ (r := t) hk (by omega) (by omega)
    have s2 := hamming_profile_succ (r := t + 1) hk (by omega) (by omega)
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    have hp1 : popcount (t + 1) = k := by
      rw [show t + 1 = 2 ^ k - 1 by omega, popcount_mersenne]
    have hp0 : popcount t + 1 = k := by
      have hu : t = 2 * (2 ^ (k - 1) - 1) := by omega
      rw [hu, popcount_even, popcount_mersenne]; omega
    have hb : ∀ u, 2 ^ (k - 1) ≤ u → u < 2 ^ k → bit_length u = k := by
      intro u h1 h2
      have h3 : bit_length u ≤ k := Nat.size_le.2 h2
      have h4 : k - 1 < bit_length u := Nat.lt_size.2 h1
      omega
    rw [hb t (by omega) (by omega)] at s1
    rw [hb (t + 1) (by omega) (by omega), hp1] at s2
    rw [show t + 1 + 1 = 2 ^ k by omega] at s2
    have hpt : (popcount t : ℤ) = k - 1 := by omega
    rw [hpt] at s1
    have e1 : ((k : ℤ) - ((k : ℤ) - 1)) * k - (1 + k - ((k : ℤ) - 1)) = k - 2 := by ring
    have e2 : ((k : ℤ) - k) * k - (1 + k - (k : ℤ)) = -1 := by ring
    rw [e1] at s1
    rw [e2] at s2
    omega

private lemma sq_add_three_le_two_pow {k : ℕ} (hk : 6 ≤ k) : k * k + 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; nlinarith

private lemma sq_lt_two_pow {k : ℕ} (hk : 10 ≤ k) : k * k < 2 ^ (k - 3) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show k + 1 - 3 = k - 3 + 1 by omega, pow_succ]
    nlinarith

private lemma star_lt_hamming_of_cube {k d : ℕ} (hk : 6 ≤ k) (hd : k * k + 1 ≤ 2 ^ d)
    (hdk : (k + 2) * d + 1 ≤ k * k) :
    Nat.choose k 2 * k * (k + 1) < hamming_profile (k * k + 1) (2 * k) k := by
  have h3 := sq_add_three_le_two_pow hk
  have hH := hamming_profile_two_mul (k := k) (r := k * k + 1) (by omega) (by omega)
    (by omega)
  have hE := two_mul_E_seq_le d _ hd
  have hS := sum_bit_length_le d _ hd
  have hchoose : 2 * Nat.choose k 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have hstar : 2 * ((Nat.choose k 2 * k * (k + 1) : ℕ) : ℤ) =
      (k : ℤ) * k * ((k : ℤ) * k - 1) := by
    have : 2 * (Nat.choose k 2 * k * (k + 1)) = k * (k - 1) * k * (k + 1) := by
      rw [← hchoose]; ring
    have h := congrArg (fun x : ℕ => (x : ℤ)) this
    push_cast [show 1 ≤ k by omega] at h ⊢
    rw [h]; ring
  have hE' : 2 * (E_seq (k * k + 1) : ℤ) ≤ ((k : ℤ) * k + 1) * d := by exact_mod_cast hE
  have hS' : (sum_bit_length (k * k + 1) : ℤ) ≤ ((k : ℤ) * k + 1) * d := by
    exact_mod_cast hS
  have hdk' : ((k : ℤ) + 2) * d + 1 ≤ k * k := by exact_mod_cast hdk
  have h6 : (6 : ℤ) ≤ k := by exact_mod_cast hk
  rw [← Int.ofNat_lt, hH]
  push_cast at hstar ⊢
  have e0 : (0 : ℤ) ≤ E_seq (k * k + 1) := by positivity
  have p1 : ((k : ℤ) - 1) * (2 * E_seq (k * k + 1)) ≤
      ((k : ℤ) - 1) * (((k : ℤ) * k + 1) * d) := mul_le_mul_of_nonneg_left hE' (by omega)
  have p2 : ((k : ℤ) * k + 1) * (((k : ℤ) + 2) * d + 1) ≤
      ((k : ℤ) * k + 1) * (k * k) := mul_le_mul_of_nonneg_left hdk' (by positivity)
  have p3 : (0 : ℤ) ≤ ((k : ℤ) * k + 1) * d := by positivity
  nlinarith

private lemma star_lt_hamming {k : ℕ} (hk : 6 ≤ k) :
    Nat.choose k 2 * k * (k + 1) < hamming_profile (k * k + 1) (2 * k) k := by
  rcases lt_or_ge k 10 with h | h
  · rcases (show k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 by omega) with rfl | rfl | rfl | rfl
    · have hs : sum_bit_length 37 = 159 := by decide
      norm_num [hamming_profile, C_constant, hs, E_seq, popcount, Nat.choose]
    · have hs : sum_bit_length 50 = 237 := by decide
      norm_num [hamming_profile, C_constant, hs, E_seq, popcount, Nat.choose]
    · have hs : sum_bit_length 65 = 328 := by decide
      norm_num [hamming_profile, C_constant, hs, E_seq, popcount, Nat.choose]
    · exact star_lt_hamming_of_cube (d := 7) (by omega) (by norm_num) (by norm_num)
  · have h1 := sq_lt_two_pow h
    refine star_lt_hamming_of_cube (d := k - 3) hk (by omega) ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    rw [Nat.add_sub_cancel]
    nlinarith

/-- **The equality fails for every `k ≥ 6`**, at `(n, g) = (2k, k²)`: the full
star is a `k²`-extra cut smaller than every Hamming-ball value in range. -/
theorem not_generalKappaConjectureAt_two_mul {k : ℕ} (hk : 6 ≤ k) :
    ¬ GeneralKappaConjectureAt (2 * k) k (k * k) := by
  intro h
  have h3 := sq_add_three_le_two_pow hk
  have hmin : min k (2 * k - k) = k := by omega
  have hAt := h (by rw [hmin]; omega)
  rw [hmin] at hAt
  have hlo : ((hamming_profile (k * k + 1) (2 * k) k : ℕ) : ℕ∞) ≤
      kappa (k * k) (2 * k) k := by
    rw [hAt]
    refine le_iInf₂ fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    exact_mod_cast hamming_profile_mono_from (by omega) (by omega) (by omega) hr.1 hr.2
  have hup := kappa_le_star_bound (n := 2 * k) (k := k) (by omega) (by omega) (k * k)
    (by rw [show 2 * k - k = k by omega])
  rw [show 2 * k - k = k by omega] at hup
  have := hlo.trans hup
  exact absurd (star_lt_hamming hk) (not_lt.2 (by exact_mod_cast this))

end Arrangement.GeneralPhase
