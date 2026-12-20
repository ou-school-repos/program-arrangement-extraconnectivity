import Arrangement.EdgeParamBase
import Arrangement.EdgeNextWindow

/-!
# Small-slice step for the parameterized post-clique edge bound

This file isolates the all-slices-small branch of the proposed uniform
`lambda_(m+r)` theorem.  The remaining branch is the heavy/middle/light
induction, which belongs in a separate module.
-/

set_option autoImplicit false

namespace Arrangement.EdgeConnectivity

open Finset

private lemma param_small_arith (m k r : ℤ) (hm : 4 ≤ m) (hr1 : 1 ≤ r)
    (hr : r ≤ m) (hk : 3 ≤ k) :
    (k - 1) * ((m + 1) * (k - 1) * m + r * k * m - r * (r + 1)) ≤
      k * (k - 2) * m * (2 * m + r) := by
  let K := k - 1
  have hK : 2 ≤ K := by dsimp [K]; omega
  have hKnat : 0 ≤ K := by omega
  have hM : 0 ≤ m := by omega
  have hr1' : 1 ≤ r := hr1
  have hr' : r ≤ m := hr
  have hrNat : 0 ≤ r := by omega
  have hbase : 0 ≤ 2 * r ^ 2 - (3 * m - 2) * r + 2 * m ^ 2 - 4 * m := by
    have hsquare : 0 ≤ (4 * r - (3 * m - 2)) ^ 2 := sq_nonneg _
    have hconst : 0 ≤ 7 * m ^ 2 - 20 * m - 4 := by nlinarith [sq_nonneg (m - 4)]
    nlinarith [hsquare, hconst]
  have hfactor :
      (K ^ 2 - 2) * m ^ 2 - K ^ 2 * m - (K + 1) * r * m + K * r * (r + 1) =
        (2 * r ^ 2 - (3 * m - 2) * r + 2 * m ^ 2 - 4 * m) +
          (K - 2) * ((K + 2) * m * (m - 1) + r * (r + 1 - m)) := by ring
  have hbracket : 0 ≤ (K + 2) * m * (m - 1) + r * (r + 1 - m) := by
    have h1 : 4 * m * (m - 1) ≤ 4 * ((K + 2) * m * (m - 1)) := by
      have hK2 : 4 ≤ K + 2 := by omega
      nlinarith [mul_nonneg (by omega : 0 ≤ (K + 2) - 4)
        (mul_nonneg (by omega : 0 ≤ m) (by omega : 0 ≤ m - 1))]
    have h2 : -(m ^ 2) ≤ 4 * r * (r + 1 - m) := by
      nlinarith [sq_nonneg (2 * r - (m - 1))]
    have h3 : 0 ≤ 16 * m * (m - 1) - m ^ 2 := by nlinarith
    nlinarith
  have hkK : k = K + 1 := by dsimp [K]; omega
  have hKexpr :
      (K + 1) * (K - 1) * m * (2 * m + r) -
        K * ((m + 1) * K * m + r * (K + 1) * m - r * (r + 1)) =
      (K ^ 2 - 2) * m ^ 2 - K ^ 2 * m - (K + 1) * r * m + K * r * (r + 1) := by
    ring
  have hdiff :
      (K + 1) * (K - 1) * m * (2 * m + r) -
        K * ((m + 1) * K * m + r * (K + 1) * m - r * (r + 1)) =
      (2 * r ^ 2 - (3 * m - 2) * r + 2 * m ^ 2 - 4 * m) +
        (K - 2) * ((K + 2) * m * (m - 1) + r * (r + 1 - m)) := by
    rw [hKexpr, hfactor]
  have hKrel : k = K + 1 := hkK
  rw [hKrel]
  have hdiff' :
      (K + 1) * (K - 1) * m * (2 * m + r) -
        (K + 1 - 1) * ((m + 1) * (K + 1 - 1) * m + r * (K + 1) * m - r * (r + 1)) =
      (2 * r ^ 2 - (3 * m - 2) * r + 2 * m ^ 2 - 4 * m) +
        (K - 2) * ((K + 2) * m * (m - 1) + r * (r + 1 - m)) := by
    simpa only [show K + 1 - 1 = K by omega] using hdiff
  nlinarith [hdiff', hbase, mul_nonneg (by omega : 0 ≤ K - 2) hbracket]

/-- The exact profile settles the first part of the parameterized window. -/
lemma targetZ_small_card {m k' r : ℕ} (hm : 4 ≤ m) (hr1 : 1 ≤ r)
    (hr : r ≤ m) (hk : 2 ≤ k') (S : Finset (ArrVertex (m + k' + 1) (k' + 1)))
    (hlo : m + 1 + r ≤ S.card) (hhi : S.card ≤ 2 * m + 1) :
    targetZ r (k' + 1) m ≤ (edgeBdry S).card := by
  have hprofile := Arrangement.EdgeSmall.card_edgeBdry_add_profile
    (m := m) S hhi
  have hformula := Arrangement.EdgeSmall.inner2_le_profile (m := m) S hhi
  set e := S.card - (m + 1) with he
  have hR : S.card = m + 1 + e := by dsimp [e]; omega
  have helo : r ≤ e := by dsimp [e]; omega
  have hehi : e ≤ m := by dsimp [e]; omega
  have hprof : Arrangement.EdgeSmall.profile m S.card = (m + 1) * m + e * (e + 1) := by
    rw [Arrangement.EdgeSmall.profile_top (by omega : m + 1 ≤ S.card)]
    rw [hR]
    rw [show m + 1 + e - m = e + 1 by omega, show e + 1 - 1 = e by omega]
    ring
  have htargetAdd : targetZ r (k' + 1) m + r * (r + 1) =
      (m + 1) * k' * m + r * (k' + 1) * m := by
    unfold targetZ
    have hsub : r * (r + 1) ≤ (m + 1) * k' * m + r * (k' + 1) * m := by
      have hkm : r + 1 ≤ (k' + 1) * m := by nlinarith
      have hmul := Nat.mul_le_mul_left r hkm
      calc
        r * (r + 1) ≤ r * ((k' + 1) * m) := hmul
        _ = r * (k' + 1) * m := by ring
        _ ≤ (m + 1) * k' * m + r * (k' + 1) * m := Nat.le_add_left _ _
    rw [show k' + 1 - 1 = k' by omega]
    exact Nat.sub_add_cancel hsub
  have hmargin : (m + 1) * m + e * (e + 1) + targetZ r (k' + 1) m ≤
      (m + 1 + e) * (k' + 1) * m := by
    have hcoef : 0 ≤ (k' + 1) * m - e - r - 1 := by nlinarith
    have heInt : (r : ℤ) ≤ e := by exact_mod_cast helo
    have hcoefInt : 0 ≤ ((k' : ℤ) + 1) * m - (e : ℤ) - (r : ℤ) - 1 := by
      have hmI : (4 : ℤ) ≤ m := by exact_mod_cast hm
      have hkI : (2 : ℤ) ≤ k' := by exact_mod_cast hk
      have heI : (e : ℤ) ≤ m := by exact_mod_cast hehi
      have hrI : (r : ℤ) ≤ m := by exact_mod_cast hr
      nlinarith
    have hprodInt : 0 ≤ ((e : ℤ) - r) * (((k' : ℤ) + 1) * m - (e : ℤ) - (r : ℤ) - 1) :=
      mul_nonneg (by linarith) hcoefInt
    have hcast : (targetZ r (k' + 1) m : ℤ) + r * (r + 1) =
        (m + 1) * k' * m + r * (k' + 1) * m := by exact_mod_cast htargetAdd
    have hgoal : (m + 1) * m + (targetZ r (k' + 1) m : ℤ) + e * (e + 1) ≤
        (m + 1 + e) * (k' + 1) * m := by
      nlinarith [hcast, hprodInt]
    have hgoalNat : (m + 1) * m + targetZ r (k' + 1) m + e * (e + 1) ≤
        (m + 1 + e) * (k' + 1) * m := by exact_mod_cast hgoal
    simpa [add_assoc, add_comm, add_left_comm] using hgoalNat
  have hbdry : (m + 1 + e) * ((k' + 1) * m) ≤
      (edgeBdry S).card + (m + 1) * m + e * (e + 1) := by
    rw [hprof, hR] at hprofile
    simpa [Nat.add_assoc] using hprofile
  have heq : (m + 1 + e) * (k' + 1) * m = (m + 1 + e) * ((k' + 1) * m) := by ring
  rw [heq] at hmargin
  linarith [hmargin, hbdry]

/-- If every coordinate slice has at most `m+r` words, the slice sum gives the
parameterized lower bound for `R ≥ 2m+r`. -/
lemma targetZ_all_slices_small {m k' r : ℕ} (hm : 4 ≤ m) (hr1 : 1 ≤ r)
    (hr : r ≤ m) (hk : 2 ≤ k') (S : Finset (ArrVertex (m + k' + 1) (k' + 1)))
    (hR : 2 * m + r ≤ S.card)
    (hsmall : ∀ p : Fin (k' + 1), ∀ s : Fin (m + k' + 1),
      (sliceAt0 (front p S) s).card ≤ m + r) :
    targetZ r (k' + 1) m ≤ (edgeBdry S).card := by
  classical
  have hsum := Arrangement.EdgeConnectivity.sum_inSlice_front
    (n := m + k') (k := k') S
  have htotal : (k' + 1) * (S.card * ((k' - 1) * m)) ≤ k' * (edgeBdry S).card := by
    have hby : ∀ p : Fin (k' + 1),
        S.card * ((k' - 1) * m) ≤
          ∑ s : Fin (m + k' + 1), (edgeBdry (sliceAt0 (front p S) s)).card := by
      intro p
      calc
        S.card * ((k' - 1) * m) =
            (∑ s : Fin (m + k' + 1), (sliceAt0 (front p S) s).card) * ((k' - 1) * m) := by
          rw [card_sliceAt0_sum, card_front]
        _ = ∑ s : Fin (m + k' + 1),
              (sliceAt0 (front p S) s).card * ((k' - 1) * m) := by rw [sum_mul]
        _ ≤ ∑ s : Fin (m + k' + 1),
              (edgeBdry (sliceAt0 (front p S) s)).card := by
          apply sum_le_sum
          intro s hs
          have hh := light_of_le hr (by omega) (by omega) (sliceAt0 (front p S) s)
            (hsmall p s)
          simpa using hh
    calc
      (k' + 1) * (S.card * ((k' - 1) * m))
          = ∑ p : Fin (k' + 1), S.card * ((k' - 1) * m) := by simp
      _ ≤ ∑ p : Fin (k' + 1), ∑ s : Fin (m + k' + 1),
            (edgeBdry (sliceAt0 (front p S) s)).card := sum_le_sum fun p _ => hby p
      _ = k' * (edgeBdry S).card := hsum
  have harith := param_small_arith (m := (m : ℤ)) (k := ((k' + 1 : ℕ) : ℤ))
    (r := (r : ℤ)) (by exact_mod_cast hm) (by exact_mod_cast hr1)
    (by exact_mod_cast hr) (by omega)
  have hR' : (2 : ℤ) * m + r ≤ S.card := by exact_mod_cast hR
  have htarget : ((targetZ r (k' + 1) m : ℕ) : ℤ) =
      (m + 1) * k' * m + r * (k' + 1) * m - r * (r + 1) := by
    unfold targetZ
    have hk1 : 1 ≤ k' + 1 := by omega
    have hsub : r * (r + 1) ≤ (m + 1) * k' * m + r * (k' + 1) * m := by
      have hkm : r + 1 ≤ (k' + 1) * m := by nlinarith
      have hrmul : r * (r + 1) ≤ r * ((k' + 1) * m) := Nat.mul_le_mul_left r hkm
      calc
        r * (r + 1) ≤ r * ((k' + 1) * m) := hrmul
        _ ≤ (m + 1) * k' * m + r * ((k' + 1) * m) := by omega
        _ = (m + 1) * k' * m + r * (k' + 1) * m := by ring
    rw [show k' + 1 - 1 = k' by omega]
    rw [Nat.cast_sub hsub]
    push_cast [Nat.cast_sub hk1]
    ring
  have hmul : k' * targetZ r (k' + 1) m ≤
      (k' + 1) * (S.card * ((k' - 1) * m)) := by
    have hh : (k' * targetZ r (k' + 1) m : ℕ) ≤
        (k' + 1) * (k' - 1) * m * (2 * m + r) := by
      have hk2 : k' + 1 - 2 = k' - 1 := by omega
      have hkCast1 : ((k' + 1 : ℕ) : ℤ) - 1 = k' := by omega
      have hkCast2 : ((k' + 1 : ℕ) : ℤ) - 2 = k' - 1 := by omega
      have hkCast3 : (k' : ℤ) - 1 = ((k' - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (show 1 ≤ k' by omega)]
        norm_num
      have hInt : (k' : ℤ) * (targetZ r (k' + 1) m : ℤ) ≤
          ((k' + 1 : ℕ) : ℤ) * (((k' - 1 : ℕ) : ℤ)) * m * (2 * m + r) := by
        rw [htarget]
        have h' := harith
        rw [hkCast1, hkCast2, hkCast3] at h'
        simpa using h'
      exact_mod_cast hInt
    calc
      k' * targetZ r (k' + 1) m ≤ (k' + 1) * (k' - 1) * m * (2 * m + r) := hh
      _ ≤ (k' + 1) * (S.card * ((k' - 1) * m)) := by
        have heq : (k' + 1) * (k' - 1) * m * (2 * m + r) =
            ((k' + 1) * (k' - 1) * m) * (2 * m + r) := by ring
        rw [heq]
        calc
          ((k' + 1) * (k' - 1) * m) * (2 * m + r) ≤
              ((k' + 1) * (k' - 1) * m) * S.card := Nat.mul_le_mul_left _ hR
          _ = (k' + 1) * (S.card * ((k' - 1) * m)) := by ring
  have hfinal := hmul.trans htotal
  have hkpos : 0 < k' := by omega
  exact Nat.le_of_mul_le_mul_left hfinal hkpos

/-- The all-slices-small branch of the first two-lines value.  When every
coordinate slice has at most `2m` words, the summed slice bound proves the
target as soon as `|S| ≥ 3m`. -/
lemma twoLines_all_slices_small {m k' : ℕ} (hm : 4 ≤ m) (hk' : 2 ≤ k')
    (S : Finset (ArrVertex (m + k' + 1) (k' + 1))) (hR : 3 * m ≤ S.card)
    (hsmall : ∀ p : Fin (k' + 1), ∀ s : Fin (m + k' + 1),
      (sliceAt0 (front p S) s).card ≤ 2 * m) :
    twoLinesValue (k' + 1) m ≤ (edgeBdry S).card := by
  classical
  have hsum := Arrangement.EdgeConnectivity.sum_inSlice_front
    (n := m + k') (k := k') S
  have htotal : (k' + 1) * (S.card * ((k' - 1) * m)) ≤ k' * (edgeBdry S).card := by
    have hby : ∀ p : Fin (k' + 1),
        S.card * ((k' - 1) * m) ≤
          ∑ s : Fin (m + k' + 1), (edgeBdry (sliceAt0 (front p S) s)).card := by
      intro p
      calc
        S.card * ((k' - 1) * m) =
            (∑ s : Fin (m + k' + 1), (sliceAt0 (front p S) s).card) * ((k' - 1) * m) := by
          rw [card_sliceAt0_sum, card_front]
        _ = ∑ s : Fin (m + k' + 1),
              (sliceAt0 (front p S) s).card * ((k' - 1) * m) := by rw [sum_mul]
        _ ≤ ∑ s : Fin (m + k' + 1),
              (edgeBdry (sliceAt0 (front p S) s)).card := by
          apply sum_le_sum
          intro s hs
          have hqsmall : (sliceAt0 (front p S) s).card ≤ m + m := by
            have := hsmall p s
            omega
          have hh := light_of_le (m := m) (r := m) le_rfl (by omega) (by omega)
            (sliceAt0 (front p S) s) hqsmall
          exact hh
    calc
      (k' + 1) * (S.card * ((k' - 1) * m))
          = ∑ p : Fin (k' + 1), S.card * ((k' - 1) * m) := by simp
      _ ≤ ∑ p : Fin (k' + 1), ∑ s : Fin (m + k' + 1),
            (edgeBdry (sliceAt0 (front p S) s)).card := sum_le_sum fun p _ => hby p
      _ = k' * (edgeBdry S).card := hsum
  have hmul : k' * twoLinesValue (k' + 1) m ≤
      (k' + 1) * (S.card * ((k' - 1) * m)) := by
    have harith : (k' : ℤ) * twoLinesValue (k' + 1) m ≤
        ((k' + 1 : ℕ) : ℤ) * (3 * (m : ℤ)) * (((k' - 1 : ℕ) : ℤ) * m) := by
      have hmI : (4 : ℤ) ≤ m := by exact_mod_cast hm
      have hkI : (2 : ℤ) ≤ k' := by exact_mod_cast hk'
      have hY : (twoLinesValue (k' + 1) m : ℤ) =
          2 * (k' : ℤ) * m ^ 2 + (2 * (k' : ℤ) - 2) * m := by
        unfold twoLinesValue
        push_cast
        rw [Nat.cast_sub (by omega : 4 ≤ 2 * (k' + 1))]
        push_cast
        ring_nf
      rw [hY]
      have hd : (0 : ℤ) ≤ ((k' : ℤ) - 2) * m * ((k' + 2) * m - 2 * (k' + 1)) := by
        have hlast : (0 : ℤ) ≤ ((k' + 2) * m - 2 * (k' + 1)) := by nlinarith
        exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) hlast
      have hmpos : (0 : ℤ) ≤ (m : ℤ) * (m - 4) := by nlinarith
      have hdiff : ((k' + 1 : ℕ) : ℤ) * (3 * (m : ℤ)) *
          (((k' - 1 : ℕ) : ℤ) * m) -
          (k' : ℤ) * (2 * (k' : ℤ) * m ^ 2 + (2 * (k' : ℤ) - 2) * m) =
          ((k' : ℤ) - 2) * m * ((k' + 2) * m - 2 * (k' + 1)) + m * (m - 4) := by
        rw [show ((k' + 1 : ℕ) : ℤ) = (k' : ℤ) + 1 by norm_num,
          show ((k' - 1 : ℕ) : ℤ) = (k' : ℤ) - 1 by
          rw [Nat.cast_sub (by omega : 1 ≤ k')]; norm_num]
        ring
      nlinarith [hd, hmpos]
    have hR' : (3 : ℤ) * m ≤ S.card := by exact_mod_cast hR
    have hmulZ : (k' : ℤ) * twoLinesValue (k' + 1) m ≤
        ((k' + 1 : ℕ) : ℤ) * ((S.card : ℤ) * (((k' - 1 : ℕ) : ℤ) * m)) := by
      have hmI : (0 : ℤ) ≤ m := by positivity
      have hkI : (2 : ℤ) ≤ k' := by exact_mod_cast hk'
      have hkSub : ((k' - 1 : ℕ) : ℤ) = (k' : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k')]
        norm_num
      rw [hkSub]
      have hY : (twoLinesValue (k' + 1) m : ℤ) =
          2 * (k' : ℤ) * m ^ 2 + (2 * (k' : ℤ) - 2) * m := by
        unfold twoLinesValue
        push_cast
        rw [Nat.cast_sub (by omega : 4 ≤ 2 * (k' + 1))]
        push_cast
        ring
      rw [hY]
      rw [hY] at harith
      have hfac : (0 : ℤ) ≤ ((k' + 1 : ℕ) : ℤ) *
          (((k' - 1 : ℕ) : ℤ) * m) := by positivity
      have hscale := mul_le_mul_of_nonneg_left hR' hfac
      rw [hkSub] at harith hscale
      calc
        (k' : ℤ) * (2 * (k' : ℤ) * m ^ 2 + (2 * (k' : ℤ) - 2) * m) ≤
            ((k' + 1 : ℕ) : ℤ) * (3 * (m : ℤ)) * (((k' : ℤ) - 1) * m) := harith
        _ = (((k' + 1 : ℕ) : ℤ) * (((k' : ℤ) - 1) * m)) * (3 * (m : ℤ)) := by ring
        _ ≤ (((k' + 1 : ℕ) : ℤ) * (((k' : ℤ) - 1) * m)) * (S.card : ℤ) := hscale
        _ = ((k' + 1 : ℕ) : ℤ) * ((S.card : ℤ) * (((k' : ℤ) - 1) * m)) := by ring
    exact_mod_cast hmulZ
  have hfinal := hmul.trans htotal
  exact Nat.le_of_mul_le_mul_left hfinal (by omega)

/-- The slice sum with the `m`-loss at slices of size `2m+1`. -/
lemma twoLines_slice_sum_2m1 {m k' : ℕ} (_hm : 4 ≤ m) (hk' : 2 ≤ k')
    (S : Finset (ArrVertex (m + k' + 1) (k' + 1)))
    (hsmall : ∀ p : Fin (k' + 1), ∀ s : Fin (m + k' + 1),
      (sliceAt0 (front p S) s).card ≤ 2 * m + 1) :
    (k' + 1) * (S.card * ((k' - 1) * m)) ≤
      k' * (edgeBdry S).card +
        m * ∑ p : Fin (k' + 1), ∑ s : Fin (m + k' + 1),
          (if (sliceAt0 (front p S) s).card = 2 * m + 1 then 1 else 0) := by
  classical
  have hsum := Arrangement.EdgeConnectivity.sum_inSlice_front
    (n := m + k') (k := k') S
  have hby : ∀ p : Fin (k' + 1), S.card * ((k' - 1) * m) ≤
      (∑ s : Fin (m + k' + 1), (edgeBdry (sliceAt0 (front p S) s)).card) +
        m * ∑ s : Fin (m + k' + 1),
          (if (sliceAt0 (front p S) s).card = 2 * m + 1 then 1 else 0) := by
    intro p
    have hstep : ∀ s : Fin (m + k' + 1),
        (sliceAt0 (front p S) s).card * ((k' - 1) * m) ≤
          (edgeBdry (sliceAt0 (front p S) s)).card +
            m * (if (sliceAt0 (front p S) s).card = 2 * m + 1 then 1 else 0) := by
      intro s
      have hq := hsmall p s
      by_cases hs : (sliceAt0 (front p S) s).card = 2 * m + 1
      · rw [hs, ite_eq_left rfl, Nat.mul_one]
        have h := slice_two_m_add_one (m := m) (k := k') (n := m + k') rfl (by omega)
          (sliceAt0 (front p S) s) (by omega)
        rwa [hs] at h
      · rw [ite_eq_right hs, Nat.mul_zero]
        simpa using light_of_le le_rfl (by omega) (by omega)
          (sliceAt0 (front p S) s) (by omega)
    calc S.card * ((k' - 1) * m)
        = (∑ s : Fin (m + k' + 1), (sliceAt0 (front p S) s).card) * ((k' - 1) * m) := by
          rw [card_sliceAt0_sum, card_front]
      _ = ∑ s : Fin (m + k' + 1),
            (sliceAt0 (front p S) s).card * ((k' - 1) * m) := by rw [sum_mul]
      _ ≤ ∑ s : Fin (m + k' + 1),
            ((edgeBdry (sliceAt0 (front p S) s)).card +
              m * (if (sliceAt0 (front p S) s).card = 2 * m + 1 then 1 else 0)) :=
          sum_le_sum fun s _ => hstep s
      _ = (∑ s : Fin (m + k' + 1), (edgeBdry (sliceAt0 (front p S) s)).card) +
            m * ∑ s : Fin (m + k' + 1),
              (if (sliceAt0 (front p S) s).card = 2 * m + 1 then 1 else 0) := by
          rw [sum_add_distrib, Finset.mul_sum]
  calc (k' + 1) * (S.card * ((k' - 1) * m))
      = ∑ p : Fin (k' + 1), S.card * ((k' - 1) * m) := by simp
    _ ≤ ∑ p : Fin (k' + 1),
          ((∑ s : Fin (m + k' + 1), (edgeBdry (sliceAt0 (front p S) s)).card) +
            m * ∑ s : Fin (m + k' + 1),
              (if (sliceAt0 (front p S) s).card = 2 * m + 1 then 1 else 0)) :=
        sum_le_sum fun p _ => hby p
    _ = (∑ p : Fin (k' + 1), ∑ s : Fin (m + k' + 1),
          (edgeBdry (sliceAt0 (front p S) s)).card) +
          m * ∑ p : Fin (k' + 1), ∑ s : Fin (m + k' + 1),
            (if (sliceAt0 (front p S) s).card = 2 * m + 1 then 1 else 0) := by
        rw [sum_add_distrib, Finset.mul_sum]
    _ = k' * (edgeBdry S).card +
          m * ∑ p : Fin (k' + 1), ∑ s : Fin (m + k' + 1),
            (if (sliceAt0 (front p S) s).card = 2 * m + 1 then 1 else 0) := by
        rw [hsum]

/-- At most `R / (2m+1)` slices of size `2m+1` per coordinate. -/
lemma twoLines_slice_count {m k' : ℕ} (_hk' : 2 ≤ k')
    (S : Finset (ArrVertex (m + k' + 1) (k' + 1))) :
    (∑ p : Fin (k' + 1), ∑ s : Fin (m + k' + 1),
      (if (sliceAt0 (front p S) s).card = 2 * m + 1 then 1 else 0)) ≤
      (k' + 1) * (S.card / (2 * m + 1)) := by
  classical
  have hp : ∀ p : Fin (k' + 1),
      (∑ s : Fin (m + k' + 1),
        (if (sliceAt0 (front p S) s).card = 2 * m + 1 then 1 else 0)) ≤
        S.card / (2 * m + 1) := by
    intro p
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc (∑ s : Fin (m + k' + 1),
          (if (sliceAt0 (front p S) s).card = 2 * m + 1 then 1 else 0)) * (2 * m + 1)
        = ∑ s : Fin (m + k' + 1),
            (if (sliceAt0 (front p S) s).card = 2 * m + 1 then 1 else 0) * (2 * m + 1) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ s : Fin (m + k' + 1), (sliceAt0 (front p S) s).card := by
          apply sum_le_sum
          intro s _
          by_cases h : (sliceAt0 (front p S) s).card = 2 * m + 1
          · rw [ite_eq_left h, h, Nat.one_mul]
          · rw [ite_eq_right h, Nat.zero_mul]
            exact Nat.zero_le _
      _ = S.card := by rw [card_sliceAt0_sum, card_front]
  calc (∑ p : Fin (k' + 1), ∑ s : Fin (m + k' + 1),
        (if (sliceAt0 (front p S) s).card = 2 * m + 1 then 1 else 0))
      ≤ ∑ p : Fin (k' + 1), S.card / (2 * m + 1) := sum_le_sum fun p _ => hp p
    _ = (k' + 1) * (S.card / (2 * m + 1)) := by simp

/-- The summed slice bound with the loss, in the form fed to the arithmetic. -/
lemma twoLines_slice_bound_2m1 {m k' : ℕ} (hm : 4 ≤ m) (hk' : 2 ≤ k')
    (S : Finset (ArrVertex (m + k' + 1) (k' + 1)))
    (hsmall : ∀ p : Fin (k' + 1), ∀ s : Fin (m + k' + 1),
      (sliceAt0 (front p S) s).card ≤ 2 * m + 1) :
    (k' + 1) * (S.card * ((k' - 1) * m)) ≤
      k' * (edgeBdry S).card + m * ((k' + 1) * (S.card / (2 * m + 1))) := by
  have h1 := twoLines_slice_sum_2m1 hm hk' S hsmall
  have h2 := twoLines_slice_count (m := m) hk' S
  exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left m h2) _)

end Arrangement.EdgeConnectivity
