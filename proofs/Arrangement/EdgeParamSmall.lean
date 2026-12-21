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

/-- The arithmetic closing the `2m+1` branch: the loss `m*c` still leaves the
two-lines value below the summed slice bound. -/
private lemma twoLines_2m1_arith (m k' R c : ℕ) (hm : 4 ≤ m) (hk' : 2 ≤ k')
    (hR : 3 * m + 1 ≤ R) (hc : c = R / (2 * m + 1)) :
    (k' : ℤ) * (twoLinesValue (k' + 1) m) ≤
      ((k' + 1 : ℕ) : ℤ) * ((R : ℤ) * (((k' : ℤ) - 1) * m) - (m : ℤ) * (c : ℤ)) := by
  have hmI : (4 : ℤ) ≤ m := by exact_mod_cast hm
  have hkI : (2 : ℤ) ≤ k' := by exact_mod_cast hk'
  have hR' : (3 : ℤ) * m + 1 ≤ R := by exact_mod_cast hR
  have hc1 : (c : ℤ) * (2 * m + 1) ≤ (R : ℤ) := by
    have h : c * (2 * m + 1) ≤ R := by
      rw [hc]
      exact Nat.div_mul_le_self R (2 * m + 1)
    exact_mod_cast h
  have hpos : (0 : ℤ) < 2 * m + 1 := by linarith
  have hY : (twoLinesValue (k' + 1) m : ℤ) =
      2 * (k' : ℤ) * m ^ 2 + (2 * (k' : ℤ) - 2) * m := by
    unfold twoLinesValue
    push_cast
    rw [Nat.cast_sub (by omega : 4 ≤ 2 * (k' + 1))]
    push_cast
    ring
  rw [hY]
  push_cast
  have hkplus : 0 ≤ (k' : ℤ) + 1 := by omega
  have hkminus : 0 ≤ (k' : ℤ) - 1 := by omega
  have hmpos : 0 ≤ (m : ℤ) := by omega
  have hkmpos : 0 ≤ ((k' : ℤ) + 1) * m := mul_nonneg (by omega) hmpos
  have hcoeff : 0 ≤ ((k' : ℤ) + 1) * m * ((k' : ℤ) - 1) :=
    mul_nonneg hkmpos hkminus
  by_cases hcle : (c : ℤ) ≤ 1
  · have hrslack : 0 ≤ ((k' : ℤ) + 1) * m * ((k' : ℤ) - 1) *
        (R - (3 * m + 1)) := mul_nonneg hcoeff (by omega)
    have hcslack : 0 ≤ ((k' : ℤ) + 1) * m * (1 - c) :=
      mul_nonneg hkmpos (by omega)
    have hfactor :
        ((k' : ℤ) + 1) * m * ((k' : ℤ) - 1) * (3 * m + 1) -
          ((k' : ℤ) + 1) * m -
          (k' : ℤ) * (2 * (k' : ℤ) * m ^ 2 + (2 * (k' : ℤ) - 2) * m) =
        ((k' : ℤ) ^ 2 - 3) * m * (m - 4) +
          ((k' : ℤ) - 2) * (3 * (k' : ℤ) + 7) * m := by ring
    have hA : 0 ≤ (k' : ℤ) ^ 2 - 3 := by nlinarith
    nlinarith [hrslack, hcslack, hfactor,
      mul_nonneg hA (by nlinarith : (0 : ℤ) ≤ m - 4)]
  · have hc2 : (2 : ℤ) ≤ c := by omega
    have hc1' : (2 * (m : ℤ) + 1) * (c : ℤ) ≤ R := by nlinarith [hc1]
    have hmul : ((k' : ℤ) + 1) * m * ((k' : ℤ) - 1) * ((2 * m + 1) * c) ≤
        ((k' : ℤ) + 1) * m * ((k' : ℤ) - 1) * R :=
      mul_le_mul_of_nonneg_left hc1' hcoeff
    have hprod :
        ((k' : ℤ) + 1) * m * ((k' : ℤ) - 1) * ((2 * m + 1) * c) -
          ((k' : ℤ) + 1) * m * c =
        ((k' : ℤ) + 1) * m * c * (((k' : ℤ) - 1) * (2 * m + 1) - 1) := by ring
    have hB : 0 ≤ ((k' : ℤ) - 1) * (2 * m + 1) - 1 := by nlinarith
    have hfactor :
        2 * ((k' : ℤ) + 1) * m * (((k' : ℤ) - 1) * (2 * m + 1) - 1) -
          (k' : ℤ) * (2 * (k' : ℤ) * m ^ 2 + (2 * (k' : ℤ) - 2) * m) =
        2 * ((k' : ℤ) ^ 2 - 2) * m ^ 2 - 4 * m := by ring
    have hA : 0 ≤ (k' : ℤ) ^ 2 - 2 := by nlinarith
    have hcB : 2 * ((k' : ℤ) + 1) * m *
        (((k' : ℤ) - 1) * (2 * m + 1) - 1) ≤
        ((k' : ℤ) + 1) * m * c * (((k' : ℤ) - 1) * (2 * m + 1) - 1) := by
      nlinarith [mul_nonneg hkmpos
        (mul_nonneg (by omega : (0 : ℤ) ≤ c - 2) hB)]
    nlinarith [hmul, hprod, hfactor, hcB,
      mul_nonneg hA (by nlinarith : (0 : ℤ) ≤ m ^ 2),
      mul_nonneg hmpos (by nlinarith : (0 : ℤ) ≤ m - 2)]

/-- The all-slices-small branch with the exact loss at `2m+1`-word slices. -/
lemma twoLines_all_slices_small_2m1 {m k' : ℕ} (hm : 4 ≤ m) (hk' : 2 ≤ k')
    (S : Finset (ArrVertex (m + k' + 1) (k' + 1))) (hR : 3 * m + 1 ≤ S.card)
    (hsmall : ∀ p : Fin (k' + 1), ∀ s : Fin (m + k' + 1),
      (sliceAt0 (front p S) s).card ≤ 2 * m + 1) :
    twoLinesValue (k' + 1) m ≤ (edgeBdry S).card := by
  have h1 := twoLines_slice_bound_2m1 hm hk' S hsmall
  have h2 := twoLines_2m1_arith m k' S.card (S.card / (2 * m + 1)) hm hk' hR rfl
  have h1' : ((k' + 1 : ℕ) : ℤ) * ((S.card : ℤ) * (((k' : ℤ) - 1) * m)) ≤
      (k' : ℤ) * ((edgeBdry S).card : ℤ) +
        (m : ℤ) * (((k' + 1 : ℕ) : ℤ) * ((S.card / (2 * m + 1) : ℕ) : ℤ)) := by
    have hz : (((k' + 1) * (S.card * ((k' - 1) * m)) : ℕ) : ℤ) ≤
        ((k' * (edgeBdry S).card + m * ((k' + 1) * (S.card / (2 * m + 1))) : ℕ) : ℤ) := by
      exact_mod_cast h1
    push_cast at hz
    rw [Nat.cast_sub (by omega : 1 ≤ k')] at hz
    exact hz
  have h3 : (k' : ℤ) * (twoLinesValue (k' + 1) m) ≤ (k' : ℤ) * ((edgeBdry S).card : ℤ) := by
    nlinarith [h1', h2]
  have h3n : k' * twoLinesValue (k' + 1) m ≤ k' * (edgeBdry S).card := by
    exact_mod_cast h3
  exact Nat.le_of_mul_le_mul_left h3n (by omega)

/-- The endpoint `R=3m` omitted by the two adjacent small-slice ranges. -/
lemma twoLines_value_at_3m {m k : ℕ} (hm : 4 ≤ m) (hk : 3 ≤ k)
    (S : Finset (ArrVertex (m + k) k)) (hR : S.card = 3 * m) :
    twoLinesValue k m ≤ (edgeBdry S).card := by
  have hs := Arrangement.EdgeSmall.inner2_slope_3m (m := m) hm S (by omega)
  have hdeg := card_edgeBdry_add_inner S
  rw [show m + k - k = m by omega] at hdeg
  change (edgeBdry S).card + Arrangement.EdgeSmall.inner2 S = _ at hdeg
  have hsum : ((edgeBdry S).card : ℤ) + (Arrangement.EdgeSmall.inner2 S : ℤ) =
      (S.card : ℤ) * (k * m) := by exact_mod_cast hdeg
  have hslope : (Arrangement.EdgeSmall.inner2 S : ℤ) ≤
      5 * (m : ℤ) ^ 2 - 2 * m := by
    have hbound : Arrangement.EdgeSmall.slopeBound m S.card =
        5 * m ^ 2 - 2 * m := by
      unfold Arrangement.EdgeSmall.slopeBound
      rw [ite_eq_right (by omega)]
      rw [hR]
      rw [show 3 * m - 2 * m - 2 = m - 2 by omega]
      have hm2 : m - 2 + 2 = m := by omega
      have hprod : m * (m - 2) + 2 * m = m ^ 2 := by
        calc
          m * (m - 2) + 2 * m = m * ((m - 2) + 2) := by ring
          _ = m ^ 2 := by rw [hm2]; ring
      have hfull : 5 * m ^ 2 =
          (2 * m * m + 4 * m + 3 * m * (m - 2)) + 2 * m := by
        nlinarith [hprod]
      omega
    have hs' : Arrangement.EdgeSmall.inner2 S ≤ Arrangement.EdgeSmall.slopeBound m S.card := hs
    rw [hbound] at hs'
    have hsInt : (Arrangement.EdgeSmall.inner2 S : ℤ) ≤
        ((5 * m ^ 2 - 2 * m : ℕ) : ℤ) := by exact_mod_cast hs'
    have hsub : 2 * m ≤ 5 * m ^ 2 := by nlinarith [sq_nonneg (m : ℤ)]
    rw [Nat.cast_sub hsub] at hsInt
    push_cast at hsInt
    exact hsInt
  have htarget : (twoLinesValue k m : ℤ) =
      2 * ((k : ℤ) - 1) * (m : ℤ) ^ 2 + (2 * (k : ℤ) - 4) * m := by
    unfold twoLinesValue
    have hk1 : 1 ≤ k := by omega
    push_cast [Nat.cast_sub hk1, Nat.cast_sub (by omega : 4 ≤ 2 * k)]
    ring
  have hmI : (4 : ℤ) ≤ m := by exact_mod_cast hm
  have hkI : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hR' : (S.card : ℤ) = 3 * m := by exact_mod_cast hR
  have hgoal : (twoLinesValue k m : ℤ) ≤ (edgeBdry S).card := by
    rw [hR'] at hsum
    rw [htarget]
    nlinarith [hsum, hslope,
      mul_nonneg (by linarith : (0 : ℤ) ≤ (k : ℤ) - 3)
        (by nlinarith : (0 : ℤ) ≤ m * (m - 2))]
  exact_mod_cast hgoal

/-- With all slices at most `2m+1`, the first two-lines lower bound now covers
every side size `R ≥ 2m+2`. -/
lemma twoLines_all_small_slices {m k' : ℕ} (hm : 4 ≤ m) (hk' : 2 ≤ k')
    (S : Finset (ArrVertex (m + k' + 1) (k' + 1))) (hR : 2 * m + 2 ≤ S.card)
    (hsmall : ∀ p : Fin (k' + 1), ∀ s : Fin (m + k' + 1),
      (sliceAt0 (front p S) s).card ≤ 2 * m + 1) :
    twoLinesValue (k' + 1) m ≤ (edgeBdry S).card := by
  by_cases htop : S.card ≤ 3 * m - 1
  · exact two_lines_value_small hm (by omega) S hR htop
  · by_cases heq : S.card = 3 * m
    · exact twoLines_value_at_3m hm (by omega) S heq
    · have hlarge : 3 * m + 1 ≤ S.card := by omega
      exact twoLines_all_slices_small_2m1 hm hk' S hlarge hsmall

/-- Two slices of `m` words hold `m + 2` words: the counting fact behind the
`r = m + 1` light bound. -/
private lemma m_add_two_le (k m : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    m + 2 ≤ (k - 1) * m + k * m := by
  have h3 : 3 ≤ 2 * (k - 1) + 1 := by omega
  calc m + 2 ≤ 3 * m := by omega
    _ ≤ (2 * (k - 1) + 1) * m := Nat.mul_le_mul_right _ h3
    _ = (k - 1) * m + k * m := by
      have h2 : 2 * (k - 1) + 1 = (k - 1) + k := by omega
      rw [h2, Nat.add_mul]

/-- A heavy slice is the complement of a light one: if the rest of the universe
has at most `2m+1` words, the slice keeps `(k-1)m` outside edges per word, up to
the loss `m`. -/
lemma slice_heavy_two_m_add_one {m k' : ℕ} (_hm : 4 ≤ m) (hk' : 2 ≤ k')
    (S : Finset (ArrVertex (m + k' + 1) (k' + 1))) (s : Fin (m + k' + 1))
    (h : Fintype.card (ArrVertex (m + k') k') - (sliceAt0 S s).card ≤ 2 * m + 1) :
    (Fintype.card (ArrVertex (m + k') k') - (sliceAt0 S s).card) * ((k' - 1) * m) ≤
      (edgeBdry (sliceAt0 S s)).card + m := by
  have hc : (univ \ sliceAt0 S s).card =
      Fintype.card (ArrVertex (m + k') k') - (sliceAt0 S s).card := by
    rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ]
  rw [← hc, ← card_edgeBdry_compl]
  exact slice_two_m_add_one (n := m + k') (k := k') (by omega) (by omega) _
    (by rw [hc]; exact h)

/-- At `r = m + 1` the window target is two below the first two-line value:
`Z_(m+1)(k) = Y(k) - 2`. -/
lemma targetZ_two_m_add_one (k m : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    targetZ (m + 1) k m + 2 = twoLinesValue k m := by
  have h1 := m_add_two_le k m hm hk
  have hC : (m + 1) * (m + 2) ≤ (m + 1) * (k - 1) * m + (m + 1) * k * m := by
    calc (m + 1) * (m + 2) ≤ (m + 1) * ((k - 1) * m + k * m) :=
          Nat.mul_le_mul_left _ h1
      _ = (m + 1) * (k - 1) * m + (m + 1) * k * m := by ring
  have hZ : ((targetZ (m + 1) k m : ℕ) : ℤ) =
      ((m + 1 : ℕ) : ℤ) * ((k : ℤ) - 1) * (m : ℤ) +
        ((m + 1 : ℕ) : ℤ) * (k : ℤ) * (m : ℤ) -
        ((m + 1 : ℕ) : ℤ) * ((m : ℤ) + 2) := by
    unfold targetZ
    push_cast [Nat.cast_sub hC, Nat.cast_sub (by omega : 1 ≤ k)]
    ring
  have hY : (twoLinesValue k m : ℤ) =
      2 * ((k : ℤ) - 1) * (m : ℤ) ^ 2 + (2 * (k : ℤ) - 4) * (m : ℤ) := by
    unfold twoLinesValue
    push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 4 ≤ 2 * k)]
    ring
  have hgoal : ((targetZ (m + 1) k m + 2 : ℕ) : ℤ) = (twoLinesValue k m : ℤ) := by
    push_cast
    rw [hZ, hY]
    push_cast
    ring
  exact_mod_cast hgoal

/-- At `r = m + 1` one more coordinate adds the two-line increment `2m(m+1)`. -/
lemma targetZ_two_m_add_one_succ (k m : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    targetZ (m + 1) (k + 1) m = targetZ (m + 1) k m + 2 * m * (m + 1) := by
  have hC0 : (m + 1) * (m + 2) ≤ (m + 1) * (k - 1) * m + (m + 1) * k * m := by
    calc (m + 1) * (m + 2) ≤ (m + 1) * ((k - 1) * m + k * m) :=
          Nat.mul_le_mul_left _ (m_add_two_le k m hm hk)
      _ = (m + 1) * (k - 1) * m + (m + 1) * k * m := by ring
  have hC1 : (m + 1) * (m + 2) ≤
      (m + 1) * (k + 1 - 1) * m + (m + 1) * (k + 1) * m := by
    calc (m + 1) * (m + 2) ≤
          (m + 1) * (((k + 1) - 1) * m + (k + 1) * m) :=
          Nat.mul_le_mul_left _ (m_add_two_le (k + 1) m hm (by omega))
      _ = (m + 1) * (k + 1 - 1) * m + (m + 1) * (k + 1) * m := by ring
  have h0 : targetZ (m + 1) k m + (m + 1) * (m + 2) =
      (m + 1) * (k - 1) * m + (m + 1) * k * m := Nat.sub_add_cancel hC0
  have h1 : targetZ (m + 1) (k + 1) m + (m + 1) * (m + 2) =
      (m + 1) * (k + 1 - 1) * m + (m + 1) * (k + 1) * m := Nat.sub_add_cancel hC1
  have hX : (m + 1) * (k + 1 - 1) * m + (m + 1) * (k + 1) * m =
      (m + 1) * (k - 1) * m + (m + 1) * k * m + 2 * m * (m + 1) := by
    rw [Nat.succ_sub_one]
    have hkk : k + 1 = (k - 1) + 2 := by omega
    conv_lhs => rw [hkk]
    ring
  rw [hX, ← h0, Nat.add_right_comm] at h1
  exact Nat.add_right_cancel h1

end Arrangement.EdgeConnectivity
