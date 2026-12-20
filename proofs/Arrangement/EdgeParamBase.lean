import Arrangement.EdgeSmallProfile
import Arrangement.EdgeProfile2m3
import Arrangement.EdgeLinearSlope
import Arrangement.A2ExtraCuts

/-!
# Base pieces for the unified `λ_(m+r)` theorem

For `1 ≤ r ≤ m` the conjectured `(m+r)`-th post-clique value is
`Z_r(k,m) = (m+1)(k-1)m + r k m - r(r+1)`.  This file proves the pieces that
do not depend on the linear-slope bound `F`:

* a light slice (at most `m+r` words) keeps `(k-1)m` outside edges per word;
* the `k = 2` base case of the theorem.
-/

set_option autoImplicit false

namespace Arrangement.EdgeConnectivity

open Finset Relation

/-- The conjectured `(m+r)`-th post-clique value. -/
def targetZ (r k m : ℕ) : ℕ := (m + 1) * (k - 1) * m + r * k * m - r * (r + 1)

/-- A set of at most `m + r` words, `r ≤ m`, keeps `(k-1)m` outside edges per word. -/
lemma light_of_le {m k n r : ℕ} (hr : r ≤ m) (hn : n = m + k)
    (hk : 1 ≤ k) (U : Finset (ArrVertex n k)) (hU : U.card ≤ m + r) :
    U.card * ((k - 1) * m) ≤ (edgeBdry U).card := by
  subst hn
  have h := Arrangement.EdgeSmall.card_edgeBdry_add_profile (m := m) U (by omega)
  have hp : Arrangement.EdgeSmall.profile m U.card ≤ U.card * m := by
    unfold Arrangement.EdgeSmall.profile
    split_ifs with h1
    · have hle : U.card * (U.card - 1) ≤ U.card * m :=
        Nat.mul_le_mul_left _ (by omega)
      simpa using hle
    · obtain ⟨t, ht⟩ : ∃ t, U.card = m + t := ⟨U.card - m, by omega⟩
      have htm : t ≤ m := by omega
      have ht1 : 1 ≤ t := by omega
      rw [ht]
      simp only [Nat.add_sub_cancel_left]
      have hle : t * (t - 1) ≤ m * (t - 1) := Nat.mul_le_mul_right _ htm
      have hsub : t - 1 + 1 = t := Nat.sub_add_cancel ht1
      nlinarith [hle, hsub]
  have e : U.card * (k * m) = U.card * ((k - 1) * m) + U.card * m := by
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  omega

/-- A slice of at most `2m+1` words keeps `(k-1)m` outside edges per word, up to a
loss of `m` at size exactly `2m+1`: `q * ((k-1)m) ≤ |∂E U| + m`. -/
lemma slice_two_m_add_one {m k n : ℕ} (hn : n = m + k) (hk : 1 ≤ k)
    (U : Finset (ArrVertex n k)) (hU : U.card ≤ 2 * m + 1) :
    U.card * ((k - 1) * m) ≤ (edgeBdry U).card + m := by
  subst hn
  have h := Arrangement.EdgeSmall.card_edgeBdry_add_profile (m := m) U hU
  have hp : Arrangement.EdgeSmall.profile m U.card ≤ U.card * m + m := by
    unfold Arrangement.EdgeSmall.profile
    split_ifs with h1
    · have hx : U.card - 1 ≤ m := by omega
      have := Nat.mul_le_mul_left U.card hx
      omega
    · have hx : m + 1 ≤ U.card := by omega
      obtain ⟨e, he⟩ : ∃ e, U.card = m + 1 + e := ⟨U.card - m - 1, by omega⟩
      have hem : e ≤ m := by omega
      rw [he, show m + 1 + e - m = e + 1 by omega, show e + 1 - 1 = e by omega]
      have hsq : e * e ≤ e * m := Nat.mul_le_mul_left e hem
      nlinarith
  have e : U.card * (k * m) = U.card * ((k - 1) * m) + U.card * m := by
    have hk' : k * m = (k - 1) * m + m := by
      conv_lhs => rw [show k = (k - 1) + 1 from (Nat.sub_add_cancel hk).symm]
      rw [Nat.add_mul, Nat.one_mul]
    rw [hk', Nat.mul_add]
  rw [e] at h
  omega

/-- The `k = 2` base of the unified theorem. -/
lemma window_two_param (m r : ℕ) (hm : 4 ≤ m) (hr1 : 1 ≤ r) (hr : r ≤ m)
    (S : Finset (ArrVertex (2 + m) 2)) (hlo : m + 1 + r ≤ S.card)
    (hhalf : 2 * S.card ≤ (2 + m) * (m + 1)) :
    targetZ r 2 m ≤ (edgeBdry S).card := by
  have hlt : S.card < (2 + m) * (2 + m - 1) := by
    rw [show 2 + m - 1 = m + 1 by omega]
    have : 0 < (2 + m) * (m + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have h := (Arrangement.A2Profile.edge_profile (n := 2 + m) (by omega) S.card hlt).2
    ⟨S, rfl, rfl⟩
  set R := S.card with hR
  set q := R / (m + 1) with hq
  set t := R % (m + 1) with ht
  have hdm : (m + 1) * q + t = R := Nat.div_add_mod R (m + 1)
  have htlt : t < m + 1 := Nat.mod_lt _ (by omega)
  have hprof : Arrangement.A2Profile.profile (2 + m) R =
      Arrangement.A2Profile.gq ((m : ℤ) + 2) q t := by
    rw [Arrangement.A2Profile.profile_eq (2 + m) R (by omega) q t (by positivity)
      (by positivity) (by push_cast; omega) (by
        push_cast
        have : ((m : ℤ) + 1) * q + t = R := by exact_mod_cast hdm
        linear_combination this)]
    congr 1
    push_cast
    ring
  rw [hprof] at h
  have hq1 : 1 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le (by omega)]
    omega
  have hq2 : 2 * q ≤ m + 2 := by
    by_contra hc
    have : (m + 3) * (m + 1) ≤ 2 * q * (m + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hR' : (R : ℤ) = ((m : ℤ) + 1) * q + t := by exact_mod_cast hdm.symm
  have key : ((m : ℤ) + 1) * m + 2 * r * m - r * (r + 1) ≤
      2 * (((2 + m : ℕ) : ℤ) - 1) * R - Arrangement.A2Profile.gq ((m : ℤ) + 2) q t := by
    have hid : 2 * (((2 + m : ℕ) : ℤ) - 1) * R - Arrangement.A2Profile.gq ((m : ℤ) + 2) q t =
        (q : ℤ) * m * (m + 2 - q) + t * (2 * m + 3 - 2 * q - t) -
          2 * min (t : ℤ) (m + 1 - q) := by
      unfold Arrangement.A2Profile.gq
      rw [hR', show (m : ℤ) + 2 - 1 - q = m + 1 - q by ring]
      push_cast
      ring
    rw [hid]
    have a1 : (1 : ℤ) ≤ q := by exact_mod_cast hq1
    have a2 : 2 * (q : ℤ) ≤ m + 2 := by exact_mod_cast hq2
    have a3 : (t : ℤ) ≤ m := by exact_mod_cast (show t ≤ m by omega)
    have a4 : (0 : ℤ) ≤ t := by positivity
    have a5 : (4 : ℤ) ≤ m := by exact_mod_cast hm
    have ar : (r : ℤ) ≤ m := by exact_mod_cast hr
    have ar1 : (1 : ℤ) ≤ r := by exact_mod_cast hr1
    rcases eq_or_lt_of_le a1 with hq' | hq'
    · -- one row: `t ≥ r` and `t ≤ m`
      have htr : (r : ℤ) ≤ t := by
        have e : q = 1 := by exact_mod_cast hq'.symm
        rw [e] at hdm
        exact_mod_cast (show r ≤ t by omega)
      rw [← hq', min_eq_left (by omega)]
      have hmono : (r : ℤ) * (2 * m - 1 - r) ≤ t * (2 * m - 1 - t) := by
        rcases eq_or_lt_of_le htr with h0 | h0
        · rw [← h0]
        · have h1 : t + r ≤ 2 * m - 1 := by
            have := a3
            have := ar
            omega
          nlinarith [mul_nonneg (sub_nonneg.2 h0) (show (0 : ℤ) ≤ 2 * m - 1 - t - r by omega)]
      nlinarith
    · have hqm : (q : ℤ) ≤ m := by omega
      -- The second factor is at least `2`, else `S` would exceed half of the graph.
      have hf : (2 : ℤ) ≤ 2 * m + 3 - 2 * q - t := by
        by_contra hc
        have e1 : (t : ℤ) = m := by omega
        have e2 : 2 * (q : ℤ) = m + 2 := by omega
        have e1' : t = m := by exact_mod_cast e1
        have e2' : 2 * q = m + 2 := by exact_mod_cast e2
        have : 2 * R = (2 + m) * (m + 1) + 2 * m := by
          rw [← hdm, e1', show 2 * ((m + 1) * q + m) = (m + 1) * (2 * q) + 2 * m by ring,
            e2']
          ring
        omega
      have c1 : 2 * (t : ℤ) ≤ t * (2 * m + 3 - 2 * q - t) := by
        have := mul_le_mul_of_nonneg_left hf a4
        linarith
      have c2 : min (t : ℤ) (m + 1 - q) ≤ t := min_le_left _ _
      have c3 : 2 * (m : ℤ) * m ≤ q * m * (m + 2 - q) := by
        nlinarith [mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ q - 2 by omega)
          (show (0 : ℤ) ≤ m - q by omega)) (show (0 : ℤ) ≤ m by omega)]
      have c4 : (0 : ℤ) ≤ ((m : ℤ) - r) * (m - r - 1) := by
        rcases eq_or_lt_of_le ar with h2 | h2
        · rw [← h2]; norm_num
        · exact mul_nonneg (by omega) (by omega)
      nlinarith
  have hZ : ((targetZ r 2 m : ℕ) : ℤ) = ((m : ℤ) + 1) * m + 2 * r * m - r * (r + 1) := by
    have h1 : r * (r + 1) ≤ (m + 1) * m + r * 2 * m := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 * m - r - 1 by omega)
        (show (0 : ℤ) ≤ r by positivity)]
    unfold targetZ
    rw [show (2 : ℕ) - 1 = 1 by rfl, Nat.mul_one, Nat.cast_sub h1]
    push_cast
    ring
  have : ((targetZ r 2 m : ℕ) : ℤ) ≤ (edgeBdry S).card := by
    rw [hZ]
    push_cast at key h
    omega
  exact_mod_cast this

/-- The `ℤ` arithmetic behind the size `2m+2` bound. -/
private lemma arith_two_lines (m k r : ℕ) (hm : 4 ≤ m) (hr : r ≤ m) (hk : 2 ≤ k) :
    ((m : ℤ) + 1) * ((k : ℤ) - 1) * m + r * k * m - r * (r + 1) ≤
      ((2 * m + 2) * (k * m) : ℕ) - 2 * m * (m + 2) := by
  have hk1 : (1 : ℤ) ≤ k := by
    have : (1 : ℕ) ≤ k := by omega
    exact_mod_cast this
  have hrm : (r : ℤ) ≤ m := by exact_mod_cast hr
  have hp1 : (0 : ℤ) ≤ ((m : ℤ) - r) * ((m : ℤ) - r - 1) := by
    rcases eq_or_lt_of_le hrm with h | h
    · rw [← h]
      norm_num
    · nlinarith [mul_nonneg (show (0 : ℤ) ≤ (m : ℤ) - r by linarith)
        (show (0 : ℤ) ≤ (m : ℤ) - r - 1 by linarith)]
  have hp2 : (0 : ℤ) ≤ ((k : ℤ) - 2) * m * (m + 1 - r) :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)
  push_cast
  nlinarith [hp1, hp2]

/-- Size `2m+2` reaches the target for every `r ≤ m`. -/
lemma two_lines_param {m k r : ℕ} (hm : 4 ≤ m) (hr : r ≤ m) (hk : 2 ≤ k)
    (S : Finset (ArrVertex (m + k) k)) (hS : S.card = 2 * m + 2) :
    targetZ r k m ≤ (edgeBdry S).card := by
  have h := Arrangement.EdgeSmall.inner2_two_lines (m := m) (by omega) S hS
  have hdeg := card_edgeBdry_add_inner S
  rw [show m + k - k = m by omega, hS] at hdeg
  change (edgeBdry S).card + Arrangement.EdgeSmall.inner2 S = _ at hdeg
  have h1 : ((edgeBdry S).card : ℤ) + (Arrangement.EdgeSmall.inner2 S : ℤ) =
      ((2 * m + 2) * (k * m) : ℕ) := by exact_mod_cast hdeg
  have h2 : (Arrangement.EdgeSmall.inner2 S : ℤ) ≤ ((2 * m * (m + 2) : ℕ) : ℤ) := by
    exact_mod_cast h
  have hZ : (targetZ r k m : ℤ) =
      ((m : ℤ) + 1) * ((k : ℤ) - 1) * m + r * k * m - r * (r + 1) := by
    unfold targetZ
    have hk1 : 1 ≤ k := by omega
    have hsub : r * (r + 1) ≤ (m + 1) * (k - 1) * m + r * k * m := by
      have huse : r + 1 ≤ k * m := by
        have h2m : 2 * m ≤ k * m := Nat.mul_le_mul_right m hk
        omega
      rw [mul_assoc r k m]
      exact (Nat.mul_le_mul_left r huse).trans (Nat.le_add_left _ _)
    rw [Nat.cast_sub hsub]
    push_cast [Nat.cast_sub hk1]
    ring
  have hmain := arith_two_lines m k r hm hr hk
  have : (targetZ r k m : ℤ) ≤ ((edgeBdry S).card : ℤ) := by
    rw [hZ]
    push_cast at h1 h2 hmain ⊢
    linarith
  exact_mod_cast this

/-- The `ℤ` arithmetic behind the size `2m+3` bound. -/
private lemma arith_2m3 (m k r : ℕ) (hm : 4 ≤ m) (hr : r ≤ m) (hk : 2 ≤ k) :
    ((m : ℤ) + 1) * ((k : ℤ) - 1) * m + r * k * m - r * (r + 1) ≤
      ((2 * m + 3) * (k * m) : ℕ) - (2 * m * m + 4 * m + 4) := by
  have hrm : (r : ℤ) ≤ m := by exact_mod_cast hr
  have hp1 : (0 : ℤ) ≤ ((m : ℤ) - r) * ((m : ℤ) - r - 1) := by
    rcases eq_or_lt_of_le hrm with h | h
    · rw [← h]
      norm_num
    · nlinarith [mul_nonneg (show (0 : ℤ) ≤ (m : ℤ) - r by linarith)
        (show (0 : ℤ) ≤ (m : ℤ) - r - 1 by linarith)]
  have hp2 : (0 : ℤ) ≤ 2 * (m : ℤ) - 4 := by
    have : (4 : ℤ) ≤ m := by exact_mod_cast hm
    linarith
  have hk2 : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have hp3 : (0 : ℤ) ≤ ((k : ℤ) - 2) * m * (m + 2 - r) :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)
  push_cast
  nlinarith [hp1, hp2, hp3]

/-- Size `2m+3` reaches the target for every `r ≤ m`. -/
lemma three_words_param {m k r : ℕ} (hm : 4 ≤ m) (hr : r ≤ m) (hk : 2 ≤ k)
    (S : Finset (ArrVertex (m + k) k)) (hS : S.card = 2 * m + 3) :
    targetZ r k m ≤ (edgeBdry S).card := by
  have h := Arrangement.EdgeSmall.inner2_2m3 (m := m) hm S hS
  have hdeg := card_edgeBdry_add_inner S
  rw [show m + k - k = m by omega, hS] at hdeg
  change (edgeBdry S).card + Arrangement.EdgeSmall.inner2 S = _ at hdeg
  have h1 : ((edgeBdry S).card : ℤ) + (Arrangement.EdgeSmall.inner2 S : ℤ) =
      ((2 * m + 3) * (k * m) : ℕ) := by exact_mod_cast hdeg
  have h2 : (Arrangement.EdgeSmall.inner2 S : ℤ) ≤ (((2 * m * m + 4 * m + 4) : ℕ) : ℤ) := by
    exact_mod_cast h
  have hZ : (targetZ r k m : ℤ) =
      ((m : ℤ) + 1) * ((k : ℤ) - 1) * m + r * k * m - r * (r + 1) := by
    unfold targetZ
    have hk1 : 1 ≤ k := by omega
    have hsub : r * (r + 1) ≤ (m + 1) * (k - 1) * m + r * k * m := by
      have huse : r + 1 ≤ k * m := by
        have h2m : 2 * m ≤ k * m := Nat.mul_le_mul_right m hk
        omega
      rw [mul_assoc r k m]
      exact (Nat.mul_le_mul_left r huse).trans (Nat.le_add_left _ _)
    rw [Nat.cast_sub hsub]
    push_cast [Nat.cast_sub hk1]
    ring

  have hmain := arith_2m3 m k r hm hr hk
  have : (targetZ r k m : ℤ) ≤ ((edgeBdry S).card : ℤ) := by
    rw [hZ]
    push_cast at h1 h2 hmain ⊢
    linarith
  exact_mod_cast this

/-- The value at `h = 2m+1`: two parallel full lines joined by `m` edges. -/
def twoLinesValue (k m : ℕ) : ℕ := 2 * (k - 1) * m ^ 2 + (2 * k - 4) * m

/-- Below `3m` words the linear-slope bound proves the two-lines value. -/
lemma two_lines_value_small {m k : ℕ} (hm : 4 ≤ m) (hk : 3 ≤ k)
    (S : Finset (ArrVertex (m + k) k)) (hR : 2 * m + 2 ≤ S.card)
    (hR2 : S.card ≤ 3 * m - 1) :
    twoLinesValue k m ≤ (edgeBdry S).card := by
  have hs := Arrangement.EdgeSmall.inner2_slope (m := m) hm S hR2
  have hdeg := card_edgeBdry_add_inner S
  rw [show m + k - k = m by omega] at hdeg
  change (edgeBdry S).card + Arrangement.EdgeSmall.inner2 S = _ at hdeg
  have h1 : ((edgeBdry S).card : ℤ) + (Arrangement.EdgeSmall.inner2 S : ℤ) =
      (S.card : ℤ) * (k * m) := by exact_mod_cast hdeg
  have h3 : Arrangement.EdgeSmall.slopeBound m S.card =
      2 * m * m + 4 * m + 3 * m * (S.card - 2 * m - 2) := by
    unfold Arrangement.EdgeSmall.slopeBound
    split
    · exfalso
      omega
    · rfl
  have h4 : (Arrangement.EdgeSmall.inner2 S : ℤ) ≤
      2 * m * m + 4 * m + 3 * m * ((S.card : ℤ) - 2 * m - 2) := by
    have h0 : (Arrangement.EdgeSmall.inner2 S : ℤ) ≤
        ((2 * m * m + 4 * m + 3 * m * (S.card - 2 * m - 2) : ℕ) : ℤ) := by
      rw [← h3]
      exact_mod_cast hs
    have hcast : ((2 * m * m + 4 * m + 3 * m * (S.card - 2 * m - 2) : ℕ) : ℤ) =
        2 * m * m + 4 * m + 3 * m * ((S.card : ℤ) - 2 * m - 2) := by
      have hsub : ((S.card - 2 * m - 2 : ℕ) : ℤ) = (S.card : ℤ) - 2 * m - 2 := by
        rw [show S.card - 2 * m - 2 = S.card - (2 * m + 2) by omega]
        rw [Nat.cast_sub (by omega : 2 * m + 2 ≤ S.card)]
        push_cast
        ring
      push_cast
      rw [hsub]
    rwa [hcast] at h0
  have hR' : (2 * (m : ℤ) + 2) ≤ S.card := by exact_mod_cast hR
  have hk3 : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hmain : ((twoLinesValue k m : ℕ) : ℤ) ≤ (edgeBdry S).card := by
    have hgoal : ((twoLinesValue k m : ℕ) : ℤ) =
        2 * ((k : ℤ) - 1) * m ^ 2 + (2 * (k : ℤ) - 4) * m := by
      unfold twoLinesValue
      have hk1 : 1 ≤ k := by omega
      push_cast [Nat.cast_sub hk1, Nat.cast_sub (by omega : 4 ≤ 2 * k)]
      ring
    rw [hgoal]
    nlinarith [h1, h4, hR', hk3,
      mul_nonneg (by linarith : (0 : ℤ) ≤ (k : ℤ) - 3)
        (by linarith : (0 : ℤ) ≤ (S.card : ℤ) - 2 * m - 2)]
  exact_mod_cast hmain

/-- The `k = 2` case at `h = 2m+1`: in `A(m+2,2)` the value `twoLinesValue 2 m = 2m²`
is reached.  This is the `r = m` instance of `window_two_param`, since
`targetZ m 2 m = 2m²`. -/
lemma two_lines_value_two {m : ℕ} (hm : 4 ≤ m) (S : Finset (ArrVertex (2 + m) 2))
    (hR : 2 * m + 2 ≤ S.card) (hhalf : 2 * S.card ≤ (2 + m) * (m + 1)) :
    twoLinesValue 2 m ≤ (edgeBdry S).card := by
  have h := window_two_param m m hm (by omega) le_rfl S (by omega) hhalf
  have e2 : twoLinesValue 2 m = m * 2 * m := by
    unfold twoLinesValue
    norm_num
    ring
  have e3 : targetZ m 2 m = m * 2 * m := by
    unfold targetZ
    rw [show (m + 1) * (2 - 1) * m = m * (m + 1) by
      norm_num
      ring]
    exact Nat.add_sub_cancel_left _ _
  simpa only [e2, e3] using h

/-- At `k = 2` the two-lines value is `2m²`. -/
lemma twoLinesValue_two (m : ℕ) : twoLinesValue 2 m = 2 * m ^ 2 := by
  unfold twoLinesValue
  norm_num

end Arrangement.EdgeConnectivity
