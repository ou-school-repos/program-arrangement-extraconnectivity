import Arrangement.EdgeProfile2m3

/-!
# A linear-slope edge bound from `2m+2` to `3m-1` words

For `m ≥ 4` and `2m+3 ≤ |S| ≤ 3m-1`, twice the number of edges inside `S` is at
most `2m² + 4m + 3m(|S| - 2m - 2)`.  The bound is far from sharp, but its slope
`3m` is exactly what the deletion step costs, and it is independent of `k`.

Either some word has degree at most `3m/2` and is deleted, or every degree is
larger and the largest proper slice has at least `(3m+5)/4` words; splitting it
off leaves five polynomial inequalities.
-/

set_option autoImplicit false

namespace Arrangement.EdgeSmall

open Finset Arrangement.EdgeConnectivity
open scoped Classical

noncomputable section

variable {k : ℕ}

/-- The bound: the exact profile up to `2m+1`, then the line of slope `3m`. -/
def slopeBound (m x : ℕ) : ℕ :=
  if x ≤ 2 * m + 1 then profile m x else 2 * m * m + 4 * m + 3 * m * (x - 2 * m - 2)

lemma sb_low {m x : ℕ} (h : x ≤ m + 1) : (slopeBound m x : ℤ) = x * (x - 1) := by
  unfold slopeBound profile
  rw [ite_eq_left (by omega), ite_eq_left h]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [Nat.cast_mul, Nat.cast_sub hx]
    simp

lemma sb_mid {m x : ℕ} (h1 : m + 1 ≤ x) (h2 : x ≤ 2 * m + 1) :
    (slopeBound m x : ℤ) = (m + 1) * m + (x - m) * (x - m - 1) := by
  unfold slopeBound
  rw [ite_eq_left h2, profile_top h1]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [show m + 1 + t - m = t + 1 by omega, show t + 1 - 1 = t by omega]
  push_cast
  ring

lemma sb_high {m x : ℕ} (h : 2 * m + 2 ≤ x) :
    (slopeBound m x : ℤ) = 2 * m * m + 4 * m + 3 * m * (x - 2 * m - 2) := by
  unfold slopeBound
  rw [ite_eq_right (by omega)]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 2 * m + 2 + t - 2 * m - 2 = t by omega]
  push_cast
  ring

/-- The five regimes of the split step. -/
lemma slope_split_arith {m a b : ℕ} (hm : 4 ≤ m) (h4 : 3 * m + 5 ≤ 4 * a) (hb : 1 ≤ b)
    (hR1 : 2 * m + 3 ≤ a + b) (hR2 : a + b ≤ 3 * m) :
    slopeBound m a + slopeBound m b + 2 * b ≤ slopeBound m (a + b) := by
  have hR : (slopeBound m (a + b) : ℤ) =
      2 * m * m + 4 * m + 3 * m * ((a : ℤ) + b - 2 * m - 2) := by
    have := sb_high (m := m) (x := a + b) (by omega)
    push_cast at this
    exact this
  have hm' : (4 : ℤ) ≤ m := by exact_mod_cast hm
  have h4' : 3 * (m : ℤ) + 5 ≤ 4 * a := by exact_mod_cast h4
  have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hR1' : 2 * (m : ℤ) + 3 ≤ a + b := by exact_mod_cast hR1
  have hR2' : (a : ℤ) + b ≤ 3 * m := by exact_mod_cast hR2
  zify
  rw [hR]
  rcases Nat.lt_or_ge (m + 1) a with ha | ha
  · rcases Nat.lt_or_ge (2 * m + 1) a with ha2 | ha2
    · -- a ≥ 2m+2, so b ≤ m-3
      have hb1 : b ≤ m + 1 := by omega
      have e1 := sb_high (m := m) (x := a) (by omega)
      have e2 := sb_low (m := m) (x := b) hb1
      rw [e1, e2]
      have hb1' : (b : ℤ) ≤ m + 1 := by exact_mod_cast hb1
      nlinarith [mul_nonneg (sub_nonneg.2 hR1') (sub_nonneg.2 hR2'),
        mul_nonneg (sub_nonneg.2 hb') (sub_nonneg.2 hb1')]
    · have ha1' : (m : ℤ) + 2 ≤ a := by exact_mod_cast ha
      have ha3' : (a : ℤ) ≤ 2 * m + 1 := by exact_mod_cast ha2
      have e1 := sb_mid (m := m) (x := a) (by omega) ha2
      rw [e1]
      rcases Nat.lt_or_ge (m + 1) b with hbb | hbb
      · have hb3 : b ≤ 2 * m + 1 := by omega
        have e2 := sb_mid (m := m) (x := b) (by omega) hb3
        rw [e2]
        have hb2' : (m : ℤ) + 2 ≤ b := by exact_mod_cast hbb
        have hb3' : (b : ℤ) ≤ 2 * m + 1 := by exact_mod_cast hb3
        nlinarith [mul_nonneg (sub_nonneg.2 ha1') (sub_nonneg.2 hb2'),
          mul_nonneg (sub_nonneg.2 hR1') (sub_nonneg.2 hR2'),
          mul_nonneg (sub_nonneg.2 ha3') (sub_nonneg.2 hb3')]
      · have e2 := sb_low (m := m) (x := b) hbb
        rw [e2]
        have hb1' : (b : ℤ) ≤ m + 1 := by exact_mod_cast hbb
        nlinarith [mul_nonneg (sub_nonneg.2 ha3') (sub_nonneg.2 hb1'),
          mul_nonneg (sub_nonneg.2 ha1') (sub_nonneg.2 hb'),
          mul_nonneg (sub_nonneg.2 hR1') (sub_nonneg.2 hR2')]
  · -- a ≤ m+1
    have e1 := sb_low (m := m) (x := a) ha
    rw [e1]
    have ha' : (a : ℤ) ≤ m + 1 := by exact_mod_cast ha
    rcases Nat.lt_or_ge (2 * m + 1) b with hb3 | hb3
    · have e2 := sb_high (m := m) (x := b) (by omega)
      rw [e2]
      nlinarith [mul_nonneg (sub_nonneg.2 h4') (sub_nonneg.2 ha'),
        mul_nonneg (sub_nonneg.2 hR1') (sub_nonneg.2 hR2')]
    · have hbb : m + 2 ≤ b := by omega
      have e2 := sb_mid (m := m) (x := b) (by omega) hb3
      rw [e2]
      have hb3' : (b : ℤ) ≤ 2 * m + 1 := by exact_mod_cast hb3
      nlinarith [mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb3'),
        mul_nonneg (sub_nonneg.2 h4') (sub_nonneg.2 ha'),
        mul_nonneg (sub_nonneg.2 hR1') (sub_nonneg.2 hR2')]

/-- **Linear-slope edge bound**, through `3m` words. -/
theorem inner2_slope_3m {m : ℕ} (hm : 4 ≤ m) (S : Finset (ArrVertex (m + k) k))
    (hS : S.card ≤ 3 * m) : inner2 S ≤ slopeBound m S.card := by
  induction hR : S.card using Nat.strong_induction_on generalizing S with
  | _ R ih =>
    rcases Nat.lt_or_ge (2 * m + 1) R with h1 | h1
    swap
    · have := inner2_le_profile (m := m) S (by omega)
      unfold slopeBound
      rw [ite_eq_left h1]
      rw [hR] at this
      exact this
    rcases Nat.lt_or_ge (2 * m + 2) R with h2 | h2
    swap
    · have hR2 : R = 2 * m + 2 := by omega
      have := inner2_two_lines (m := m) (by omega) S (by omega)
      unfold slopeBound
      rw [ite_eq_right (by omega), hR2]
      have e : 2 * m * m + 4 * m + 3 * m * (2 * m + 2 - 2 * m - 2) = 2 * m * (m + 2) := by
        rw [show 2 * m + 2 - 2 * m - 2 = 0 by omega]
        ring
      omega
    -- R ≥ 2m+3
    by_cases hC : ∃ u ∈ S, 2 * (nbrs u ∩ S).card ≤ 3 * m
    · obtain ⟨u, hu, hdeg⟩ := hC
      have hcard := card_erase_of_mem hu
      have := ih (R - 1) (by omega) (S.erase u) (by omega) (by omega)
      have h3 := inner2_erase S u hu
      have hfb : slopeBound m (R - 1) + 3 * m ≤ slopeBound m R := by
        have e1 : slopeBound m R = 2 * m * m + 4 * m + 3 * m * (R - 2 * m - 2) := by
          unfold slopeBound; rw [ite_eq_right (by omega)]
        have e2 : slopeBound m (R - 1) = 2 * m * m + 4 * m + 3 * m * (R - 1 - 2 * m - 2) := by
          unfold slopeBound; rw [ite_eq_right (by omega)]
        rw [e1, e2]
        obtain ⟨t, ht⟩ : ∃ t, R = 2 * m + 3 + t := ⟨R - (2 * m + 3), by omega⟩
        rw [ht, show 2 * m + 3 + t - 1 - 2 * m - 2 = t by omega,
          show 2 * m + 3 + t - 2 * m - 2 = t + 1 by omega]
        ring_nf
        omega
      omega
    · push Not at hC
      obtain ⟨p, s, hlt, hmax⟩ := exists_max_slice S (by omega)
      set A := S.filter (fun v => v.1 p = s) with hA
      have hAS : A ⊆ S := filter_subset _ _
      have hsum := card_sdiff_add_card_eq_card hAS
      have hsplit := inner2_slice_split S p s
      rw [← hA] at hsplit
      obtain ⟨u, hu⟩ : S.Nonempty := card_pos.mp (by omega)
      have hd := deg_le_slices S (by omega) A.card hmax u hu
      have hu3 := hC u hu
      have h4 : 3 * m + 5 ≤ 4 * A.card := by omega
      have hA1 := ih A.card (by omega) A (by omega) rfl
      have hB1 := ih (S \ A).card (by omega) (S \ A) (by omega) rfl
      have hb1 : 1 ≤ (S \ A).card := by omega
      have hz := slope_split_arith (m := m) (a := A.card) (b := (S \ A).card) hm h4 hb1
        (by omega) (by omega)
      rw [show A.card + (S \ A).card = R by omega] at hz
      omega

/-- The bound through `3m - 1` words. -/
theorem inner2_slope {m : ℕ} (hm : 4 ≤ m) (S : Finset (ArrVertex (m + k) k))
    (hS : S.card ≤ 3 * m - 1) : inner2 S ≤ slopeBound m S.card :=
  inner2_slope_3m hm S (by omega)

end

end Arrangement.EdgeSmall
