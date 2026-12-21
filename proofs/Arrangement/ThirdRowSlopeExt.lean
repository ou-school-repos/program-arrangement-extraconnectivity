import Arrangement.ThirdRowSlope
import Arrangement.ThirdRowProfileExt2

/-!
# Shifted slope lemma at the anchors `R = 3m, 3m + 1` (`s ∈ {m - 2, m - 1}`)

The split inequality `F(a) + F(R - a) + 2(R - a) ≤ F(R)` for `4a ≥ 3m + 5` holds for every
`R_s < R ≤ 6m` except at `(m, R, a) = (5, 17, 5)` (checked in `src/check_third_row_slope_ext.cpp`),
where the slice-line bound with cap `a` closes it.
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowSlopeExt

open Finset Arrangement Arrangement.EdgeSmall Arrangement.EdgeConnectivity
  Arrangement.ThirdRowArith Arrangement.ThirdRowWindow Arrangement.ThirdRowProfile
  Arrangement.ThirdRowSlope Arrangement.ThirdRowSpread
open scoped Classical

/-- Base of the slope split, `R = R_s + 1`: `G(u) + G(v) + 2v ≤ G(R_s) + 3m`, `u + v = R_s + 1`. -/
lemma slope_base_ext (m s u v : ℤ) (hm : 4 ≤ m) (hs : m ≤ s + 2) (hsm : s + 1 ≤ m)
    (huv : u + v = 2 * m + 3 + s) (hu : 3 * m + 5 ≤ 4 * u) (hv : 1 ≤ v)
    (hex : ¬(m = 5 ∧ s = 4 ∧ u = 5)) :
    GZ m u + GZ m v + 2 * v ≤ GZ m (2 * m + 2 + s) + 3 * m := by
  have hT := GZ_p3 m (2 * m + 2 + s) (by omega)
  rw [hT]
  rcases le_or_gt u (m + 1) with h1 | h1
  · rw [GZ_p1 m u (by omega) h1]
    rcases le_or_gt v (2 * m + 1) with h2 | h2
    · rw [GZ_p2 m v (by omega) h2]
      obtain rfl : v = 2 * m + 3 + s - u := by omega
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ 4 * u - 3 * m - 5 by omega) (show (0 : ℤ) ≤ m + 1 - u by omega),
        mul_nonneg (show (0 : ℤ) ≤ u - s - 2 by omega) (show (0 : ℤ) ≤ m + 1 - u by omega),
        mul_nonneg (show (0 : ℤ) ≤ m - s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
        mul_nonneg (show (0 : ℤ) ≤ s + 2 - m by omega) (show (0 : ℤ) ≤ m - 4 by omega)]
    · rw [GZ_p3 m v (by omega)]
      obtain rfl : v = 2 * m + 3 + s - u := by omega
      have hm6 : 6 ≤ m := by omega
      have hq : (0 : ℤ) ≤ (4 * u - 3 * m - 5) * (s + 1 - u) :=
        mul_nonneg (by omega) (by omega)
      rcases (by omega : s = m - 1 ∨ s = m - 2) with rfl | rfl
      · nlinarith [mul_nonneg (show (0 : ℤ) ≤ m - u by omega) (show (0 : ℤ) ≤ m - 6 by omega)]
      · nlinarith [mul_nonneg (show (0 : ℤ) ≤ m - 1 - u by omega) (show (0 : ℤ) ≤ m - 6 by omega)]
  · rcases le_or_gt u (2 * m + 1) with h2 | h2
    · rw [GZ_p2 m u (by omega) h2]
      rcases le_or_gt v (m + 1) with h3 | h3
      · rw [GZ_p1 m v (by omega) h3]
        obtain rfl : v = 2 * m + 3 + s - u := by omega
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ u - m - 2 by omega) (show (0 : ℤ) ≤ 2 * m + 1 - u by omega),
          mul_nonneg (show (0 : ℤ) ≤ m - s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
          mul_nonneg (show (0 : ℤ) ≤ s + 2 - m by omega) (show (0 : ℤ) ≤ m - 4 by omega),
          mul_nonneg (show (0 : ℤ) ≤ u - m - 2 by omega) (show (0 : ℤ) ≤ m - s - 1 by omega)]
      · rw [GZ_p2 m v (by omega) (by omega)]
        obtain rfl : v = 2 * m + 3 + s - u := by omega
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ u - m - 2 by omega) (show (0 : ℤ) ≤ m + 1 + s - u by omega),
          mul_nonneg (show (0 : ℤ) ≤ m - s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
          mul_nonneg (show (0 : ℤ) ≤ s + 2 - m by omega) (show (0 : ℤ) ≤ m - 4 by omega)]
    · rw [GZ_p3 m u (by omega), GZ_p1 m v (by omega) (by omega)]
      obtain rfl : v = 2 * m + 3 + s - u := by omega
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ u - 2 * m - 2 by omega) (show (0 : ℤ) ≤ 2 * m + 2 + s - u by omega),
        mul_nonneg (show (0 : ℤ) ≤ m - s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
        mul_nonneg (show (0 : ℤ) ≤ s + 2 - m by omega) (show (0 : ℤ) ≤ m - 4 by omega)]


/-- One step of `GZ` below `R_s` rises by at most `2m`. -/
lemma GZ_step_ext (m s x : ℤ) (hm : 4 ≤ m) (hs : s + 1 ≤ m) (h0 : 0 ≤ x) (h : x < 2 * m + 2 + s) :
    GZ m (x + 1) - GZ m x ≤ 2 * m := by
  rcases le_or_gt (x + 1) (m + 1) with h1 | h1
  · rw [GZ_p1 m (x + 1) (by omega) h1, GZ_p1 m x (by omega) (by omega)]; nlinarith
  rcases le_or_gt (x + 1) (2 * m + 1) with h2 | h2
  · rw [GZ_p2 m (x + 1) (by omega) h2]
    rcases le_or_gt x (m + 1) with h3 | h3
    · rw [GZ_p1 m x (by omega) h3]
      have : x = m + 1 := by omega
      subst this; nlinarith
    · rw [GZ_p2 m x (by omega) (by omega)]; nlinarith
  · by_cases h4 : x = 2 * m + 1
    · subst h4
      rw [GZ_p3 m (2 * m + 1 + 1) (by omega), GZ_p2 m (2 * m + 1) (by omega) (by omega)]
      nlinarith
    · rw [GZ_p3 m (x + 1) (by omega), GZ_p3 m x (by omega)]
      nlinarith

lemma GZ_mono_step_ext (m s x y : ℤ) (hm : 4 ≤ m) (hs : s + 1 ≤ m) (h0 : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 2 * m + 2 + s) : GZ m y - GZ m x ≤ 2 * m * (y - x) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, y = x + n := ⟨(y - x).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := GZ_step_ext m s (x + n) hm hs (by omega) (by push_cast at hy; omega)
    have h2 := ih (by omega) (by push_cast at hy ⊢; omega)
    push_cast
    rw [← add_assoc]
    nlinarith

lemma G_small_b_ext (m s b : ℤ) (hm : 4 ≤ m) (hb : 1 ≤ b) (hb2 : b ≤ 2 * m + 2 + s)
    (hsm : s + 1 ≤ m) : GZ m b + 2 * b ≤ 3 * m * b := by
  by_cases h3 : b ≤ 3 * m - 1
  · by_cases h1 : b = 1
    · subst h1; rw [GZ_p1 m 1 (by omega) (by omega)]; nlinarith
    · have := GZ_le_loss m b hm (by omega) h3
      split_ifs at this <;> nlinarith
  · rw [GZ_p3 m b (by omega)]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ 3 * m - b + 3 * m by omega) (show (0 : ℤ) ≤ m - 4 by omega)]


/-- Split inequality `F(a) + F(b) + 2b ≤ F(R)` for `4a ≥ 3m+5`. -/
lemma slope_split_ext (m s R a : ℤ) (hm : 4 ≤ m) (hs : m ≤ s + 2) (hsm : s + 1 ≤ m)
    (hR1 : 2 * m + 2 + s < R) (hR2 : R ≤ 6 * m) (ha : 3 * m + 5 ≤ 4 * a) (haR : a < R) (hex : ¬(m = 5 ∧ s = 4 ∧ R = 17 ∧ a = 5)) :
    FZ m s a + FZ m s (R - a) + 2 * (R - a) ≤ FZ m s R := by
  have hT := GZ_p3 m (2 * m + 2 + s) (by omega)
  rw [FZ_gt m s R hR1]
  by_cases hA : 2 * m + 2 + s < a
  · rw [FZ_gt m s a hA]
    by_cases hB : 2 * m + 2 + s < R - a
    · rw [FZ_gt m s _ hB, hT]
      nlinarith
    · rw [FZ_le m s _ (by omega)]
      have := G_small_b_ext m s (R - a) hm (by omega) (by omega) hsm
      nlinarith
  · rw [FZ_le m s a (by omega)]
    by_cases hB : 2 * m + 2 + s < R - a
    · rw [FZ_gt m s _ hB]
      have := G_big_a m a hm ha (by omega) (R - a) (by omega)
      nlinarith
    · rw [FZ_le m s _ (by omega)]
      by_cases hx : m = 5 ∧ s = 4 ∧ a = 5
      · obtain ⟨rfl, rfl, rfl⟩ := hx
        have hR17 : R ≠ 17 := fun h => hex ⟨rfl, rfl, h, rfl⟩
        have : 18 ≤ R := by omega
        have : R ≤ 21 := by omega
        interval_cases R <;> norm_num [GZ] 
      · have hb' := slope_base_ext m s a (2 * m + 3 + s - a) hm hs hsm (by ring) ha (by omega)
          (fun h => hx h)
        have hstep := GZ_mono_step_ext m s (2 * m + 3 + s - a) (R - a) hm hsm (by omega) (by omega)
          (by omega)
        nlinarith


/-- The profile bound for every size up to `3m + 1`. -/
theorem le_GZ_upto1 (m k : ℕ) (hm : 4 ≤ m) (R : ℕ) (hR : R ≤ 3 * m + 1)
    (S : Finset (ArrVertex (m + (k + 2)) (k + 2))) (hS : S.card = R) :
    (inner2 S : ℤ) ≤ GZ m R := by
  by_cases h : R = 3 * m + 1
  · exact ThirdRowProfileExt2.inner2_le_GZ_3m1 m k hm R h S hS
  · exact ThirdRowProfileExt2.le_GZ_upto m k hm R (by omega) S hS

/-- **Shifted slope lemma.**  Up to `6m` words, `2e(S) ≤ F_s(|S|)`. -/
theorem inner2_le_FZ_ext (m s k : ℕ) (hm : 4 ≤ m) (hs : m ≤ s + 2) (hsm : s + 1 ≤ m) :
    ∀ R : ℕ, R ≤ 6 * m → ∀ S : Finset (ArrVertex (m + (k + 2)) (k + 2)), S.card = R →
      (inner2 S : ℤ) ≤ FZ m s R := by
  intro R
  induction R using Nat.strong_induction_on with
  | _ R ih =>
  intro hR S hSR
  by_cases hsmall : (R : ℤ) ≤ 2 * m + 2 + s
  · rw [FZ_le m s R hsmall]
    exact le_GZ_upto1 m k hm R (by omega) S hSR
  push Not at hsmall
  have hRm : m + 2 ≤ S.card := by omega
  by_cases hlow : ∃ v ∈ S, 2 * (nbrs v ∩ S).card ≤ 3 * m
  · obtain ⟨v, hv, hdeg⟩ := hlow
    have h1 := ThirdRowSlope.inner2_erase S v hv
    have hc : (S \ {v}).card = R - 1 := by rw [Finset.card_sdiff_of_subset (by simpa using hv)]; simp [hSR]
    have h2 := ih (R - 1) (by omega) (by omega) (S \ {v}) hc
    have h3 := FZ_succ m s ((R - 1 : ℕ) : ℤ) (by push_cast [Nat.cast_sub (show 1 ≤ R by omega)]; omega)
    have e : (((R - 1 : ℕ) : ℤ) + 1) = R := by push_cast [Nat.cast_sub (show 1 ≤ R by omega)]; ring
    rw [e] at h3
    have h1z : (inner2 S : ℤ) = inner2 (S \ {v}) + 2 * ((nbrs v ∩ S).card : ℤ) := by
      exact_mod_cast h1
    have : (2 * (nbrs v ∩ S).card : ℤ) ≤ 3 * m := by exact_mod_cast hdeg
    linarith
  push Not at hlow
  obtain ⟨p0, s0, hout, hmaxA⟩ := exists_largest_slice m k S hRm
  set A := S.filter (fun w => w.1 p0 = s0) with hAdef
  obtain ⟨hsplit, hc1⟩ := split_slice S A p0 s0 hAdef
  have hAS : A ⊆ S := Finset.filter_subset _ _
  have hAlt : A.card < R := by
    obtain ⟨v, hv, hvs⟩ := hout
    have hvA : v ∉ A := fun h => hvs (Finset.mem_filter.mp h).2
    have : v ∈ S \ A := Finset.mem_sdiff.mpr ⟨hv, hvA⟩
    have := Finset.card_pos.mpr ⟨v, this⟩
    rw [Finset.card_sdiff_of_subset hAS] at this
    omega
  have hdeg : ∀ u ∈ S, (nbrs u ∩ S).card ≤ 2 * A.card - 2 :=
    deg_le_slices S hRm A.card (fun p s' h => hmaxA p s' h)
  have hbig : 3 * m + 5 ≤ 4 * A.card := by
    obtain ⟨w, hw⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have := hdeg w hw
    have := hlow w hw
    omega
  have hBc : (S \ A).card = R - A.card := by rw [Finset.card_sdiff_of_subset hAS, hSR]
  have ihA := ih A.card hAlt (by omega) A rfl
  have ihB := ih (S \ A).card (by omega) (by omega) (S \ A) rfl
  have hZle : ∑ v ∈ S \ A, (nbrs v ∩ A).card ≤ (S \ A).card := by
    have := Finset.sum_le_card_nsmul (S \ A) (fun v => (nbrs v ∩ A).card) 1 hc1
    simpa using this
  have hsplitZ : (inner2 S : ℤ) = inner2 A + inner2 (S \ A) +
      2 * ((∑ v ∈ S \ A, (nbrs v ∩ A).card : ℕ) : ℤ) := by exact_mod_cast hsplit
  have hZz : ((∑ v ∈ S \ A, (nbrs v ∩ A).card : ℕ) : ℤ) ≤ ((S \ A).card : ℤ) := by
    exact_mod_cast hZle
  have hcast : (((S \ A).card : ℕ) : ℤ) = (R : ℤ) - A.card := by
    rw [hBc]; push_cast [Nat.cast_sub (show A.card ≤ R by omega)]; ring
  rw [hcast] at ihB hZz
  by_cases hexc : m = 5 ∧ s = 4 ∧ R = 17 ∧ A.card = 5
  · obtain ⟨hm5, hs4, hR17, hA5⟩ := hexc
    obtain ⟨p, q, hpq, hpnc, hqnc⟩ := two_nonconst S hRm
    have hcap : ∀ r : Fin (k + 2), (∃ x ∈ S, ∃ y ∈ S, x.1 r ≠ y.1 r) →
        ∀ s' : Fin (m + (k + 2)), (S.filter fun w => w.1 r = s').card ≤ 5 := by
      intro r ⟨x, hx, y, hy, hxy⟩ s'
      refine (hmaxA r s' ?_).trans_eq hA5
      apply Finset.card_lt_card
      refine Finset.filter_ssubset.mpr ?_
      by_cases hx' : x.1 r = s'
      · exact ⟨y, hy, fun h => hxy (hx'.trans h.symm)⟩
      · exact ⟨x, hx, hx'⟩
    have hz := inner2_le_slice_line S 5 p q hpq (hcap p hpnc) (hcap q hqnc)
    rw [hSR, hR17] at hz
    have : (inner2 S : ℤ) ≤ 108 := by omega
    have hm5z : (m : ℤ) = 5 := by exact_mod_cast hm5
    have hs4z : (s : ℤ) = 4 := by exact_mod_cast hs4
    have hF : FZ (m : ℤ) (s : ℤ) ((17 : ℕ) : ℤ) = 113 := by rw [hm5z, hs4z]; norm_num [FZ, GZ]
    rw [hR17, hF]
    linarith
  have hsl := slope_split_ext m s R A.card (by exact_mod_cast hm) (by exact_mod_cast hs)
    (by exact_mod_cast hsm) hsmall (by exact_mod_cast hR) (by exact_mod_cast hbig)
    (by exact_mod_cast hAlt) (fun ⟨h1, h2, h3, h4⟩ => hexc ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩)
  linarith

/-- **Boundary between the window and `6m`.**  For `K = k + 3 ≥ 3` and `R_s ≤ |S| ≤ 6m`,
`|∂S| ≥ W_s(K) + (K-3) m (|S| - R_s) ≥ W_s(K)`. -/
theorem bdry_ge_W_slope_ext (m s k : ℕ) (hm : 4 ≤ m) (hs : m ≤ s + 2) (hsm : s + 1 ≤ m)
    (S : Finset (ArrVertex (m + (k + 1 + 2)) (k + 1 + 2)))
    (hlo : 2 * m + 2 + s ≤ S.card) (hhi : S.card ≤ 6 * m) :
    W m s (k + 3) + ((k : ℤ) * m) * (S.card - (2 * m + 2 + s)) ≤ ((edgeBdry S).card : ℤ) := by
  have h1 := card_edgeBdry_add_inner S
  rw [Nat.add_sub_cancel] at h1
  have h1n : (edgeBdry S).card + inner2 S = S.card * ((k + 1 + 2) * m) := h1
  have h2 := inner2_le_FZ_ext m s (k + 1) hm hs hsm S.card hhi S rfl
  have h1z : ((edgeBdry S).card : ℤ) + inner2 S = S.card * ((k + 1 + 2) * m) := by
    exact_mod_cast h1n
  have hT := GZ_p3 m (2 * m + 2 + s) (by omega)
  have hF : FZ m s S.card = 2 * m ^ 2 + 4 * m + s ^ 2 + 3 * s +
      3 * m * ((S.card : ℤ) - (2 * m + 2 + s)) := by
    by_cases h : (S.card : ℤ) ≤ 2 * m + 2 + s
    · have : (S.card : ℤ) = 2 * m + 2 + s := by omega
      rw [FZ_le m s _ h, this, hT]; ring
    · rw [FZ_gt m s _ (by omega), hT]; ring
  rw [hF] at h2
  unfold W
  push_cast at h1z ⊢
  nlinarith


end Arrangement.ThirdRowSlopeExt
