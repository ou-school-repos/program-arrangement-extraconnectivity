import Arrangement.ThirdRowWindow
import Arrangement.EdgeProfile2m3

/-!
# Shifted slope lemma: arithmetic

`FZ m s x = GZ m x` for `x ≤ R_s = 2m+2+s`, and `GZ m R_s + 3m (x - R_s)` beyond.
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowSlope

open Finset Arrangement Arrangement.EdgeSmall Arrangement.EdgeConnectivity
  Arrangement.ThirdRowArith Arrangement.ThirdRowWindow Arrangement.ThirdRowProfile
open scoped Classical

/-- The shifted-slope profile anchored at `R_s = 2m + 2 + s`. -/
def FZ (m s x : ℤ) : ℤ :=
  if x ≤ 2 * m + 2 + s then GZ m x else GZ m (2 * m + 2 + s) + 3 * m * (x - (2 * m + 2 + s))

lemma GZ_p1 (m x : ℤ) (hm : 0 ≤ m) (h : x ≤ m + 1) : GZ m x = x * (x - 1) := by
  unfold GZ; split_ifs <;> first | rfl | (exfalso; omega)

lemma GZ_p2 (m x : ℤ) (h1 : m + 1 ≤ x) (h2 : x ≤ 2 * m + 1) :
    GZ m x = (m + 1) * m + (x - m) * (x - m - 1) := by
  unfold GZ
  by_cases h : x ≤ m + 1
  · have : x = m + 1 := by omega
    subst this
    split_ifs
    ring
  · split_ifs
    rfl

lemma GZ_p3 (m x : ℤ) (h : 2 * m + 2 ≤ x) :
    GZ m x = 2 * m ^ 2 + 4 * m + (x - 2 * m - 2) ^ 2 + 3 * (x - 2 * m - 2) := by
  unfold GZ; split_ifs <;> first | rfl | (exfalso; omega)

/-- Base of the slope split, `R = R_s + 1`: `G(u) + G(v) + 2v ≤ G(R_s) + 3m`, `u + v = R_s + 1`. -/
lemma slope_base (m s u v : ℤ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m)
    (huv : u + v = 2 * m + 3 + s) (hu : 3 * m + 5 ≤ 4 * u) (hv : 1 ≤ v) :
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
        mul_nonneg (show (0 : ℤ) ≤ m - s - 3 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
        mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega)]
    · rw [GZ_p3 m v (by omega)]
      obtain rfl : v = 2 * m + 3 + s - u := by omega
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ 4 * u - 3 * m - 5 by omega) (show (0 : ℤ) ≤ s + 1 - u by omega),
        mul_nonneg (show (0 : ℤ) ≤ m - s - 3 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
        mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
        mul_nonneg (show (0 : ℤ) ≤ s + 1 - u by omega) (show (0 : ℤ) ≤ m - s - 3 by omega)]
  · rcases le_or_gt u (2 * m + 1) with h2 | h2
    · rw [GZ_p2 m u (by omega) h2]
      rcases le_or_gt v (m + 1) with h3 | h3
      · rw [GZ_p1 m v (by omega) h3]
        obtain rfl : v = 2 * m + 3 + s - u := by omega
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ u - m - 2 by omega) (show (0 : ℤ) ≤ 2 * m + 1 - u by omega),
          mul_nonneg (show (0 : ℤ) ≤ m - s - 3 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
          mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
          mul_nonneg (show (0 : ℤ) ≤ u - m - 2 by omega) (show (0 : ℤ) ≤ m - s - 3 by omega)]
      · rw [GZ_p2 m v (by omega) (by omega)]
        obtain rfl : v = 2 * m + 3 + s - u := by omega
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ u - m - 2 by omega) (show (0 : ℤ) ≤ m + 1 + s - u by omega),
          mul_nonneg (show (0 : ℤ) ≤ m - s - 3 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
          mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega)]
    · rw [GZ_p3 m u (by omega), GZ_p1 m v (by omega) (by omega)]
      obtain rfl : v = 2 * m + 3 + s - u := by omega
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ u - 2 * m - 2 by omega) (show (0 : ℤ) ≤ 2 * m + 2 + s - u by omega),
        mul_nonneg (show (0 : ℤ) ≤ m - s - 3 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
        mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega)]

lemma FZ_le (m s x : ℤ) (h : x ≤ 2 * m + 2 + s) : FZ m s x = GZ m x := by
  unfold FZ; simp [h]

lemma FZ_gt (m s x : ℤ) (h : 2 * m + 2 + s < x) :
    FZ m s x = GZ m (2 * m + 2 + s) + 3 * m * (x - (2 * m + 2 + s)) := by
  unfold FZ; simp [not_le.mpr h]

/-- One step of `GZ` below `R_s` rises by at most `2m`. -/
lemma GZ_step (m s x : ℤ) (hm : 4 ≤ m) (hs : s + 3 ≤ m) (h0 : 0 ≤ x) (h : x < 2 * m + 2 + s) :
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

lemma GZ_mono_step (m s x y : ℤ) (hm : 4 ≤ m) (hs : s + 3 ≤ m) (h0 : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 2 * m + 2 + s) : GZ m y - GZ m x ≤ 2 * m * (y - x) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, y = x + n := ⟨(y - x).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := GZ_step m s (x + n) hm hs (by omega) (by push_cast at hy; omega)
    have h2 := ih (by omega) (by push_cast at hy ⊢; omega)
    push_cast
    rw [← add_assoc]
    nlinarith

lemma G_small_b (m s b : ℤ) (hm : 4 ≤ m) (hb : 1 ≤ b) (hb2 : b ≤ 2 * m + 2 + s) (hsm : s + 3 ≤ m) :
    GZ m b + 2 * b ≤ 3 * m * b := by
  by_cases h1 : b = 1
  · subst h1; rw [GZ_p1 m 1 (by omega) (by omega)]; nlinarith
  · have := GZ_le_loss m b hm (by omega) (by omega)
    split_ifs at this <;> nlinarith

lemma G_big_a (m a : ℤ) (hm : 4 ≤ m) (ha : 3 * m + 5 ≤ 4 * a) (ha2 : a ≤ 3 * m - 1) (b : ℤ)
    (hb : b ≤ 6 * m - a) :
    GZ m a + 2 * b ≤ 3 * m * a := by
  rcases le_or_gt a (m + 1) with h1 | h1
  · rw [GZ_p1 m a (by omega) h1]
    by_cases h4 : m = 4
    · subst h4
      have : a = 5 := by omega
      subst this
      omega
    · have h5 : 5 ≤ m := by omega
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ 4 * a - 3 * m - 5 by omega)
        (show (0 : ℤ) ≤ m + 1 - a by omega),
        mul_nonneg (show (0 : ℤ) ≤ m - 5 by omega) (show (0 : ℤ) ≤ 4 * a - 3 * m - 5 by omega),
        mul_nonneg (show (0 : ℤ) ≤ m - 5 by omega) (show (0 : ℤ) ≤ m + 1 - a by omega),
        mul_nonneg (show (0 : ℤ) ≤ m - 5 by omega) (show (0 : ℤ) ≤ m - 5 by omega)]
  · have := GZ_le_loss m a hm (by omega) ha2
    split_ifs at this
    · nlinarith
    · nlinarith

/-- Split inequality `F(a) + F(b) + 2b ≤ F(R)` for `4a ≥ 3m+5`. -/
lemma slope_split (m s R a : ℤ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m)
    (hR1 : 2 * m + 2 + s < R) (hR2 : R ≤ 6 * m) (ha : 3 * m + 5 ≤ 4 * a) (haR : a < R) :
    FZ m s a + FZ m s (R - a) + 2 * (R - a) ≤ FZ m s R := by
  have hT := GZ_p3 m (2 * m + 2 + s) (by omega)
  rw [FZ_gt m s R hR1]
  by_cases hA : 2 * m + 2 + s < a
  · rw [FZ_gt m s a hA]
    by_cases hB : 2 * m + 2 + s < R - a
    · rw [FZ_gt m s _ hB, hT]
      nlinarith
    · rw [FZ_le m s _ (by omega)]
      have := G_small_b m s (R - a) hm (by omega) (by omega) hsm
      nlinarith
  · rw [FZ_le m s a (by omega)]
    by_cases hB : 2 * m + 2 + s < R - a
    · rw [FZ_gt m s _ hB]
      have := G_big_a m a hm ha (by omega) (R - a) (by omega)
      nlinarith
    · rw [FZ_le m s _ (by omega)]
      have hb' := slope_base m s a (2 * m + 3 + s - a) hm hs hsm (by ring) ha (by omega)
      have hstep := GZ_mono_step m s (2 * m + 3 + s - a) (R - a) hm hsm (by omega) (by omega)
        (by omega)
      nlinarith

lemma FZ_succ (m s x : ℤ) (h : 2 * m + 2 + s ≤ x) : FZ m s (x + 1) = FZ m s x + 3 * m := by
  rw [FZ_gt m s (x + 1) (by omega)]
  by_cases hx : x = 2 * m + 2 + s
  · subst hx; rw [FZ_le m s _ le_rfl]; ring
  · rw [FZ_gt m s x (by omega)]; ring

/-- A largest proper slice of a set of more than `m + 1` words. -/
lemma exists_largest_slice (m k : ℕ) (S : Finset (ArrVertex (m + (k + 2)) (k + 2)))
    (hS : m + 2 ≤ S.card) :
    ∃ (p : Fin (k + 2)) (s : Fin (m + (k + 2))),
      (∃ v ∈ S, v.1 p ≠ s) ∧
      ∀ (p' : Fin (k + 2)) (s' : Fin (m + (k + 2))),
        (S.filter fun w => w.1 p' = s').card < S.card →
          (S.filter fun w => w.1 p' = s').card ≤ (S.filter fun w => w.1 p = s).card := by
  obtain ⟨p, q, hpq, hpnc, hqnc⟩ := two_nonconst S hS
  let NC : Fin (k + 2) → Prop := fun r => ∃ x ∈ S, ∃ y ∈ S, x.1 r ≠ y.1 r
  let f : Fin (k + 2) × Fin (m + (k + 2)) → ℕ := fun x => (S.filter fun v => v.1 x.1 = x.2).card
  obtain ⟨w, hw⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  let Fs : Finset (Fin (k + 2) × Fin (m + (k + 2))) :=
    (Finset.univ.filter NC) ×ˢ (Finset.univ : Finset (Fin (m + (k + 2))))
  have hFne : Fs.Nonempty := ⟨(p, w.1 p), by simp [Fs, NC, hpnc]⟩
  obtain ⟨⟨p0, s0⟩, hmem, hmax⟩ := Finset.exists_max_image Fs f hFne
  have hp0nc : NC p0 := by simpa [Fs] using (Finset.mem_product.mp hmem).1
  refine ⟨p0, s0, ?_, ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hp0nc
    by_cases hxs : x.1 p0 = s0
    · exact ⟨y, hy, fun h => hxy (hxs.trans h.symm)⟩
    · exact ⟨x, hx, hxs⟩
  · intro p' s' hlt
    by_cases hnc : NC p'
    · exact hmax (p', s') (by simp [Fs, hnc])
    · have hnc' : ∀ x ∈ S, ∀ y ∈ S, x.1 p' = y.1 p' := by
        intro x hx y hy
        by_contra h
        exact hnc ⟨x, hx, y, hy, h⟩
      by_cases hne : (S.filter fun v => v.1 p' = s').Nonempty
      · exfalso
        obtain ⟨z, hz⟩ := hne
        obtain ⟨hzS, hzs⟩ := Finset.mem_filter.mp hz
        have : (S.filter fun v => v.1 p' = s') = S := by
          apply Finset.filter_true_of_mem
          intro v hv
          rw [hnc' v hv z hzS, hzs]
        rw [this] at hlt
        exact lt_irrefl _ hlt
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne]; simp

/-- Deleting a word removes `2 deg` from `inner2`. -/
lemma inner2_erase {n K : ℕ} (S : Finset (ArrVertex n K)) (v : ArrVertex n K) (hv : v ∈ S) :
    inner2 S = inner2 (S \ {v}) + 2 * (nbrs v ∩ S).card := by
  have h := inner2_split_eq S {v} (by simpa using hv)
  have h0 : inner2 ({v} : Finset (ArrVertex n K)) = 0 := by
    unfold inner2
    simp only [Finset.sum_singleton]
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun w hw => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hw
    rw [Finset.mem_singleton] at h2
    subst h2
    exact arr_adjacent_irrefl _ (mem_nbrs.mp h1)
  have h1 : (nbrs v ∩ (S \ {v})).card = (nbrs v ∩ S).card := by
    congr 1
    ext w
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨a, b, _⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩
      refine ⟨a, b, ?_⟩
      rintro rfl
      exact arr_adjacent_irrefl _ (mem_nbrs.mp a)
  rw [h0, Finset.sum_singleton, h1] at h
  simpa using h

/-- **Shifted slope lemma.**  Up to `6m` words, `2e(S) ≤ F_s(|S|)`. -/
theorem inner2_le_FZ (m s k : ℕ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m) :
    ∀ R : ℕ, R ≤ 6 * m → ∀ S : Finset (ArrVertex (m + (k + 2)) (k + 2)), S.card = R →
      (inner2 S : ℤ) ≤ FZ m s R := by
  intro R
  induction R using Nat.strong_induction_on with
  | _ R ih =>
  intro hR S hSR
  by_cases hsmall : (R : ℤ) ≤ 2 * m + 2 + s
  · rw [FZ_le m s R hsmall]
    exact inner2_le_GZ m k hm R (by omega) S hSR
  push Not at hsmall
  have hRm : m + 2 ≤ S.card := by omega
  by_cases hlow : ∃ v ∈ S, 2 * (nbrs v ∩ S).card ≤ 3 * m
  · obtain ⟨v, hv, hdeg⟩ := hlow
    have h1 := inner2_erase S v hv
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
  have hsl := slope_split m s R A.card (by exact_mod_cast hm) (by exact_mod_cast hs)
    (by exact_mod_cast hsm) hsmall (by exact_mod_cast hR) (by exact_mod_cast hbig)
    (by exact_mod_cast hAlt)
  linarith

/-- **Boundary between the window and `6m`.**  For `K = k + 3 ≥ 3` and `R_s ≤ |S| ≤ 6m`,
`|∂S| ≥ W_s(K) + (K-3) m (|S| - R_s) ≥ W_s(K)`. -/
theorem bdry_ge_W_slope (m s k : ℕ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m)
    (S : Finset (ArrVertex (m + (k + 1 + 2)) (k + 1 + 2)))
    (hlo : 2 * m + 2 + s ≤ S.card) (hhi : S.card ≤ 6 * m) :
    W m s (k + 3) + ((k : ℤ) * m) * (S.card - (2 * m + 2 + s)) ≤ ((edgeBdry S).card : ℤ) := by
  have h1 := card_edgeBdry_add_inner S
  rw [Nat.add_sub_cancel] at h1
  have h1n : (edgeBdry S).card + inner2 S = S.card * ((k + 1 + 2) * m) := h1
  have h2 := inner2_le_FZ m s (k + 1) hm hs hsm S.card hhi S rfl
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

end Arrangement.ThirdRowSlope
