import Arrangement.ZeroSlackKappaThree

/-!
# Zero slack at `k = 3`, `h = m`, for `2 ≤ m ≤ 9`

This finishes `ZeroSlackKappaThree`, whose uniform estimate needs `m ≥ 10`. For
`5 ≤ m ≤ 9` the slice bound is used with a sharper profile minimum for each
`m`; for `m ≤ 4` large projections are handled by the level sets. Profile
minima are checked only at the ends of the blocks of constant `sStar`.
-/

set_option autoImplicit false

namespace Arrangement.ZeroSlack

open Arrangement Arrangement.ExtraConnectivity Arrangement.StarCut Arrangement.FullLine
  Arrangement.LinearSlack Finset
open scoped Classical

noncomputable section

/-! ## Profile minima from block ends -/

lemma G_pred_sStar_lt {v : ℕ} (hv : 1 ≤ v) : G (sStar v - 1) < v := by
  by_contra h
  have hs : 1 ≤ sStar v := by
    by_contra h0
    have := sStar_spec v
    rw [show sStar v = 0 by omega] at this
    omega
  have h4 : 4 * G (sStar v - 1) ≤ (sStar v - 1) * (sStar v - 1) := by unfold G; omega
  have := sStar_min (R := v) (s := sStar v - 1) (by omega)
  omega

/-- A lower bound for `k Φ(q) + j q` on `[q₀, C]`, from the block ends only. -/
lemma phi_ge {m q₀ C k j K q : ℕ} (hjk : j ≤ k)
    (hsm : ∀ s ∈ range (2 * m + 3), q₀ ≤ G s → G (s - 1) < C → s ≤ m + 2 →
      K + k * G s + (k - j) * min (G s) C ≤ k * ((m + 1) * s))
    (hlg : ∀ s ∈ range (2 * m + 3), G (m + 2) < G s + (m + 1) → q₀ ≤ G s + (m + 1) →
      G (s - 1) + (m + 1) < C →
      K + k * G s + (k - j) * min (G s) (C - (m + 1)) ≤ k * ((m + 1) * s) + j * (m + 1))
    (h0 : q₀ ≤ q) (h1 : 1 ≤ q) (hC : q ≤ C) (hn : q ≤ (m + 2) * (m + 1)) :
    K ≤ k * boundary_profile q (m + 2) 2 + j * q := by
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  rw [show j + d - j = d by omega] at hsm hlg
  rcases le_or_gt q (G (m + 2)) with hs | hl
  · have h := boundary_profile_two_small (n := m + 2) (R := q) (by omega) hs
    rw [show m + 2 - 1 = m + 1 by omega] at h
    have hsle : sStar q ≤ m + 2 := by
      apply sStar_min
      unfold G at hs
      have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).1 hs
      omega
    have hq := R_le_G_sStar q
    have hp := G_pred_sStar_lt h1
    have := hsm (sStar q) (mem_range.mpr (by omega)) (h0.trans hq) (by omega) hsle
    have hmin : d * q ≤ d * min (G (sStar q)) C := Nat.mul_le_mul_left _ (le_min hq hC)
    rw [← h] at this
    nlinarith
  · have h := boundary_profile_two_large (n := m + 2) (R := q) (by omega) hl
      (by rwa [show m + 2 - 1 = m + 1 by omega])
    rw [show m + 2 - 1 = m + 1 by omega, show q + 1 - (m + 2) = q - (m + 1) by omega] at h
    set r := q - (m + 1) with hr
    have hGm : m + 1 ≤ G (m + 2) := by
      have : 4 * (m + 1) ≤ (m + 2) * (m + 2) := by nlinarith
      unfold G
      omega
    have hrq : r + (m + 1) = q := by omega
    have hr1 : 1 ≤ r := by omega
    have hsle : sStar r ≤ 2 * m + 2 := by
      apply sStar_min
      have : (m + 2) * (m + 1) = r + (m + 1) → r = (m + 1) * (m + 1) := by
        intro h'; nlinarith
      have hrle : r ≤ (m + 1) * (m + 1) := by
        have : (m + 2) * (m + 1) = (m + 1) * (m + 1) + (m + 1) := by ring
        omega
      nlinarith
    have hq := R_le_G_sStar r
    have hp := G_pred_sStar_lt hr1
    have := hlg (sStar r) (mem_range.mpr (by omega)) (by omega) (by omega) (by omega)
    have hmin : d * r ≤ d * min (G (sStar r)) (C - (m + 1)) :=
      Nat.mul_le_mul_left _ (le_min hq (by omega))
    have e : (j + d) * ((m + 1) * sStar r) + j * (m + 1) + (j + d) * (m + 1) =
        (j + d) * ((m + 1) * (sStar r + 1)) + j * (m + 1) := by ring
    rw [← h] at e
    rw [← hrq] at e ⊢
    nlinarith

/-- The common case `k = 1`, `j = 0`, read as a bound on the profile. -/
lemma phi_min {m q₀ C K q : ℕ}
    (hsm : ∀ s ∈ range (2 * m + 3), q₀ ≤ G s → G (s - 1) < C → s ≤ m + 2 →
      K + G s + min (G s) C ≤ (m + 1) * s)
    (hlg : ∀ s ∈ range (2 * m + 3), G (m + 2) < G s + (m + 1) → q₀ ≤ G s + (m + 1) →
      G (s - 1) + (m + 1) < C → K + G s + min (G s) (C - (m + 1)) ≤ (m + 1) * s)
    (h0 : q₀ ≤ q) (h1 : 1 ≤ q) (hC : q ≤ C) (hn : q ≤ (m + 2) * (m + 1)) :
    K ≤ boundary_profile q (m + 2) 2 := by
  have := phi_ge (m := m) (q₀ := q₀) (C := C) (k := 1) (j := 0) (K := K) (q := q) (by omega)
    (by simpa using hsm) (by simpa using hlg) h0 h1 hC hn
  omega

/-! ## The two forms of the slice bound -/

lemma slice_forms {ι : Type*} {m P R B : ℕ} (T' : Finset ι) (q Φ : ι → ℕ)
    (hR : ∑ s ∈ T', q s = R)
    (hmain : (m + 1) * P + ∑ s ∈ T', (Φ s + q s - P) ≤ B + R) :
    ((m : ℤ) + 1) * P - ∑ s ∈ T', min (q s : ℤ) (P - Φ s) ≤ B ∧
      ((m : ℤ) + 1 - T'.card) * P + ∑ s ∈ T', (Φ s : ℤ) ≤ B := by
  have h1 : ((m : ℤ) + 1) * P - ∑ s ∈ T', min (q s : ℤ) (P - Φ s) ≤ B := by
    have h : ∀ s ∈ T', (q s : ℤ) - min (q s : ℤ) (P - Φ s) ≤ ((Φ s + q s - P : ℕ) : ℤ) := by
      intro s _; omega
    have h' := sum_le_sum h
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hR] at h'
    have hm' : (((m + 1) * P + ∑ s ∈ T', (Φ s + q s - P) : ℕ) : ℤ) ≤ ((B + R : ℕ) : ℤ) := by
      exact_mod_cast hmain
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hm' h'
    linarith
  refine ⟨h1, ?_⟩
  have h : ∑ s ∈ T', min (q s : ℤ) (P - Φ s) ≤ ∑ s ∈ T', ((P : ℤ) - Φ s) :=
    sum_le_sum fun s _ => min_le_right _ _
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  linarith

lemma card_mul_le_sum {ι : Type*} (T' : Finset ι) (Φ : ι → ℕ) (c : ℕ) (hc : ∀ s ∈ T', c ≤ Φ s) :
    (T'.card : ℤ) * c ≤ ∑ s ∈ T', (Φ s : ℤ) := by
  have := sum_le_sum (s := T') (f := fun _ => (c : ℤ)) (g := fun s => (Φ s : ℤ))
    (fun s hs => by exact_mod_cast hc s hs)
  rwa [sum_const, nsmul_eq_mul] at this

/-! ## `5 ≤ m ≤ 9` -/

/-- Projections up to `C`, where the profile is at least `f` from three words on. -/
lemma arith_mid {ι : Type*} {m P R B f C : ℕ} (hm : 5 ≤ m) (T' : Finset ι) (q Φ : ι → ℕ)
    (hR : ∑ s ∈ T', q s = R) (hne : T'.Nonempty) (ht : T'.card ≤ m + 3)
    (hqP : ∀ s ∈ T', q s ≤ P)
    (hq : ∀ s ∈ T', m + 2 ≤ q s + min T'.card m)
    (h2 : ∀ s ∈ T', q s = 2 → 3 * m - 1 ≤ Φ s)
    (h3 : ∀ s ∈ T', 3 ≤ q s → f ≤ Φ s)
    (hclass : ∀ s ∈ T', q s * m + (m + 1) ≤ Φ s + q s ∨
      2 * (m + 1) ≤ q s + 2 * min T'.card m)
    (hone : T'.card = 1 → 2 * (m + 1) ≤ R + 2)
    (hmain : (m + 1) * P + ∑ s ∈ T', (Φ s + q s - P) ≤ B + R)
    (hPC : P ≤ C) (hf : 3 * m - 1 ≤ f)
    (hnc : ∀ t ∈ Ico 2 m, 2 * m * (m + 1) ≤ 2 * (m + 1 - t) * (m + 1 - t) + t * f)
    (htop : 2 * m * (m + 1) + 2 * C ≤ (m + 3) * f) :
    2 * m * (m + 1) ≤ B := by
  by_contra hB
  push Not at hB
  set t := T'.card with htdef
  have ht1 : 1 ≤ t := card_pos.mpr hne
  obtain ⟨hZ, hsumform⟩ := slice_forms T' q Φ hR hmain
  rw [← htdef] at hsumform
  have hq2 : ∀ s ∈ T', 2 ≤ q s := fun s hs => by have := hq s hs; omega
  have hΦlo : ∀ s ∈ T', 3 * m - 1 ≤ Φ s := by
    intro s hs
    rcases (hq2 s hs).eq_or_lt with h | h
    · exact h2 s hs h.symm
    · exact hf.trans (h3 s hs h)
  have hBZ : (B : ℤ) < 2 * m * (m + 1) := by exact_mod_cast hB
  have hmZ : (5 : ℤ) ≤ m := by exact_mod_cast hm
  have hsq := mul_le_mul_of_nonneg_right hmZ (Int.natCast_nonneg m)
  have hfZ : 3 * (m : ℤ) ≤ f + 1 := by
    have : 3 * m ≤ f + 1 := by omega
    exact_mod_cast this
  rcases Nat.lt_or_ge t m with htm | htm
  · have hqt : ∀ s ∈ T', 3 ≤ q s := by
      intro s hs; have := hq s hs; omega
    have hf' := card_mul_le_sum T' Φ f fun s hs => h3 s hs (hqt s hs)
    rw [← htdef] at hf'
    have htZ : (t : ℤ) + 1 ≤ m := by exact_mod_cast htm
    rcases Nat.eq_or_lt_of_le ht1 with h1 | h1
    · obtain ⟨s, hs⟩ := card_eq_one.mp (show T'.card = 1 by omega)
      have hqR : q s = R := by rw [← hR, hs, sum_singleton]
      have h2m : 2 * m ≤ P := by
        have := hone (by omega)
        have := hqP s (hs ▸ mem_singleton_self s)
        omega
      have h2mZ : 2 * (m : ℤ) ≤ P := by exact_mod_cast h2m
      have e : (t : ℤ) = 1 := by exact_mod_cast h1.symm
      rw [e] at hsumform hf'
      have := mul_le_mul_of_nonneg_left h2mZ (Int.natCast_nonneg m)
      linarith
    have ht2 : (2 : ℤ) ≤ t := by exact_mod_cast h1
    by_cases hcl : ∀ s ∈ T', q s * m + (m + 1) ≤ Φ s + q s
    · have hqlo : ∀ s ∈ T', m + 2 - t ≤ q s := by
        intro s hs; have := hq s hs; omega
      obtain ⟨s₀, hs₀⟩ := hne
      have hPlo : m + 2 - t ≤ P := (hqlo s₀ hs₀).trans (hqP s₀ hs₀)
      have hPloZ : (m : ℤ) + 2 - t ≤ P := by
        have : m + 2 ≤ P + t := by omega
        have : (m : ℤ) + 2 ≤ P + t := by exact_mod_cast this
        linarith
      have hsum : (t : ℤ) * ((m + 2 - t) * (m - 1) + m + 1) ≤ ∑ s ∈ T', (Φ s : ℤ) := by
        have h : ∀ s ∈ T', ((m : ℤ) + 2 - t) * (m - 1) + m + 1 ≤ Φ s := by
          intro s hs
          have h1 : (q s : ℤ) * m + (m + 1) ≤ Φ s + q s := by exact_mod_cast hcl s hs
          have h2 : (m : ℤ) + 2 - t ≤ q s := by
            have : m + 2 ≤ q s + t := by have := hq s hs; omega
            have : (m : ℤ) + 2 ≤ q s + t := by exact_mod_cast this
            linarith
          nlinarith [mul_le_mul_of_nonneg_right h2 (show (0 : ℤ) ≤ m - 1 by linarith)]
        have := sum_le_sum h
        rwa [sum_const, nsmul_eq_mul, ← htdef] at this
      have h1 := mul_le_mul_of_nonneg_left hPloZ (show (0 : ℤ) ≤ m + 1 - t by linarith)
      have h2 : (0 : ℤ) ≤ (t - 2) * (m - 1 - t) :=
        mul_nonneg (by linarith) (by linarith)
      have h3 := mul_nonneg h2 (show (0 : ℤ) ≤ m by linarith)
      linarith [sq_nonneg (4 * (t : ℤ) - m - 4)]
    · push Not at hcl
      obtain ⟨s₀, hs₀, hs₀c⟩ := hcl
      have hbig := (hclass s₀ hs₀).resolve_left (by omega)
      have hPlo : 2 * (m + 1 - t) ≤ P := by
        have := hqP s₀ hs₀; omega
      have hPloZ : 2 * ((m : ℤ) + 1 - t) ≤ P := by
        have h := hPlo
        zify [show t ≤ m + 1 by omega] at h
        exact h
      have hn := hnc t (mem_Ico.mpr ⟨h1, htm⟩)
      zify [show t ≤ m + 1 by omega] at hn
      have h1 := mul_le_mul_of_nonneg_left hPloZ (show (0 : ℤ) ≤ m + 1 - t by linarith)
      linarith
  · have htZ : (m : ℤ) ≤ t := by exact_mod_cast htm
    have ht3 : (t : ℤ) ≤ m + 3 := by exact_mod_cast ht
    rcases le_or_gt P (3 * m + 3) with hPs | hPl
    · have h3m := card_mul_le_sum T' Φ (3 * m - 1) hΦlo
      rw [← htdef, Nat.cast_sub (show 1 ≤ 3 * m by omega)] at h3m
      push_cast at h3m
      have hPZ : (P : ℤ) ≤ 3 * m + 3 := by exact_mod_cast hPs
      have hP0 := Int.natCast_nonneg P
      rcases le_or_gt (P : ℤ) (3 * m - 1) with h | h
      · have h1 := mul_le_mul_of_nonneg_right htZ (show (0 : ℤ) ≤ 3 * m - 1 - P by linarith)
        linarith
      · have h1 := mul_le_mul_of_nonneg_right ht3 (show (0 : ℤ) ≤ P - (3 * m - 1) by linarith)
        linarith
    · obtain ⟨s₀, hs₀, hmax⟩ := exists_max_image T' (fun s => min (q s : ℤ) (P - Φ s)) hne
      set b := min (q s₀ : ℤ) (P - Φ s₀) with hb
      have hsum : ∑ s ∈ T', min (q s : ℤ) (P - Φ s) ≤ t * b := by
        have := sum_le_card_nsmul T' _ b hmax
        rwa [nsmul_eq_mul, ← htdef] at this
      have hPZ : 3 * (m : ℤ) + 4 ≤ P := by
        have : 3 * m + 4 ≤ P := by omega
        exact_mod_cast this
      -- the largest excess is at most `max 2 (P - f)`
      have hbmax : b ≤ max 2 ((P : ℤ) - f) := by
        rcases (hq2 s₀ hs₀).eq_or_lt with h | h
        · exact le_max_of_le_left ((min_le_left _ _).trans (by exact_mod_cast h.ge))
        · have : (f : ℤ) ≤ Φ s₀ := by exact_mod_cast h3 s₀ hs₀ h
          exact le_max_of_le_right ((min_le_right _ _).trans (by linarith))
      have h1 : (t : ℤ) * b ≤ (m + 3) * max 2 ((P : ℤ) - f) :=
        (mul_le_mul_of_nonneg_left hbmax (Int.natCast_nonneg t)).trans
          (mul_le_mul_of_nonneg_right ht3 (le_max_of_le_left (by norm_num)))
      have htopZ : 2 * (m : ℤ) * (m + 1) + 2 * C ≤ (m + 3) * f := by exact_mod_cast htop
      have hPCZ : (P : ℤ) ≤ C := by exact_mod_cast hPC
      rcases le_total ((P : ℤ) - f) 2 with h | h
      · rw [max_eq_left h] at h1
        have h5 := mul_le_mul_of_nonneg_left hPZ (show (0 : ℤ) ≤ m + 1 by linarith)
        linarith
      · rw [max_eq_right h] at h1
        linarith

/-- Larger projections: every slice excess lies under a line of slope `1/k`. -/
lemma arith_line {ι : Type*} {m P R B V k d a : ℕ} (T' : Finset ι) (q Φ : ι → ℕ)
    (hR : ∑ s ∈ T', q s = R) (ht : T'.card ≤ m + 3) (hk : 1 ≤ k)
    (hmain : (m + 1) * P + ∑ s ∈ T', (Φ s + q s - P) ≤ B + R)
    (hhalf : 2 * R + B ≤ V) (hB : B < 2 * m * (m + 1))
    (hline : ∀ s ∈ T', (d : ℤ) * k * min (q s : ℤ) (P - Φ s) ≤ k * a + d * q s)
    (hnum : d * (2 * k - 1) * (2 * m * (m + 1) - 1) + 2 * (m + 3) * k * a + d * V <
      2 * d * k * (m + 1) * P) : False := by
  have hZ := (slice_forms T' q Φ hR hmain).1
  have h1 := sum_le_sum hline
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum, ← Nat.cast_sum, hR] at h1
  have h2 : (T'.card : ℤ) * (k * a) ≤ (m + 3) * (k * a) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hZ (show (0 : ℤ) ≤ 2 * d * k by positivity)
  have h4 : 2 * (R : ℤ) + B ≤ V := by exact_mod_cast hhalf
  have h5 := mul_le_mul_of_nonneg_left h4 (Int.natCast_nonneg d)
  have h6 : (B : ℤ) ≤ (2 * m * (m + 1) - 1 : ℕ) := by
    exact_mod_cast (show B ≤ 2 * m * (m + 1) - 1 by omega)
  have h7 := mul_le_mul_of_nonneg_left h6
    (show (0 : ℤ) ≤ d * (2 * k - 1 : ℕ) by positivity)
  have h8 : ((d * (2 * k - 1) * (2 * m * (m + 1) - 1) + 2 * (m + 3) * k * a + d * V : ℕ) : ℤ) <
      ((2 * d * k * (m + 1) * P : ℕ) : ℤ) := by exact_mod_cast hnum
  push_cast [Nat.cast_sub (show 1 ≤ 2 * k by omega)] at h7 h8
  linarith

/-! ## The counts used for every small `m` -/

lemma card_vertex_three (m : ℕ) :
    Fintype.card (ArrVertex (m + 3) 3) = (m + 3) * (m + 2) * (m + 1) := by
  rw [card_arrVertex_eq]
  simp [Nat.descFactorial_succ, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 1 = m + 2 by omega]
  ring

/-- The excess of a slice lies under the line `(k a + d q) / (d k)`. -/
lemma line_of {d k a q P Φ K : ℕ}
    (h : k * a + d * q < d * k * q → K ≤ k * Φ + q) (hK : d * k * P ≤ k * a + d * K) :
    (d : ℤ) * k * min (q : ℤ) (P - Φ) ≤ k * a + d * q := by
  have h0 : (0 : ℤ) ≤ d * k := by positivity
  rcases le_or_gt (d * k * q) (k * a + d * q) with hc | hc
  · have h1 := mul_le_mul_of_nonneg_left (min_le_left (q : ℤ) (P - Φ)) h0
    have h2 : (d : ℤ) * k * q ≤ k * a + d * q := by exact_mod_cast hc
    exact h1.trans h2
  · have h1 := mul_le_mul_of_nonneg_left (min_le_right (q : ℤ) (P - Φ)) h0
    have h2 : (K : ℤ) ≤ k * Φ + q := by exact_mod_cast h hc
    have h3 := mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg d)
    have h4 : (d : ℤ) * k * P ≤ k * a + d * K := by exact_mod_cast hK
    linear_combination h1 + h3 + h4

theorem bound_5 (S : Finset (ArrVertex (5 + 3) 3)) (hne : S.Nonempty)
    (hsmall : 2 * S.card + (boundary S).card ≤ Fintype.card (ArrVertex (5 + 3) 3))
    (hdeg : ∀ x ∈ S, 5 ≤ (S.filter (arr_adjacent x)).card) :
    60 ≤ (boundary S).card := by
  have hhalf : 2 * S.card ≤ Fintype.card (ArrVertex (5 + 3) 3) := by omega
  by_cases hfull : ∃ (p : Fin 3) (w : ArrVertex (5 + 3) 3),
      ∀ v : ArrVertex (5 + 3) 3, (∀ r, r ≠ p → v.1 r = w.1 r) → v ∈ S
  · obtain ⟨p, w, hw⟩ := hfull
    exact full_line_boundary_coord S hhalf p w hw
  obtain ⟨T', q, Φ, P, hR, hT'ne, hTcard, hqP, hqn, hqlo, hprof, hclass, hone, hP, hmain, -⟩ :=
    slice_data (by norm_num) S hne hsmall hdeg hfull
  by_contra hB
  push Not at hB
  have h2 : ∀ s ∈ T', q s = 2 → 14 ≤ Φ s := by
    intro s hs h
    have hb := hprof s hs
    rw [h] at hb
    exact (phi_min (m := 5) (q₀ := 2) (C := 2) (K := 14) (q := 2) (by decide) (by decide)
      le_rfl (by norm_num) le_rfl (by norm_num)).trans hb
  have hPK : P ≤ 32 := by omega
  rcases le_or_gt P 26 with hPC | hPC
  · have h3 : ∀ s ∈ T', 3 ≤ q s → 14 ≤ Φ s := by
      intro s hs h
      exact (phi_min (m := 5) (q₀ := 3) (C := 26) (K := 14) (q := q s) (by decide) (by decide)
        h (by omega) ((hqP s hs).trans hPC) (hqn s hs)).trans (hprof s hs)
    have := arith_mid (m := 5) (f := 14) (C := 26) (by norm_num) T' q Φ hR hT'ne hTcard hqP hqlo
      h2 h3 hclass hone hmain hPC (by norm_num)
      (fun t ht => by
        obtain ⟨h1, h2⟩ := mem_Ico.mp ht
        interval_cases t <;> norm_num)
      (by norm_num)
    omega
  · rw [card_vertex_three] at hsmall
    rcases (show P = 27 ∨ (28 ≤ P ∧ P ≤ 31) ∨ P = 32 by omega) with h | h | h
    · refine arith_line (m := 5) (V := 336) (k := 4) (d := 4) (a := 27) T' q Φ hR hTcard
        (by norm_num) hmain hsmall (by omega) (fun s hs => line_of (K := 81) (fun h => ?_) (by omega))
        (by omega)
      have := phi_ge (m := 5) (q₀ := 10) (C := 27) (k := 4) (j := 1) (K := 81) (q := q s) (by norm_num)
        (by decide) (by decide) (by omega) (by omega) ((hqP s hs).trans (by omega)) (hqn s hs)
      have := Nat.mul_le_mul_left 4 (hprof s hs)
      omega
    · refine arith_line (m := 5) (V := 336) (k := 2) (d := 8) (a := 6 * P - 129) T' q Φ hR hTcard
        (by norm_num) hmain hsmall (by omega) (fun s hs => line_of (K := 48) (fun h => ?_) (by omega))
        (by omega)
      have := phi_ge (m := 5) (q₀ := 10) (C := 31) (k := 2) (j := 1) (K := 48) (q := q s) (by norm_num)
        (by decide) (by decide) (by omega) (by omega) ((hqP s hs).trans (by omega)) (hqn s hs)
      have := Nat.mul_le_mul_left 2 (hprof s hs)
      omega
    · refine arith_line (m := 5) (V := 336) (k := 2) (d := 8) (a := 6 * P - 129) T' q Φ hR hTcard
        (by norm_num) hmain hsmall (by omega) (fun s hs => line_of (K := 50) (fun h => ?_) (by omega))
        (by omega)
      have := phi_ge (m := 5) (q₀ := 16) (C := 32) (k := 2) (j := 1) (K := 50) (q := q s) (by norm_num)
        (by decide) (by decide) (by omega) (by omega) ((hqP s hs).trans (by omega)) (hqn s hs)
      have := Nat.mul_le_mul_left 2 (hprof s hs)
      omega

theorem bound_6 (S : Finset (ArrVertex (6 + 3) 3)) (hne : S.Nonempty)
    (hsmall : 2 * S.card + (boundary S).card ≤ Fintype.card (ArrVertex (6 + 3) 3))
    (hdeg : ∀ x ∈ S, 6 ≤ (S.filter (arr_adjacent x)).card) :
    84 ≤ (boundary S).card := by
  have hhalf : 2 * S.card ≤ Fintype.card (ArrVertex (6 + 3) 3) := by omega
  by_cases hfull : ∃ (p : Fin 3) (w : ArrVertex (6 + 3) 3),
      ∀ v : ArrVertex (6 + 3) 3, (∀ r, r ≠ p → v.1 r = w.1 r) → v ∈ S
  · obtain ⟨p, w, hw⟩ := hfull
    exact full_line_boundary_coord S hhalf p w hw
  obtain ⟨T', q, Φ, P, hR, hT'ne, hTcard, hqP, hqn, hqlo, hprof, hclass, hone, hP, hmain, -⟩ :=
    slice_data (by norm_num) S hne hsmall hdeg hfull
  by_contra hB
  push Not at hB
  have h2 : ∀ s ∈ T', q s = 2 → 17 ≤ Φ s := by
    intro s hs h
    have hb := hprof s hs
    rw [h] at hb
    exact (phi_min (m := 6) (q₀ := 2) (C := 2) (K := 17) (q := 2) (by decide) (by decide)
      le_rfl (by norm_num) le_rfl (by norm_num)).trans hb
  have hPK : P ≤ 41 := by omega
  rcases le_or_gt P 34 with hPC | hPC
  · have h3 : ∀ s ∈ T', 3 ≤ q s → 20 ≤ Φ s := by
      intro s hs h
      exact (phi_min (m := 6) (q₀ := 3) (C := 34) (K := 20) (q := q s) (by decide) (by decide)
        h (by omega) ((hqP s hs).trans hPC) (hqn s hs)).trans (hprof s hs)
    have := arith_mid (m := 6) (f := 20) (C := 34) (by norm_num) T' q Φ hR hT'ne hTcard hqP hqlo
      h2 h3 hclass hone hmain hPC (by norm_num)
      (fun t ht => by
        obtain ⟨h1, h2⟩ := mem_Ico.mp ht
        interval_cases t <;> norm_num)
      (by norm_num)
    omega
  · rw [card_vertex_three] at hsmall
    refine arith_line (m := 6) (V := 504) (k := 2) (d := 9) (a := 7 * P - 189) T' q Φ hR hTcard
      (by norm_num) hmain hsmall (by omega) (fun s hs => line_of (K := 64) (fun h => ?_) (by omega))
      (by omega)
    have := phi_ge (m := 6) (q₀ := 13) (C := 41) (k := 2) (j := 1) (K := 64) (q := q s) (by norm_num)
      (by decide) (by decide) (by omega) (by omega) ((hqP s hs).trans (by omega)) (hqn s hs)
    have := Nat.mul_le_mul_left 2 (hprof s hs)
    omega

theorem bound_7 (S : Finset (ArrVertex (7 + 3) 3)) (hne : S.Nonempty)
    (hsmall : 2 * S.card + (boundary S).card ≤ Fintype.card (ArrVertex (7 + 3) 3))
    (hdeg : ∀ x ∈ S, 7 ≤ (S.filter (arr_adjacent x)).card) :
    112 ≤ (boundary S).card := by
  have hhalf : 2 * S.card ≤ Fintype.card (ArrVertex (7 + 3) 3) := by omega
  by_cases hfull : ∃ (p : Fin 3) (w : ArrVertex (7 + 3) 3),
      ∀ v : ArrVertex (7 + 3) 3, (∀ r, r ≠ p → v.1 r = w.1 r) → v ∈ S
  · obtain ⟨p, w, hw⟩ := hfull
    exact full_line_boundary_coord S hhalf p w hw
  obtain ⟨T', q, Φ, P, hR, hT'ne, hTcard, hqP, hqn, hqlo, hprof, hclass, hone, hP, hmain, -⟩ :=
    slice_data (by norm_num) S hne hsmall hdeg hfull
  by_contra hB
  push Not at hB
  have h2 : ∀ s ∈ T', q s = 2 → 20 ≤ Φ s := by
    intro s hs h
    have hb := hprof s hs
    rw [h] at hb
    exact (phi_min (m := 7) (q₀ := 2) (C := 2) (K := 20) (q := 2) (by decide) (by decide)
      le_rfl (by norm_num) le_rfl (by norm_num)).trans hb
  have hPK : P ≤ 51 := by omega
  rcases le_or_gt P 44 with hPC | hPC
  · have h3 : ∀ s ∈ T', 3 ≤ q s → 24 ≤ Φ s := by
      intro s hs h
      exact (phi_min (m := 7) (q₀ := 3) (C := 44) (K := 24) (q := q s) (by decide) (by decide)
        h (by omega) ((hqP s hs).trans hPC) (hqn s hs)).trans (hprof s hs)
    have := arith_mid (m := 7) (f := 24) (C := 44) (by norm_num) T' q Φ hR hT'ne hTcard hqP hqlo
      h2 h3 hclass hone hmain hPC (by norm_num)
      (fun t ht => by
        obtain ⟨h1, h2⟩ := mem_Ico.mp ht
        interval_cases t <;> norm_num)
      (by norm_num)
    omega
  · rw [card_vertex_three] at hsmall
    refine arith_line (m := 7) (V := 720) (k := 2) (d := 10) (a := 8 * P - 292) T' q Φ hR hTcard
      (by norm_num) hmain hsmall (by omega) (fun s hs => line_of (K := 80) (fun h => ?_) (by omega))
      (by omega)
    have := phi_ge (m := 7) (q₀ := 14) (C := 51) (k := 2) (j := 1) (K := 80) (q := q s) (by norm_num)
      (by decide) (by decide) (by omega) (by omega) ((hqP s hs).trans (by omega)) (hqn s hs)
    have := Nat.mul_le_mul_left 2 (hprof s hs)
    omega

theorem bound_8 (S : Finset (ArrVertex (8 + 3) 3)) (hne : S.Nonempty)
    (hsmall : 2 * S.card + (boundary S).card ≤ Fintype.card (ArrVertex (8 + 3) 3))
    (hdeg : ∀ x ∈ S, 8 ≤ (S.filter (arr_adjacent x)).card) :
    144 ≤ (boundary S).card := by
  have hhalf : 2 * S.card ≤ Fintype.card (ArrVertex (8 + 3) 3) := by omega
  by_cases hfull : ∃ (p : Fin 3) (w : ArrVertex (8 + 3) 3),
      ∀ v : ArrVertex (8 + 3) 3, (∀ r, r ≠ p → v.1 r = w.1 r) → v ∈ S
  · obtain ⟨p, w, hw⟩ := hfull
    exact full_line_boundary_coord S hhalf p w hw
  obtain ⟨T', q, Φ, P, hR, hT'ne, hTcard, hqP, hqn, hqlo, hprof, hclass, hone, hP, hmain, -⟩ :=
    slice_data (by norm_num) S hne hsmall hdeg hfull
  by_contra hB
  push Not at hB
  have h2 : ∀ s ∈ T', q s = 2 → 23 ≤ Φ s := by
    intro s hs h
    have hb := hprof s hs
    rw [h] at hb
    exact (phi_min (m := 8) (q₀ := 2) (C := 2) (K := 23) (q := 2) (by decide) (by decide)
      le_rfl (by norm_num) le_rfl (by norm_num)).trans hb
  have hPK : P ≤ 62 := by omega
  rcases le_or_gt P 62 with hPC | hPC
  · have h3 : ∀ s ∈ T', 3 ≤ q s → 26 ≤ Φ s := by
      intro s hs h
      exact (phi_min (m := 8) (q₀ := 3) (C := 62) (K := 26) (q := q s) (by decide) (by decide)
        h (by omega) ((hqP s hs).trans hPC) (hqn s hs)).trans (hprof s hs)
    have := arith_mid (m := 8) (f := 26) (C := 62) (by norm_num) T' q Φ hR hT'ne hTcard hqP hqlo
      h2 h3 hclass hone hmain hPC (by norm_num)
      (fun t ht => by
        obtain ⟨h1, h2⟩ := mem_Ico.mp ht
        interval_cases t <;> norm_num)
      (by norm_num)
    omega
  · omega

theorem bound_9 (S : Finset (ArrVertex (9 + 3) 3)) (hne : S.Nonempty)
    (hsmall : 2 * S.card + (boundary S).card ≤ Fintype.card (ArrVertex (9 + 3) 3))
    (hdeg : ∀ x ∈ S, 9 ≤ (S.filter (arr_adjacent x)).card) :
    180 ≤ (boundary S).card := by
  have hhalf : 2 * S.card ≤ Fintype.card (ArrVertex (9 + 3) 3) := by omega
  by_cases hfull : ∃ (p : Fin 3) (w : ArrVertex (9 + 3) 3),
      ∀ v : ArrVertex (9 + 3) 3, (∀ r, r ≠ p → v.1 r = w.1 r) → v ∈ S
  · obtain ⟨p, w, hw⟩ := hfull
    exact full_line_boundary_coord S hhalf p w hw
  obtain ⟨T', q, Φ, P, hR, hT'ne, hTcard, hqP, hqn, hqlo, hprof, hclass, hone, hP, hmain, -⟩ :=
    slice_data (by norm_num) S hne hsmall hdeg hfull
  by_contra hB
  push Not at hB
  have h2 : ∀ s ∈ T', q s = 2 → 26 ≤ Φ s := by
    intro s hs h
    have hb := hprof s hs
    rw [h] at hb
    exact (phi_min (m := 9) (q₀ := 2) (C := 2) (K := 26) (q := 2) (by decide) (by decide)
      le_rfl (by norm_num) le_rfl (by norm_num)).trans hb
  have hPK : P ≤ 74 := by omega
  rcases le_or_gt P 74 with hPC | hPC
  · have h3 : ∀ s ∈ T', 3 ≤ q s → 29 ≤ Φ s := by
      intro s hs h
      exact (phi_min (m := 9) (q₀ := 3) (C := 74) (K := 29) (q := q s) (by decide) (by decide)
        h (by omega) ((hqP s hs).trans hPC) (hqn s hs)).trans (hprof s hs)
    have := arith_mid (m := 9) (f := 29) (C := 74) (by norm_num) T' q Φ hR hT'ne hTcard hqP hqlo
      h2 h3 hclass hone hmain hPC (by norm_num)
      (fun t ht => by
        obtain ⟨h1, h2⟩ := mem_Ico.mp ht
        interval_cases t <;> norm_num)
      (by norm_num)
    omega
  · omega

/-! ## `2 ≤ m ≤ 4` -/

theorem bound_2 (S : Finset (ArrVertex (2 + 3) 3)) (hne : S.Nonempty)
    (hsmall : 2 * S.card + (boundary S).card ≤ Fintype.card (ArrVertex (2 + 3) 3))
    (hdeg : ∀ x ∈ S, 2 ≤ (S.filter (arr_adjacent x)).card) :
    12 ≤ (boundary S).card := by
  have hhalf : 2 * S.card ≤ Fintype.card (ArrVertex (2 + 3) 3) := by omega
  by_cases hfull : ∃ (p : Fin 3) (w : ArrVertex (2 + 3) 3),
      ∀ v : ArrVertex (2 + 3) 3, (∀ r, r ≠ p → v.1 r = w.1 r) → v ∈ S
  · obtain ⟨p, w, hw⟩ := hfull
    exact full_line_boundary_coord S hhalf p w hw
  obtain ⟨T', q, Φ, P, hR, hT'ne, hTcard, hqP, hqn, hqlo, hprof, hclass, hone, hP, hmain,
    l, hlP, hlanti, hlsum, hlev⟩ := slice_data (by norm_num) S hne hsmall hdeg hfull
  rw [card_vertex_three] at hsmall
  by_contra hB
  push Not at hB
  have hPK : P ≤ 11 := by omega
  have hq2 : ∀ s ∈ T', 2 ≤ q s := fun s hs => by have := hqlo s hs; omega
  have ht1 : 1 ≤ T'.card := card_pos.mpr hT'ne
  obtain ⟨hZ, hsumform⟩ := slice_forms T' q Φ hR hmain
  rcases le_or_gt 6 P with hPl | hPs
  · rw [show Icc 2 2 = ({2} : Finset ℕ) by decide, sum_singleton] at hlsum hlev
    have := hlP 2
    have h := phi_min (m := 3) (q₀ := 1) (C := 11) (K := 6) (q := l 2) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by omega)
    change 6 ≤ boundary_profile (l 2) (2 + 3) 2 at h
    omega
  · have hRle : S.card ≤ 2 * P := by
      rw [show Icc 2 2 = ({2} : Finset ℕ) by decide, sum_singleton] at hlsum
      have := hlP 2
      omega
    have hΦ : ∀ s ∈ T', 4 ≤ Φ s ∧ (q s ≠ 4 → 5 ≤ Φ s) := by
      intro s hs
      have h2 := hq2 s hs
      have h5 : q s ≤ 5 := by have := hqP s hs; omega
      have hb := hprof s hs
      have key : ∀ v K, q s = v → K ≤ boundary_profile v (2 + 2) 2 → K ≤ Φ s := by
        intro v K hv h
        rw [hv] at hb
        exact h.trans hb
      have p2 := phi_min (m := 2) (q₀ := 2) (C := 2) (K := 5) (q := 2) (by decide) (by decide)
        le_rfl (by norm_num) le_rfl (by norm_num)
      have p3 := phi_min (m := 2) (q₀ := 3) (C := 3) (K := 5) (q := 3) (by decide) (by decide)
        le_rfl (by norm_num) le_rfl (by norm_num)
      have p4 := phi_min (m := 2) (q₀ := 4) (C := 4) (K := 4) (q := 4) (by decide) (by decide)
        le_rfl (by norm_num) le_rfl (by norm_num)
      have p5 := phi_min (m := 2) (q₀ := 5) (C := 5) (K := 5) (q := 5) (by decide) (by decide)
        le_rfl (by norm_num) le_rfl (by norm_num)
      rcases (show q s = 2 ∨ q s = 3 ∨ q s = 4 ∨ q s = 5 by omega) with h | h | h | h
      · have := key _ _ h p2; omega
      · have := key _ _ h p3; omega
      · have := key _ _ h p4; omega
      · have := key _ _ h p5; omega
    rcases Nat.eq_or_lt_of_le ht1 with h1 | h1
    · obtain ⟨s, hs⟩ := card_eq_one.mp h1.symm
      rw [hs, sum_singleton] at hR hmain
      have hs' : s ∈ T' := hs ▸ mem_singleton_self s
      have := hone h1.symm
      have := hqP s hs'
      have := hΦ s hs'
      omega
    rcases (show P ≤ 3 ∨ P = 4 ∨ P = 5 by
      obtain ⟨s, hs⟩ := hT'ne
      have := hq2 s hs
      have := hqP s hs
      omega) with h | h | h
    · have hm : ∀ s ∈ T', min (q s : ℤ) (P - Φ s) ≤ (P : ℤ) - 5 := by
        intro s hs
        have := (hΦ s hs).2 (by have := hqP s hs; omega)
        omega
      have h2 := sum_le_card_nsmul T' _ _ hm
      rw [nsmul_eq_mul] at h2
      have h3 : (2 : ℤ) * (5 - P) ≤ T'.card * (5 - P) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by omega)
      have : 2 ≤ P := by
        obtain ⟨s, hs⟩ := hT'ne
        exact (hq2 s hs).trans (hqP s hs)
      have hBZ : ((boundary S).card : ℤ) < 12 := by exact_mod_cast hB
      push_cast at hZ
      linarith
    · have hm : ∀ s ∈ T', min (q s : ℤ) (P - Φ s) ≤ 0 := by
        intro s hs
        have := (hΦ s hs).1
        omega
      have h2 := sum_nonpos hm
      omega
    · have hm : ∀ s ∈ T', min (q s : ℤ) (P - Φ s) ≤ if q s = 4 then 1 else 0 := by
        intro s hs
        have := hΦ s hs
        split <;> omega
      have h2 := sum_le_sum hm
      rw [sum_boole] at h2
      have h3 := sum_le_sum_of_subset (f := q) (filter_subset (fun s => q s = 4) T')
      rw [sum_congr rfl (fun s hs => (mem_filter.mp hs).2), sum_const, smul_eq_mul, hR] at h3
      omega

theorem bound_3 (S : Finset (ArrVertex (3 + 3) 3)) (hne : S.Nonempty)
    (hsmall : 2 * S.card + (boundary S).card ≤ Fintype.card (ArrVertex (3 + 3) 3))
    (hdeg : ∀ x ∈ S, 3 ≤ (S.filter (arr_adjacent x)).card) :
    24 ≤ (boundary S).card := by
  have hhalf : 2 * S.card ≤ Fintype.card (ArrVertex (3 + 3) 3) := by omega
  by_cases hfull : ∃ (p : Fin 3) (w : ArrVertex (3 + 3) 3),
      ∀ v : ArrVertex (3 + 3) 3, (∀ r, r ≠ p → v.1 r = w.1 r) → v ∈ S
  · obtain ⟨p, w, hw⟩ := hfull
    exact full_line_boundary_coord S hhalf p w hw
  obtain ⟨T', q, Φ, P, hR, hT'ne, hTcard, hqP, hqn, hqlo, hprof, hclass, hone, hP, hmain,
    l, hlP, hlanti, hlsum, hlev⟩ := slice_data (by norm_num) S hne hsmall hdeg hfull
  rw [card_vertex_three] at hsmall
  by_contra hB
  push Not at hB
  have hPK : P ≤ 17 := by omega
  have hq2 : ∀ s ∈ T', 2 ≤ q s := fun s hs => by have := hqlo s hs; omega
  have ht1 : 1 ≤ T'.card := card_pos.mpr hT'ne
  obtain ⟨hZ, hsumform⟩ := slice_forms T' q Φ hR hmain
  have h23 : Icc 2 3 = ({2, 3} : Finset ℕ) := by decide
  rw [h23, sum_pair (by norm_num)] at hlsum hlev
  have h32 : l 3 ≤ l 2 := hlanti (by norm_num)
  have := hlP 2
  have := hlP 3
  rcases le_or_gt 12 P with hPl | hPs
  · have a := phi_min (m := 4) (q₀ := 7) (C := 17) (K := 11) (q := l 2) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by omega)
    have b := phi_min (m := 4) (q₀ := 1) (C := 17) (K := 8) (q := l 3) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by omega)
    change 11 ≤ boundary_profile (l 2) (3 + 3) 2 at a
    change 8 ≤ boundary_profile (l 3) (3 + 3) 2 at b
    omega
  have hΦ : ∀ s ∈ T', 8 ≤ Φ s := by
    intro s hs
    have := hqP s hs
    exact (phi_min (m := 3) (q₀ := 2) (C := 11) (K := 8) (q := q s) (by decide) (by decide)
        (hq2 s hs) (by have := hq2 s hs; omega) (by omega) (hqn s hs)).trans (hprof s hs)
  have hsum := card_mul_le_sum T' Φ 8 hΦ
  have hBZ : ((boundary S).card : ℤ) < 24 := by exact_mod_cast hB
  rcases (show T'.card = 1 ∨ T'.card = 2 ∨ 3 ≤ T'.card by omega) with h | h | h
  · obtain ⟨s, hs⟩ := card_eq_one.mp h
    rw [hs, sum_singleton] at hR hmain
    have hs' : s ∈ T' := hs ▸ mem_singleton_self s
    have := hone h
    have := hqP s hs'
    have := hΦ s hs'
    omega
  · rw [h] at hsumform
    by_cases hcl : ∀ s ∈ T', q s * 3 + (3 + 1) ≤ Φ s + q s
    · have h10 : ∀ s ∈ T', 10 ≤ Φ s := fun s hs => by
        have := hcl s hs; have := hqlo s hs; omega
      have h3 := card_mul_le_sum T' Φ 10 h10
      rw [h] at h3
      have : 3 ≤ P := by
        obtain ⟨s, hs⟩ := hT'ne
        have := hqlo s hs
        have := hqP s hs
        omega
      push_cast at hsumform h3
      omega
    · push Not at hcl
      obtain ⟨s, hs, hsc⟩ := hcl
      have := (hclass s hs).resolve_left (by omega)
      have := hqP s hs
      rw [h] at hsum
      push_cast at hsumform hsum
      omega
  · have ht6 : T'.card ≤ 6 := by omega
    rcases le_or_gt P 8 with h8 | h8
    · interval_cases hc : T'.card <;> push_cast at hsumform hsum <;> omega
    · have hm : ∀ s ∈ T', min (q s : ℤ) (P - Φ s) ≤ (P : ℤ) - 8 := by
        intro s hs
        have := hΦ s hs
        omega
      have h2 := sum_le_card_nsmul T' _ _ hm
      rw [nsmul_eq_mul] at h2
      have h3 : (T'.card : ℤ) * (P - 8) ≤ 6 * (P - 8) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast ht6) (by omega)
      have h4 : (P : ℤ) ≤ 11 := by exact_mod_cast (show P ≤ 11 by omega)
      push_cast at hZ
      linarith

theorem bound_4 (S : Finset (ArrVertex (4 + 3) 3)) (hne : S.Nonempty)
    (hsmall : 2 * S.card + (boundary S).card ≤ Fintype.card (ArrVertex (4 + 3) 3))
    (hdeg : ∀ x ∈ S, 4 ≤ (S.filter (arr_adjacent x)).card) :
    40 ≤ (boundary S).card := by
  have hhalf : 2 * S.card ≤ Fintype.card (ArrVertex (4 + 3) 3) := by omega
  by_cases hfull : ∃ (p : Fin 3) (w : ArrVertex (4 + 3) 3),
      ∀ v : ArrVertex (4 + 3) 3, (∀ r, r ≠ p → v.1 r = w.1 r) → v ∈ S
  · obtain ⟨p, w, hw⟩ := hfull
    exact full_line_boundary_coord S hhalf p w hw
  obtain ⟨T', q, Φ, P, hR, hT'ne, hTcard, hqP, hqn, hqlo, hprof, hclass, hone, hP, hmain,
    l, hlP, hlanti, hlsum, hlev⟩ := slice_data (by norm_num) S hne hsmall hdeg hfull
  rw [card_vertex_three] at hsmall
  by_contra hB
  push Not at hB
  have hPK : P ≤ 24 := by omega
  have hq2 : ∀ s ∈ T', 2 ≤ q s := fun s hs => by have := hqlo s hs; omega
  have ht1 : 1 ≤ T'.card := card_pos.mpr hT'ne
  obtain ⟨hZ, hsumform⟩ := slice_forms T' q Φ hR hmain
  have h24 : Icc 2 4 = ({2, 3, 4} : Finset ℕ) := by decide
  rw [h24, sum_insert (by decide), sum_pair (by norm_num)] at hlsum hlev
  have h32 : l 3 ≤ l 2 := hlanti (by norm_num)
  have h43 : l 4 ≤ l 3 := hlanti (by norm_num)
  have := hlP 2
  have := hlP 3
  rcases le_or_gt 14 P with hPl | hPs
  · have a := phi_min (m := 5) (q₀ := 6) (C := 24) (K := 16) (q := l 2) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by omega)
    have b := phi_min (m := 5) (q₀ := 1) (C := 24) (K := 10) (q := l 3) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by omega)
    change 16 ≤ boundary_profile (l 2) (4 + 3) 2 at a
    change 10 ≤ boundary_profile (l 3) (4 + 3) 2 at b
    omega
  have hΦ : ∀ s ∈ T', 11 ≤ Φ s := by
    intro s hs
    have := hqP s hs
    exact (phi_min (m := 4) (q₀ := 2) (C := 13) (K := 11) (q := q s) (by decide) (by decide)
        (hq2 s hs) (by have := hq2 s hs; omega) (by omega) (hqn s hs)).trans (hprof s hs)
  have hsum := card_mul_le_sum T' Φ 11 hΦ
  have hBZ : ((boundary S).card : ℤ) < 40 := by exact_mod_cast hB
  have ht7 : T'.card ≤ 7 := by omega
  obtain ⟨s₀, hs₀⟩ := hT'ne
  have hP2 : 2 ≤ P := (hq2 s₀ hs₀).trans (hqP s₀ hs₀)
  rcases (show T'.card = 1 ∨ (T'.card = 2 ∨ T'.card = 3) ∨ 4 ≤ T'.card by omega) with h | h | h
  · obtain ⟨s, hs⟩ := card_eq_one.mp h
    rw [hs, sum_singleton] at hR hmain
    have hs' : s ∈ T' := hs ▸ mem_singleton_self s
    have := hone h
    have := hqP s hs'
    have := hΦ s hs'
    omega
  · by_cases hcl : ∀ s ∈ T', q s * 4 + (4 + 1) ≤ Φ s + q s
    · have h10 : ∀ s ∈ T', 3 * (6 - T'.card) + 5 ≤ Φ s := fun s hs => by
        have := hcl s hs; have := hqlo s hs; omega
      have h3 := card_mul_le_sum T' Φ _ h10
      have : 6 - T'.card ≤ P := by
        have := hqlo s₀ hs₀
        have := hqP s₀ hs₀
        omega
      rcases h with h | h <;> rw [h] at hsumform h3 this <;> push_cast at hsumform h3 <;> omega
    · push Not at hcl
      obtain ⟨s, hs, hsc⟩ := hcl
      have hbig := (hclass s hs).resolve_left (by omega)
      have := hqP s hs
      rcases h with h | h <;> rw [h] at hsumform hsum hbig <;> push_cast at hsumform hsum <;> omega
  · interval_cases hc : T'.card <;> push_cast at hsumform hsum <;> omega

/-! ## Every `m ≥ 2` -/

/-- **Zero slack at `k = 3`, `h = m`** for every `m ≥ 2`. -/
theorem zero_slack_boundary_all {m : ℕ} (hm : 2 ≤ m) (S : Finset (ArrVertex (m + 3) 3))
    (hne : S.Nonempty)
    (hsmall : 2 * S.card + (boundary S).card ≤ Fintype.card (ArrVertex (m + 3) 3))
    (hdeg : ∀ x ∈ S, m ≤ (S.filter (arr_adjacent x)).card) :
    2 * m * (m + 1) ≤ (boundary S).card := by
  rcases le_or_gt 10 m with h | h
  · exact zero_slack_boundary h S hne hsmall hdeg
  interval_cases m
  · exact bound_2 S hne hsmall hdeg
  · exact bound_3 S hne hsmall hdeg
  · exact bound_4 S hne hsmall hdeg
  · exact bound_5 S hne hsmall hdeg
  · exact bound_6 S hne hsmall hdeg
  · exact bound_7 S hne hsmall hdeg
  · exact bound_8 S hne hsmall hdeg
  · exact bound_9 S hne hsmall hdeg

/-- **`κ^(m)(A(m+3,3)) = 2m(m+1)` for every `m ≥ 2`.** -/
theorem restricted_vertex_connectivity_three_all {m : ℕ} (hm : 2 ≤ m) :
    IsLeast {c | ∃ F : Finset (ArrVertex (m + 3) 3), IsRestrictedVertexCut m F ∧ F.card = c}
      (2 * m * (m + 1)) :=
  restricted_vertex_connectivity_of_bound hm fun X h1 h2 h3 =>
    zero_slack_boundary_all hm X h1 h2 h3

end

end Arrangement.ZeroSlack
