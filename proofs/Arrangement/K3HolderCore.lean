import Mathlib

/-!
# Analytic core of Theorem H (K = 3 slice-deficit lower bound)

For positive reals `u i, v i, w i` (the inverse square roots of the three slice sizes through the
point `i`) with `t i = (u i * v i * w i)⁻²` (the product of the three slice sizes) and
`∑ t ≤ R³`, where `R` is the number of points, we prove
`R² ≤ (∑ u) (∑ v) (∑ w)`.

The proof is pointwise weighted AM-GM with weights `(2/7, 2/7, 2/7, 1/7)` on the four normalized
terms, summed over the points (a four-term Hölder inequality).
-/

open Finset Real

namespace Arrangement.K3HolderCore

/-- The pointwise identity `u^(2/7) v^(2/7) w^(2/7) t^(1/7) = 1` when `(u v w)² t = 1`. -/
theorem rpow_product_eq_one {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : (a * b * c) ^ 2 * d = 1) :
    a ^ (2 / 7 : ℝ) * b ^ (2 / 7 : ℝ) * c ^ (2 / 7 : ℝ) * d ^ (1 / 7 : ℝ) = 1 := by
  have hpos : 0 < a * b * c := by positivity
  have h1 : a ^ (2 / 7 : ℝ) * b ^ (2 / 7 : ℝ) * c ^ (2 / 7 : ℝ) = (a * b * c) ^ (2 / 7 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hc.le, Real.mul_rpow ha.le hb.le]
  have h2 : (a * b * c) ^ (2 / 7 : ℝ) = ((a * b * c) ^ 2) ^ (1 / 7 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
  rw [h1, h2, ← Real.mul_rpow (by positivity) hd.le, h]
  simp

/-- **Hölder core of Theorem H.** -/
theorem holder_core {ι : Type*} (T : Finset ι) (u v w t : ι → ℝ)
    (hu : ∀ i ∈ T, 0 < u i) (hv : ∀ i ∈ T, 0 < v i) (hw : ∀ i ∈ T, 0 < w i)
    (ht : ∀ i ∈ T, 0 < t i) (hprod : ∀ i ∈ T, (u i * v i * w i) ^ 2 * t i = 1)
    (hT : ∑ i ∈ T, t i ≤ (T.card : ℝ) ^ 3) :
    (T.card : ℝ) ^ 2 ≤ (∑ i ∈ T, u i) * (∑ i ∈ T, v i) * (∑ i ∈ T, w i) := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  set N : ℝ := (T.card : ℝ) with hN
  have hNpos : 0 < N := by
    rw [hN]; exact_mod_cast hne.card_pos
  have hU : 0 < ∑ i ∈ T, u i := Finset.sum_pos hu hne
  have hV : 0 < ∑ i ∈ T, v i := Finset.sum_pos hv hne
  have hW : 0 < ∑ i ∈ T, w i := Finset.sum_pos hw hne
  have hTt : 0 < ∑ i ∈ T, t i := Finset.sum_pos ht hne
  set U := ∑ i ∈ T, u i with hUdef
  set V := ∑ i ∈ T, v i with hVdef
  set W := ∑ i ∈ T, w i with hWdef
  set Tt := ∑ i ∈ T, t i with hTtdef
  set K : ℝ := U ^ (2 / 7 : ℝ) * V ^ (2 / 7 : ℝ) * W ^ (2 / 7 : ℝ) * Tt ^ (1 / 7 : ℝ) with hK
  have hKpos : 0 < K := by positivity
  -- pointwise: 1 / K <= weighted average
  have key : ∀ i ∈ T, 1 / K ≤ 2 / 7 * (u i / U) + 2 / 7 * (v i / V) + 2 / 7 * (w i / W)
      + 1 / 7 * (t i / Tt) := by
    intro i hi
    have hui := hu i hi
    have hvi := hv i hi
    have hwi := hw i hi
    have hti := ht i hi
    have amgm := Real.geom_mean_le_arith_mean4_weighted (w₁ := 2 / 7) (w₂ := 2 / 7) (w₃ := 2 / 7)
      (w₄ := 1 / 7) (p₁ := u i / U) (p₂ := v i / V) (p₃ := w i / W) (p₄ := t i / Tt)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity)
      (by positivity) (by positivity) (by norm_num)
    have heq : (u i / U) ^ (2 / 7 : ℝ) * (v i / V) ^ (2 / 7 : ℝ) * (w i / W) ^ (2 / 7 : ℝ)
        * (t i / Tt) ^ (1 / 7 : ℝ) = 1 / K := by
      rw [Real.div_rpow hui.le hU.le, Real.div_rpow hvi.le hV.le, Real.div_rpow hwi.le hW.le,
        Real.div_rpow hti.le hTt.le]
      have h1 := rpow_product_eq_one hui hvi hwi hti (hprod i hi)
      rw [hK]
      field_simp
      linarith [h1]
    rw [← heq]
    exact amgm
  -- sum over T
  have hsum := Finset.sum_le_sum key
  have hs1 : ∑ i ∈ T, u i / U = 1 := by
    rw [← Finset.sum_div]; exact div_self hU.ne'
  have hs2 : ∑ i ∈ T, v i / V = 1 := by
    rw [← Finset.sum_div]; exact div_self hV.ne'
  have hs3 : ∑ i ∈ T, w i / W = 1 := by
    rw [← Finset.sum_div]; exact div_self hW.ne'
  have hs4 : ∑ i ∈ T, t i / Tt = 1 := by
    rw [← Finset.sum_div]; exact div_self hTt.ne'
  have hrhs : ∑ i ∈ T, (2 / 7 * (u i / U) + 2 / 7 * (v i / V) + 2 / 7 * (w i / W)
      + 1 / 7 * (t i / Tt)) = 1 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs1, hs2, hs3, hs4]
    norm_num
  rw [hrhs, Finset.sum_const, nsmul_eq_mul] at hsum
  -- N / K <= 1, so N <= K
  have hNK : N ≤ K := by
    have : N * (1 / K) ≤ 1 := by simpa [hN] using hsum
    rw [mul_one_div, div_le_one hKpos] at this
    exact this
  -- K^7 = U^2 V^2 W^2 Tt
  have hK7 : K ^ 7 = U ^ 2 * V ^ 2 * W ^ 2 * Tt := by
    have e : ∀ x : ℝ, 0 < x → (x ^ (2 / 7 : ℝ)) ^ 7 = x ^ 2 := by
      intro x hx
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    have e1 : ∀ x : ℝ, 0 < x → (x ^ (1 / 7 : ℝ)) ^ 7 = x := by
      intro x hx
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    rw [hK, mul_pow, mul_pow, mul_pow, e U hU, e V hV, e W hW, e1 Tt hTt]
  have hN7 : N ^ 7 ≤ K ^ 7 := pow_le_pow_left₀ hNpos.le hNK 7
  have hmain : N ^ 7 ≤ (U * V * W) ^ 2 * N ^ 3 := by
    calc N ^ 7 ≤ K ^ 7 := hN7
      _ = (U * V * W) ^ 2 * Tt := by rw [hK7]; ring
      _ ≤ (U * V * W) ^ 2 * N ^ 3 := by
        apply mul_le_mul_of_nonneg_left hT (by positivity)
  have h4 : (N ^ 2) ^ 2 ≤ (U * V * W) ^ 2 := by
    have h3pos : 0 < N ^ 3 := by positivity
    have : N ^ 3 * (N ^ 2) ^ 2 ≤ N ^ 3 * (U * V * W) ^ 2 := by nlinarith [hmain]
    exact le_of_mul_le_mul_left this h3pos
  have hUVW : 0 < U * V * W := by positivity
  exact le_of_sq_le_sq h4 hUVW.le

/-! ### From the analytic core to slice sizes -/

/-- Number of points of `S` whose `g`-image is `x`. -/
noncomputable def cnt {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (g : ι → κ) (x : κ) : ℝ :=
  ((S.filter (fun p => g p = x)).card : ℝ)

theorem cnt_pos {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (g : ι → κ) {p : ι} (hp : p ∈ S) :
    0 < cnt S g (g p) := by
  unfold cnt
  have hm : p ∈ S.filter (fun q => g q = g p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
  exact_mod_cast Finset.card_pos.mpr ⟨p, hm⟩

theorem sum_fiber {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (g : ι → κ) (f : κ → ℝ) :
    ∑ p ∈ S, f (g p) = ∑ x ∈ S.image g, cnt S g x * f x := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := S.image g)
    (fun p hp => Finset.mem_image_of_mem g hp)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])]
  simp [cnt]

theorem sum_cnt {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (g : ι → κ) :
    ∑ x ∈ S.image g, cnt S g x = (S.card : ℝ) := by
  have := Finset.card_eq_sum_card_image g S
  unfold cnt
  exact_mod_cast this.symm

/-- The slice sum `∑_{p ∈ S} cnt(p)^(-1/2)` equals `∑_x sqrt (cnt x)`. -/
theorem sum_inv_sqrt {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (g : ι → κ) :
    ∑ p ∈ S, 1 / Real.sqrt (cnt S g (g p)) = ∑ x ∈ S.image g, Real.sqrt (cnt S g x) := by
  have h := sum_fiber S g (fun x => 1 / Real.sqrt (cnt S g x))
  rw [h]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  have hpos := cnt_pos S g hp
  have hs : 0 < Real.sqrt (cnt S g (g p)) := Real.sqrt_pos.mpr hpos
  field_simp
  exact (Real.sq_sqrt hpos.le).symm

/-- **Theorem H, slice-root product bound.** For a finite set `S ⊂ α × β × γ` with `R` points,
`R² ≤ (∑_x √a_x) (∑_y √a_y) (∑_z √a_z)` where `a_x, a_y, a_z` are the slice sizes along the
three coordinates. -/
theorem slice_sqrt_product {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : Finset (α × β × γ)) :
    (S.card : ℝ) ^ 2 ≤
      (∑ x ∈ S.image (fun p => p.1), Real.sqrt (cnt S (fun p => p.1) x)) *
      (∑ y ∈ S.image (fun p => p.2.1), Real.sqrt (cnt S (fun p => p.2.1) y)) *
      (∑ z ∈ S.image (fun p => p.2.2), Real.sqrt (cnt S (fun p => p.2.2) z)) := by
  set g0 : α × β × γ → α := fun p => p.1 with hg0
  set g1 : α × β × γ → β := fun p => p.2.1 with hg1
  set g2 : α × β × γ → γ := fun p => p.2.2 with hg2
  rw [← sum_inv_sqrt S g0, ← sum_inv_sqrt S g1, ← sum_inv_sqrt S g2]
  apply holder_core S (fun p => 1 / Real.sqrt (cnt S g0 (g0 p)))
    (fun p => 1 / Real.sqrt (cnt S g1 (g1 p))) (fun p => 1 / Real.sqrt (cnt S g2 (g2 p)))
    (fun p => cnt S g0 (g0 p) * cnt S g1 (g1 p) * cnt S g2 (g2 p))
  · intro p hp
    have := Real.sqrt_pos.mpr (cnt_pos S g0 hp)
    positivity
  · intro p hp
    have := Real.sqrt_pos.mpr (cnt_pos S g1 hp)
    positivity
  · intro p hp
    have := Real.sqrt_pos.mpr (cnt_pos S g2 hp)
    positivity
  · intro p hp
    have := cnt_pos S g0 hp
    have := cnt_pos S g1 hp
    have := cnt_pos S g2 hp
    positivity
  · intro p hp
    have h0 := cnt_pos S g0 hp
    have h1 := cnt_pos S g1 hp
    have h2 := cnt_pos S g2 hp
    have e0 := Real.sq_sqrt h0.le
    have e1 := Real.sq_sqrt h1.le
    have e2 := Real.sq_sqrt h2.le
    have s0 := Real.sqrt_pos.mpr h0
    have s1 := Real.sqrt_pos.mpr h1
    have s2 := Real.sqrt_pos.mpr h2
    field_simp
    rw [e0, e1, e2]
  · -- box bound: sum of products of slice sizes is at most R^3
    set A := S.image g0
    set B := S.image g1
    set C := S.image g2
    have hsub : S ⊆ A ×ˢ (B ×ˢ C) := by
      intro p hp
      simp only [Finset.mem_product]
      exact ⟨Finset.mem_image_of_mem g0 hp, Finset.mem_image_of_mem g1 hp,
        Finset.mem_image_of_mem g2 hp⟩
    have hnn : ∀ q ∈ A ×ˢ (B ×ˢ C), q ∉ S →
        0 ≤ cnt S g0 q.1 * cnt S g1 q.2.1 * cnt S g2 q.2.2 := by
      intro q _ _
      unfold cnt
      positivity
    calc ∑ p ∈ S, cnt S g0 (g0 p) * cnt S g1 (g1 p) * cnt S g2 (g2 p)
        ≤ ∑ q ∈ A ×ˢ (B ×ˢ C), cnt S g0 q.1 * cnt S g1 q.2.1 * cnt S g2 q.2.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
      _ = (∑ x ∈ A, cnt S g0 x) * (∑ y ∈ B, cnt S g1 y) * (∑ z ∈ C, cnt S g2 z) := by
          rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_product]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul, Finset.sum_product]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
      _ = (S.card : ℝ) ^ 3 := by
          rw [sum_cnt S g0, sum_cnt S g1, sum_cnt S g2]
          ring

/-- AM-GM step of Theorem H: `x y z ≥ R²` gives `x + y + z ≥ 3 R^(2/3)`. -/
theorem sum_ge_three_rpow {x y z R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hR : 0 ≤ R)
    (h : R ^ 2 ≤ x * y * z) : 3 * R ^ (2 / 3 : ℝ) ≤ x + y + z := by
  have amgm := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1 / 3) (w₂ := 1 / 3) (w₃ := 1 / 3)
    (p₁ := x) (p₂ := y) (p₃ := z) (by norm_num) (by norm_num) (by norm_num) hx hy hz
    (by norm_num)
  have h1 : x ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) * z ^ (1 / 3 : ℝ) = (x * y * z) ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hz, Real.mul_rpow hx hy]
  have h2 : R ^ (2 / 3 : ℝ) = (R ^ 2) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR]
    norm_num
  have h3 : (R ^ 2) ^ (1 / 3 : ℝ) ≤ (x * y * z) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h (by norm_num)
  rw [h1] at amgm
  linarith [amgm, h2, h3]

/-- Planar bound: `sigma_2(a) ≥ 2 √a`, i.e. the two coordinate projections of a planar set with
`a` points have sizes summing to at least `2 √a`. -/
theorem planar_proj_sum {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset (α × β)) :
    2 * Real.sqrt (A.card : ℝ) ≤ ((A.image Prod.fst).card : ℝ) + ((A.image Prod.snd).card : ℝ) := by
  have hsub : A ⊆ (A.image Prod.fst) ×ˢ (A.image Prod.snd) := by
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hc : (A.card : ℝ) ≤ ((A.image Prod.fst).card : ℝ) * ((A.image Prod.snd).card : ℝ) := by
    have := Finset.card_le_card hsub
    rw [Finset.card_product] at this
    exact_mod_cast this
  set a : ℝ := (A.card : ℝ)
  set p : ℝ := ((A.image Prod.fst).card : ℝ)
  set q : ℝ := ((A.image Prod.snd).card : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hs := Real.sq_sqrt ha
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [sq_nonneg (p - q), hs, hc]

end Arrangement.K3HolderCore
