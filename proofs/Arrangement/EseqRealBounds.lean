import Arrangement.KUniformSlope
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Arrangement
open Real Finset

noncomputable section

/-- Natural-log ratio form of the scalar function
`h(t) = (1+t) log₂(1+t) - t log₂ t - 2 t` on `[0,1]`. -/
def hNat (t : ℝ) : ℝ :=
  ((1 + t) * Real.log (1 + t) - t * Real.log t - 2 * t * Real.log 2) / Real.log 2

def hScalar (t : ℝ) : ℝ :=
  (1 + t) * Real.logb 2 (1 + t) - t * Real.logb 2 t - 2 * t

lemma hScalar_eq_hNat (t : ℝ) : hScalar t = hNat t := by
  have hlog2 : Real.log 2 ≠ 0 :=
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  unfold hScalar hNat Real.logb
  field_simp [hlog2]

lemma continuous_mul_logb2 : Continuous (fun x : ℝ => x * Real.logb 2 x) := by
  have h : (fun x : ℝ => x * Real.logb 2 x) =
      fun x => (x * Real.log x) / Real.log 2 := by
    funext x; unfold Real.logb; ring
  rw [h]
  exact Real.continuous_mul_log.div_const _

lemma continuousOn_hScalar : ContinuousOn hScalar (Set.Icc 0 1) := by
  have h1 : ContinuousOn (fun x : ℝ => x * Real.logb 2 x) (Set.Icc 0 1) :=
    continuous_mul_logb2.continuousOn
  have hcont1 : Continuous (fun x : ℝ => 1 + x) :=
    continuous_const.add continuous_id
  have h2 : ContinuousOn (fun x : ℝ => Real.logb 2 (1 + x)) (Set.Icc 0 1) := by
    apply ContinuousOn.logb
    · exact hcont1.continuousOn
    · intro x hx
      have : 0 ≤ x := hx.1
      linarith
  have h3 : ContinuousOn (fun x : ℝ => (1 + x) * Real.logb 2 (1 + x)) (Set.Icc 0 1) := by
    apply ContinuousOn.mul
    · exact hcont1.continuousOn
    · exact h2
  have h4 : ContinuousOn (fun x : ℝ => 2 * x) (Set.Icc 0 1) := by fun_prop
  unfold hScalar
  exact (h3.sub h1).sub h4

lemma hasDerivAt_mul_logb2 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => y * Real.logb 2 y)
      ((Real.log x + 1) / Real.log 2) x := by
  have hlog2 : Real.log 2 ≠ 0 := by
    exact (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have h : (fun y : ℝ => y * Real.logb 2 y) =
      fun y => (y * Real.log y) / Real.log 2 := by
    funext y; unfold Real.logb; ring
  rw [h]
  exact (Real.hasDerivAt_mul_log hx).div_const _

lemma deriv_hScalar {x : ℝ} (hx0 : 0 < x) :
    deriv hScalar x = Real.logb 2 ((1 + x) / x) - 2 := by
  have hx : x ≠ 0 := hx0.ne'
  have hx1 : 1 + x ≠ 0 := by positivity
  have hlog2 : Real.log 2 ≠ 0 := by
    exact (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have hcomp : HasDerivAt (fun y : ℝ => (1 + y) * Real.logb 2 (1 + y))
      ((Real.log (1 + x) + 1) / Real.log 2) x := by
    have hd := (hasDerivAt_mul_logb2 hx1).comp x ((hasDerivAt_id x).const_add 1)
    -- derivative value is (log(1+x)+1)/log2 * 1
    convert hd using 1
    · ext y; simp
    · ring
  have h1 := hasDerivAt_mul_logb2 hx
  have hlin : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have hd : HasDerivAt hScalar
      (((Real.log (1 + x) + 1) / Real.log 2) -
        ((Real.log x + 1) / Real.log 2) - 2) x := by
    unfold hScalar
    exact (hcomp.sub h1).sub hlin
  rw [hd.deriv]
  have hlogb : Real.logb 2 ((1 + x) / x) =
      (Real.log (1 + x) - Real.log x) / Real.log 2 := by
    rw [Real.logb, Real.log_div (by positivity) hx]
  rw [hlogb]
  field_simp [hlog2]
  ring

lemma hScalar_zero : hScalar 0 = 0 := by
  simp [hScalar]

lemma logb_two_two : Real.logb 2 (2 : ℝ) = 1 := by
  unfold Real.logb
  field_simp [(Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

lemma logb_two_one : Real.logb 2 (1 : ℝ) = 0 := by
  simp [Real.logb]

lemma logb_two_four : Real.logb 2 (4 : ℝ) = 2 := by
  unfold Real.logb
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h4]
  field_simp [(Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

lemma hScalar_one : hScalar 1 = 0 := by
  unfold hScalar
  rw [show (1 + (1 : ℝ)) = 2 by norm_num, logb_two_two, logb_two_one]
  ring

lemma hScalar_third : hScalar (1 / 3) = 2 - Real.logb 2 3 := by
  unfold hScalar
  have h1 : (1 + (1 / 3 : ℝ)) = 4 / 3 := by norm_num
  have h2 : (1 / 3 : ℝ) = 3⁻¹ := by norm_num
  rw [h1, h2, Real.logb_inv 2 3]
  have hlogb4 : Real.logb 2 (4 / 3 : ℝ) = 2 - Real.logb 2 3 := by
    unfold Real.logb
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [Real.log_div (by norm_num) (by norm_num), hlog4]
    have hlog2 : Real.log 2 ≠ 0 :=
      (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    field_simp [hlog2]
  rw [hlogb4]
  ring

lemma logb_two_div_sign_left {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 3) :
    0 ≤ deriv hScalar x := by
  rw [deriv_hScalar hx0]
  have hratio : (4 : ℝ) ≤ (1 + x) / x := by
    have : 4 * x ≤ 1 + x := by nlinarith
    exact (le_div_iff₀ hx0).mpr (by linarith)
  have hlogb : Real.logb 2 4 ≤ Real.logb 2 ((1 + x) / x) :=
    Real.logb_le_logb_of_le (b := 2) (by norm_num : (1:ℝ) < 2)
      (by norm_num) hratio
  rw [logb_two_four] at hlogb
  linarith

lemma logb_two_div_sign_right {x : ℝ} (hx0 : 0 < x) (hx : 1 / 3 ≤ x) :
    deriv hScalar x ≤ 0 := by
  rw [deriv_hScalar hx0]
  have hratio : (1 + x) / x ≤ 4 := by
    have : 1 + x ≤ 4 * x := by nlinarith
    exact (div_le_iff₀ hx0).mpr (by linarith)
  have hlogb : Real.logb 2 ((1 + x) / x) ≤ Real.logb 2 (4 : ℝ) :=
    Real.logb_le_logb_of_le (b := 2) (by norm_num : (1:ℝ) < 2)
      (by positivity) hratio
  rw [logb_two_four] at hlogb
  linarith

lemma differentiableOn_hScalar {a b : ℝ} (ha : 0 ≤ a) (_hb : b ≤ 1) :
    DifferentiableOn ℝ hScalar (Set.Ioo a b) := by
  intro x hx
  have hxpos : 0 < x := lt_of_le_of_lt ha hx.1
  have hx1 : 1 + x ≠ 0 := by positivity
  have hxne : x ≠ 0 := hxpos.ne'
  have hlog2 : Real.log 2 ≠ 0 := by
    exact (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have hcomp : HasDerivAt (fun y : ℝ => (1 + y) * Real.logb 2 (1 + y))
      ((Real.log (1 + x) + 1) / Real.log 2) x := by
    have hd := (hasDerivAt_mul_logb2 hx1).comp x ((hasDerivAt_id x).const_add 1)
    convert hd using 1
    · ext y; simp
    · ring
  have h1 := hasDerivAt_mul_logb2 hxne
  have hlin : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have hd : HasDerivAt hScalar
      (((Real.log (1 + x) + 1) / Real.log 2) -
        ((Real.log x + 1) / Real.log 2) - 2) x := by
    unfold hScalar
    exact (hcomp.sub h1).sub hlin
  exact hd.differentiableAt.differentiableWithinAt


lemma two_rpow_le_three : (2 : ℝ) ^ ((79 : ℝ) / 50) ≤ 3 := by
  have hpow50 : (((2 : ℝ) ^ ((79 : ℝ) / 50)) ^ 50) = (2 : ℝ) ^ 79 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hle : (((2 : ℝ) ^ ((79 : ℝ) / 50)) ^ 50) ≤ (3 : ℝ) ^ 50 := by
    rw [hpow50]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : (50:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 3) hle

lemma logb_two_three_ge : (79 / 50 : ℝ) ≤ Real.logb 2 3 := by
  unfold Real.logb
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ hlog2pos]
  have hlogpow : Real.log ((2 : ℝ) ^ ((79 : ℝ) / 50)) = ((79 : ℝ) / 50) * Real.log 2 := by
    rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  have hlelog : Real.log ((2 : ℝ) ^ ((79 : ℝ) / 50)) ≤ Real.log 3 := by
    apply Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _)
    exact two_rpow_le_three
  rw [hlogpow] at hlelog
  exact hlelog

lemma hScalar_mono_left :
    MonotoneOn hScalar (Set.Icc 0 (1 / 3)) := by
  refine monotoneOn_of_deriv_nonneg (D := Set.Icc (0:ℝ) (1 / 3))
    (convex_Icc _ _) ?_ ?_ ?_
  · exact continuousOn_hScalar.mono (Set.Icc_subset_Icc_right (by norm_num))
  · rw [interior_Icc]
    exact @differentiableOn_hScalar (0:ℝ) ((1:ℝ)/3)
      (show (0:ℝ) ≤ 0 by norm_num) (show ((1:ℝ)/3) ≤ 1 by norm_num)
  · rw [interior_Icc]
    intro x hx
    exact logb_two_div_sign_left hx.1 (le_of_lt hx.2)

lemma hScalar_anti_right :
    AntitoneOn hScalar (Set.Icc (1 / 3) 1) := by
  refine antitoneOn_of_deriv_nonpos (D := Set.Icc (1/3:ℝ) 1)
    (convex_Icc _ _) ?_ ?_ ?_
  · exact continuousOn_hScalar.mono (Set.Icc_subset_Icc_left (by norm_num))
  · rw [interior_Icc]
    exact @differentiableOn_hScalar ((1:ℝ)/3) (1:ℝ)
      (show (0:ℝ) ≤ (1:ℝ)/3 by norm_num) le_rfl
  · rw [interior_Icc]
    intro x hx
    exact logb_two_div_sign_right (lt_trans (show (0:ℝ) < 1/3 by norm_num) hx.1)
      (le_of_lt hx.1)

lemma hScalar_third_le : hScalar (1 / 3) ≤ (21 : ℝ) / 50 := by
  rw [hScalar_third]
  have h := logb_two_three_ge
  linarith

lemma hScalar_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ hScalar t := by
  by_cases hle : t ≤ 1 / 3
  · have hm := hScalar_mono_left (Set.left_mem_Icc.mpr (by norm_num))
      (show t ∈ Set.Icc (0 : ℝ) (1 / 3) from ⟨ht0, hle⟩) ht0
    have h0 : hScalar 0 = 0 := hScalar_zero
    linarith
  · have ht3 : (1 / 3 : ℝ) ≤ t := le_of_lt (lt_of_not_ge hle)
    have ha := hScalar_anti_right
      (show t ∈ Set.Icc (1 / 3 : ℝ) 1 from ⟨ht3, ht1⟩)
      (show (1 : ℝ) ∈ Set.Icc (1 / 3 : ℝ) 1 from ⟨by norm_num, le_rfl⟩)
      ht1
    have h1 : hScalar 1 = 0 := hScalar_one
    linarith

lemma hScalar_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    hScalar t ≤ (21 : ℝ) / 50 := by
  have hle3 := hScalar_third_le
  by_cases hle : t ≤ 1 / 3
  · have hm := hScalar_mono_left
      (show t ∈ Set.Icc (0 : ℝ) (1 / 3) from ⟨ht0, hle⟩)
      (show (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) from ⟨by norm_num, le_rfl⟩)
      hle
    linarith
  · have ht3 : (1 / 3 : ℝ) ≤ t := le_of_lt (lt_of_not_ge hle)
    have ha := hScalar_anti_right
      (show (1 / 3 : ℝ) ∈ Set.Icc (1 / 3 : ℝ) 1 from ⟨le_rfl, by norm_num⟩)
      (show t ∈ Set.Icc (1 / 3 : ℝ) 1 from ⟨ht3, ht1⟩)
      ht3
    linarith

lemma logb_two_pow (m : ℕ) : Real.logb 2 ((2 : ℝ) ^ m) = (m : ℝ) := by
  unfold Real.logb
  rw [Real.log_pow]
  have hlog2 : Real.log 2 ≠ 0 :=
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  field_simp [hlog2]

lemma upper_step (m r : ℕ) (hr : r < 2 ^ m)
    (hEr : (E_seq r : ℝ) ≤ (r : ℝ) * Real.logb 2 (r : ℝ) / 2) :
    (E_seq (2 ^ m + r) : ℝ) ≤
      ((2 ^ m + r : ℕ) : ℝ) * Real.logb 2 ((2 ^ m + r : ℕ) : ℝ) / 2 := by
  classical
  have hsplit : E_seq (2 ^ m + r) = E_seq (2 ^ m) + E_seq r + r :=
    E_two_pow_add' m r (Nat.le_of_lt hr)
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hrw : 2 ^ m + 0 = 2 ^ m := by omega
    have hcast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by norm_num
    rw [hrw, hcast, logb_two_pow]
    have hpow : 2 * E_seq (2 ^ m) = m * 2 ^ m := E_seq_pow m
    have hpowR : (2 : ℝ) * (E_seq (2 ^ m) : ℝ) = (m : ℝ) * (2 : ℝ) ^ m := by
      exact_mod_cast hpow
    nlinarith
  · have hPpos_nat : 0 < 2 ^ m := pow_pos (by norm_num) m
    have hPpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    let P : ℝ := (2 : ℝ) ^ m
    let t : ℝ := (r : ℝ) / P
    have hP_def : P = (2 : ℝ) ^ m := rfl
    have htpos : 0 < t := by
      dsimp [t]
      positivity
    have htlt1 : t < 1 := by
      dsimp [t, P]
      rw [div_lt_one hPpos]
      exact_mod_cast hr
    have hPt : P * t = (r : ℝ) := by
      dsimp [t]
      exact mul_div_cancel₀ (r : ℝ) hPpos.ne'
    have hlogP : Real.logb 2 P = (m : ℝ) := by
      dsimp [P]
      exact logb_two_pow m
    have hlogr : Real.logb 2 (r : ℝ) = (m : ℝ) + Real.logb 2 t := by
      have hr_eq : (r : ℝ) = P * t := by rw [hPt]
      rw [hr_eq, Real.logb_mul (b := 2) hPpos.ne' htpos.ne', hlogP]
    have h1tpos : 0 < 1 + t := by linarith
    have hlog1t : Real.logb 2 (1 + t) = Real.logb 2 (1 + t) := rfl
    have hn_eq : ((2 ^ m + r : ℕ) : ℝ) = P * (1 + t) := by
      dsimp [P, t]
      push_cast
      field_simp [hPpos.ne']
    have hlogn : Real.logb 2 ((2 ^ m + r : ℕ) : ℝ) =
        (m : ℝ) + Real.logb 2 (1 + t) := by
      rw [hn_eq, Real.logb_mul (b := 2) hPpos.ne' h1tpos.ne', hlogP]
    have hpow : 2 * E_seq (2 ^ m) = m * 2 ^ m := E_seq_pow m
    have hpowR : (2 : ℝ) * (E_seq (2 ^ m) : ℝ) = (m : ℝ) * P := by
      dsimp [P]
      exact_mod_cast hpow
    have ht0 : 0 ≤ t := htpos.le
    have ht1 : t ≤ 1 := htlt1.le
    have hh := hScalar_nonneg ht0 ht1
    have hPh : 0 ≤ P * hScalar t := mul_nonneg hPpos.le hh
    unfold hScalar at hPh
    have hEr' : (E_seq r : ℝ) ≤ (r : ℝ) * ((m : ℝ) + Real.logb 2 t) / 2 := by
      have := hEr
      rwa [hlogr] at this
    rw [← hPt] at hEr'
    rw [hsplit, hlogn, hn_eq]
    push_cast
    nlinarith [hEr', hpowR, hPt, hPh, hPpos]

lemma lower_step (m r : ℕ) (hr : r < 2 ^ m)
    (hEr : (r : ℝ) * Real.logb 2 (r : ℝ) / 2 - (21 : ℝ) / 100 * (r : ℝ) ≤
      (E_seq r : ℝ)) :
    ((2 ^ m + r : ℕ) : ℝ) * Real.logb 2 ((2 ^ m + r : ℕ) : ℝ) / 2 -
        (21 : ℝ) / 100 * ((2 ^ m + r : ℕ) : ℝ) ≤
      (E_seq (2 ^ m + r) : ℝ) := by
  classical
  have hsplit : E_seq (2 ^ m + r) = E_seq (2 ^ m) + E_seq r + r :=
    E_two_pow_add' m r (Nat.le_of_lt hr)
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hrw : 2 ^ m + 0 = 2 ^ m := by omega
    have hcast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by norm_num
    rw [hrw, hcast, logb_two_pow]
    have hpow : 2 * E_seq (2 ^ m) = m * 2 ^ m := E_seq_pow m
    have hpowR : (2 : ℝ) * (E_seq (2 ^ m) : ℝ) = (m : ℝ) * (2 : ℝ) ^ m := by
      exact_mod_cast hpow
    have hPpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    norm_num
    nlinarith
  · have hPpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    let P : ℝ := (2 : ℝ) ^ m
    let t : ℝ := (r : ℝ) / P
    have htpos : 0 < t := by
      dsimp [t]
      positivity
    have htlt1 : t < 1 := by
      dsimp [t, P]
      rw [div_lt_one hPpos]
      exact_mod_cast hr
    have hPt : P * t = (r : ℝ) := by
      dsimp [t]
      exact mul_div_cancel₀ (r : ℝ) hPpos.ne'
    have hlogP : Real.logb 2 P = (m : ℝ) := by
      dsimp [P]
      exact logb_two_pow m
    have hlogr : Real.logb 2 (r : ℝ) = (m : ℝ) + Real.logb 2 t := by
      have hr_eq : (r : ℝ) = P * t := by rw [hPt]
      rw [hr_eq, Real.logb_mul (b := 2) hPpos.ne' htpos.ne', hlogP]
    have h1tpos : 0 < 1 + t := by linarith
    have hn_eq : ((2 ^ m + r : ℕ) : ℝ) = P * (1 + t) := by
      dsimp [P, t]
      push_cast
      field_simp [hPpos.ne']
    have hlogn : Real.logb 2 ((2 ^ m + r : ℕ) : ℝ) =
        (m : ℝ) + Real.logb 2 (1 + t) := by
      rw [hn_eq, Real.logb_mul (b := 2) hPpos.ne' h1tpos.ne', hlogP]
    have hpow : 2 * E_seq (2 ^ m) = m * 2 ^ m := E_seq_pow m
    have hpowR : (2 : ℝ) * (E_seq (2 ^ m) : ℝ) = (m : ℝ) * P := by
      dsimp [P]
      exact_mod_cast hpow
    have ht0 : 0 ≤ t := htpos.le
    have ht1 : t ≤ 1 := htlt1.le
    have hh := hScalar_le ht0 ht1
    have hPh : 0 ≤ P * ((21 : ℝ) / 50 - hScalar t) := by
      apply mul_nonneg hPpos.le
      linarith
    unfold hScalar at hPh
    have hEr' : (r : ℝ) * ((m : ℝ) + Real.logb 2 t) / 2 -
        (21 : ℝ) / 100 * (r : ℝ) ≤ (E_seq r : ℝ) := by
      have := hEr
      rwa [hlogr] at this
    rw [← hPt] at hEr'
    rw [hsplit, hlogn, hn_eq]
    push_cast
    nlinarith [hEr', hpowR, hPt, hPh, hPpos]

theorem E_seq_upper_real (R : ℕ) :
    (E_seq R : ℝ) ≤ (R : ℝ) * Real.logb 2 (R : ℝ) / 2 := by
  induction R using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp [E_seq]
    · have hn0 : n ≠ 0 := by omega
      have hspec := (Nat.log2_eq_iff hn0).mp (rfl : Nat.log2 n = Nat.log2 n)
      set m := Nat.log2 n with hm
      obtain ⟨hle, hlt⟩ := hspec
      have hm_eq : m = Nat.log2 n := rfl
      let r := n - 2 ^ m
      have hrlt : r < 2 ^ m := by
        have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
          rw [pow_succ]; ring
        omega
      have heq : 2 ^ m + r = n := by omega
      have hrn : r < n := by
        have hpos : 0 < 2 ^ m := pow_pos (by norm_num) m
        omega
      have hstep := upper_step m r hrlt (ih r hrn)
      rwa [heq] at hstep

theorem E_seq_lower_real (R : ℕ) :
    (R : ℝ) * Real.logb 2 (R : ℝ) / 2 - (21 : ℝ) / 100 * (R : ℝ) ≤
      (E_seq R : ℝ) := by
  induction R using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp [E_seq]
    · have hn0 : n ≠ 0 := by omega
      have hspec := (Nat.log2_eq_iff hn0).mp (rfl : Nat.log2 n = Nat.log2 n)
      set m := Nat.log2 n with hm
      obtain ⟨hle, hlt⟩ := hspec
      let r := n - 2 ^ m
      have hrlt : r < 2 ^ m := by
        have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
          rw [pow_succ]; ring
        omega
      have heq : 2 ^ m + r = n := by omega
      have hrn : r < n := by
        have hpos : 0 < 2 ^ m := pow_pos (by norm_num) m
        omega
      have hstep := lower_step m r hrlt (ih r hrn)
      rwa [heq] at hstep

end

end Arrangement
