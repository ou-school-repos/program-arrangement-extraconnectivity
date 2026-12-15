import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Parameterized rooted-layer arithmetic

These are the integer inequalities used to replace the finite `O3` dual
tables. They isolate the quadratic binomial estimates from the graph
incidence argument, so the latter can be proved once for arbitrary `m,k`.
-/

namespace Arrangement

private lemma two_mul_choose_two (b : ℕ) :
    2 * Nat.choose b 2 = b * (b - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_mul_pred_self b with ⟨c, hc⟩
  rw [hc]
  have hdiv : (c + c) / 2 = c := by omega
  rw [hdiv]
  omega

/-- For every integer degree `b`, the concave quadratic contribution is at
most `choose r 2`. This is the high-only boundary-vertex inequality used in
the symbolic `O3` bound. -/
theorem linear_choose_two_le (r b : ℕ) (hr : 2 ≤ r) :
    (r - 1) * b ≤ Nat.choose b 2 + Nat.choose r 2 := by
  by_cases hb0 : b = 0
  · simp [hb0]
  have hb1 : 1 ≤ b := by omega
  have hbd : b - 1 + 1 = b := Nat.sub_add_cancel hb1
  have hrd : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
  have hB := two_mul_choose_two b
  have hR := two_mul_choose_two r
  by_cases hbr : b < r
  · have hquad : 0 ≤ (r - b : ℤ) * (r - 1 - b) := by
      have h1 : 0 ≤ (r - b : ℤ) := by omega
      have h2 : 0 ≤ (r - 1 - b : ℤ) := by omega
      exact mul_nonneg h1 h2
    have hdouble : 2 * ((r - 1) * b) ≤
        2 * (Nat.choose b 2 + Nat.choose r 2) := by
      rw [mul_add, hB, hR]
      nlinarith [hquad, hbd, hrd]
    exact Nat.le_of_mul_le_mul_left hdouble (by norm_num)
  · have hbr : r ≤ b := by omega
    have hquad : 0 ≤ (b - r : ℤ) * (b - (r - 1)) := by
      have h1 : 0 ≤ (b - r : ℤ) := by omega
      have h2 : 0 ≤ (b - (r - 1) : ℤ) := by omega
      exact mul_nonneg h1 h2
    have hdouble : 2 * ((r - 1) * b) ≤
        2 * (Nat.choose b 2 + Nat.choose r 2) := by
      rw [mul_add, hB, hR]
      nlinarith [hquad, hbd, hrd]
    exact Nat.le_of_mul_le_mul_left hdouble (by norm_num)

/-- The corresponding estimate for a boundary vertex adjacent to one swap
vertex and `b` high vertices. The parameter `p` is the swap coefficient. -/
theorem swap_linear_choose_two_le (r p b : ℕ) (hr : 2 ≤ r)
    (hp : p ≤ r - 1) :
    p + (r - 2) * b ≤ Nat.choose (b + 1) 2 + Nat.choose r 2 := by
  have hcb : Nat.choose (b + 1) 2 = Nat.choose b 2 + b := by
    calc
      Nat.choose (b + 1) 2 = Nat.choose b 1 + Nat.choose b 2 :=
        Nat.choose_succ_succ b 1
      _ = Nat.choose b 2 + b := by simp [Nat.choose_one_right, add_comm]
  have hcr : Nat.choose r 2 = Nat.choose (r - 1) 2 + (r - 1) := by
    have hrd : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
    calc
      Nat.choose r 2 = Nat.choose (r - 1 + 1) 2 := by rw [hrd]
      _ = Nat.choose (r - 1) 1 + Nat.choose (r - 1) 2 :=
        Nat.choose_succ_succ (r - 1) 1
      _ = Nat.choose (r - 1) 2 + (r - 1) := by
        simp [Nat.choose_one_right, add_comm]
  have hbase : (r - 2) * b ≤ Nat.choose b 2 + Nat.choose (r - 1) 2 := by
    by_cases hr3 : 3 ≤ r
    · have h := linear_choose_two_le (r - 1) b (by omega)
      simpa [Nat.sub_sub] using h
    · have hr2 : r = 2 := by omega
      simp [hr2]
  omega

/-- Tangent-line form of discrete convexity for `choose x 2`. This is the
one-coordinate inequality whose sum gives the exact balanced row/column
collision minimum. -/
theorem choose_two_tangent (x q : ℕ) :
    q * x ≤ Nat.choose x 2 + Nat.choose (q + 1) 2 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hxpos : 1 ≤ x := by omega
  have hxd : x - 1 + 1 = x := Nat.sub_add_cancel hxpos
  have hX := two_mul_choose_two x
  have hQ := two_mul_choose_two (q + 1)
  simp at hQ
  by_cases hx : x ≤ q
  · have hquad : 0 ≤ (q - x : ℤ) * (q + 1 - x) :=
      mul_nonneg (by omega) (by omega)
    have hdouble : 2 * (q * x) ≤
        2 * (Nat.choose x 2 + Nat.choose (q + 1) 2) := by
      rw [Nat.mul_add, hX, hQ]
      nlinarith [hquad, hxd]
    exact Nat.le_of_mul_le_mul_left hdouble (by norm_num)
  · have hx' : q + 1 ≤ x := by omega
    have hquad : 0 ≤ (x - q : ℤ) * (x - (q + 1)) :=
      mul_nonneg (by omega) (by omega)
    have hdouble : 2 * (q * x) ≤
        2 * (Nat.choose x 2 + Nat.choose (q + 1) 2) := by
      rw [Nat.mul_add, hX, hQ]
      nlinarith [hquad, hxd]
    exact Nat.le_of_mul_le_mul_left hdouble (by norm_num)

/-- Summing the tangent inequality gives the balanced-binomial lower bound
for any `r` nonnegative row (or column) counts with total `d`. The expression
is the closed form `q*d - r*choose(q+1,2)`, where `q = d / r`; rewriting it
with `d % r` gives the usual balanced floor/ceiling formula. -/
def balancedChooseLower (r d : ℕ) : ℕ :=
  d / r * d - r * Nat.choose (d / r + 1) 2

theorem sum_choose_two_ge_balanced {r : ℕ} (f : Fin r → ℕ) (d : ℕ)
    (hsum : (∑ i : Fin r, f i) = d) :
    balancedChooseLower r d ≤ ∑ i : Fin r, Nat.choose (f i) 2 := by
  let q := d / r
  have htangent : ∀ i : Fin r,
      q * f i ≤ Nat.choose (f i) 2 + Nat.choose (q + 1) 2 := by
    intro i
    exact choose_two_tangent (f i) q
  have hsum' : q * d ≤
      (∑ i : Fin r, Nat.choose (f i) 2) + r * Nat.choose (q + 1) 2 := by
    calc
      q * d = ∑ i : Fin r, q * f i := by rw [← hsum, Finset.mul_sum]
      _ ≤ ∑ i : Fin r, (Nat.choose (f i) 2 + Nat.choose (q + 1) 2) :=
        Finset.sum_le_sum (fun i _ => htangent i)
      _ = (∑ i : Fin r, Nat.choose (f i) 2) + r * Nat.choose (q + 1) 2 := by
        simp [Finset.sum_add_distrib]
  dsimp [balancedChooseLower, q]
  exact Nat.sub_le_iff_le_add.mpr hsum'

/-- The quotient/remainder expression for the balanced sum of `choose x 2`.
The quotient part contributes `r - d % r` entries of size `d / r`; the
remainder contributes `d % r` entries of size one larger. -/
def balancedChooseFormula (r d : ℕ) : ℕ :=
  (r - d % r) * Nat.choose (d / r) 2 +
    (d % r) * Nat.choose (d / r + 1) 2

theorem balancedChooseFormula_add_remainderTerm (r d : ℕ) (hr : 0 < r) :
    balancedChooseFormula r d + r * Nat.choose (d / r + 1) 2 =
      (d / r) * d := by
  let q := d / r
  let t := d % r
  have hdiv : t + r * q = d := by
    dsimp [q, t]
    exact Nat.mod_add_div d r
  have ht : t ≤ r := Nat.le_of_lt (Nat.mod_lt d hr)
  have hsub : r - t + t = r := Nat.sub_add_cancel ht
  by_cases hq0 : q = 0
  · simp [balancedChooseFormula, q, hq0]
  have hqpos : 1 ≤ q := by
    have hrle : r ≤ d := by
      by_contra h
      have hdlt : d < r := Nat.lt_of_not_ge h
      have hzero : d / r = 0 := (Nat.div_eq_zero_iff).2 (Or.inr hdlt)
      exact hq0 (by simpa [q] using hzero)
    dsimp [q]
    exact Nat.div_pos hrle (by omega)
  have hqpred : q - 1 + 1 = q := Nat.sub_add_cancel hqpos
  have hq : 2 * Nat.choose q 2 = q * (q - 1) := two_mul_choose_two q
  have hrec : Nat.choose (q + 1) 2 = Nat.choose q 2 + q := by
    calc
      Nat.choose (q + 1) 2 = Nat.choose q 1 + Nat.choose q 2 :=
        Nat.choose_succ_succ q 1
      _ = Nat.choose q 2 + q := by simp [Nat.choose_one_right, add_comm]
  have hqmul := congrArg (fun z : ℕ => r * z) hq
  have hdivmul := congrArg (fun z : ℕ => q * z) hdiv
  change (r - t) * Nat.choose q 2 + t * Nat.choose (q + 1) 2 +
    r * Nat.choose (q + 1) 2 = q * d
  nlinarith [hsub, hqpred, hqmul, hdivmul, hrec]

/-- Exact balanced floor/ceiling lower bound for a sum of pair counts. -/
theorem sum_choose_two_ge_balanced_formula {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℕ) (d : ℕ) (hsum : (∑ i : Fin r, f i) = d) :
    balancedChooseFormula r d ≤ ∑ i : Fin r, Nat.choose (f i) 2 := by
  have hsum' := sum_choose_two_ge_balanced f d hsum
  have hidentity := balancedChooseFormula_add_remainderTerm r d hr
  dsimp [balancedChooseLower] at hsum'
  omega

end Arrangement
