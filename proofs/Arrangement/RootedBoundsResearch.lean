import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Symbolic rooted-layer bounds

This module formalizes parameter-uniform ingredients of the rooted-layer
argument:

* `balPairSum r d` is the minimum of `∑ i, choose (f i) 2` over nonnegative
  integer sequences of length `r` with total `d`, and `BMin k m d` is the exact
  arithmetic lower bound for the second-layer shadow count in `A(m+k,k)`.
  The graph-level incidence identity and simultaneous realization of balanced
  row/column degrees are separate combinatorial statements.
* `o3Slack` records the numerator of the symbolic `(r,p,q)` dual bound for the
  outward boundary of the high part `O3`.
-/

namespace Arrangement
open Finset

/-- Sum of `choose x 2` over the balanced distribution of `d` items into `r`
bins. -/
def balPairSum (r d : ℕ) : ℕ :=
  (d % r) * Nat.choose (d / r + 1) 2 +
    (r - d % r) * Nat.choose (d / r) 2

@[simp] lemma balPairSum_zero (r : ℕ) : balPairSum r 0 = 0 := by
  simp [balPairSum]

lemma choose_succ_two (q : ℕ) : Nat.choose (q + 1) 2 = Nat.choose q 2 + q := by
  have h := Nat.choose_succ_succ q 1
  simp only [Nat.choose_one_right] at h
  rw [Nat.add_comm] at h
  exact h

lemma balPairSum_succ (r d : ℕ) (hr : 0 < r) :
    balPairSum r (d + 1) = balPairSum r d + d / r := by
  let q := d / r
  let s := d % r
  have hd : d = q * r + s := by
    have h := Nat.div_add_mod d r
    rw [Nat.mul_comm r (d / r)] at h
    exact h.symm
  have hs : s < r := Nat.mod_lt d hr
  have hq : d / r = q := rfl
  have hsdef : d % r = s := rfl
  have hchoose := choose_succ_two q
  by_cases hcase : s + 1 < r
  · have hdiv : (d + 1) / r = q := by
      apply Nat.div_eq_of_lt_le
      · omega
      · have hqr : (q + 1) * r = q * r + r := by ring
        rw [hqr]
        omega
    have hmod : (d + 1) % r = s + 1 := by
      have hrewrite : d + 1 = (s + 1) + q * r := by omega
      rw [hrewrite, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcase]
    unfold balPairSum
    rw [hdiv, hmod, hq, hsdef, hchoose]
    have hsr : s + 1 ≤ r := by omega
    have hsub : r - (s + 1) + 1 = r - s := by omega
    -- rewrite r - s as r-(s+1)+1 and ring
    rw [← hsub]
    ring
  · have hse : s + 1 = r := by omega
    have hrewrite : d + 1 = r * (q + 1) := by
      have h1 : d + 1 = q * r + r := by omega
      rw [h1]
      ring
    have hdiv : (d + 1) / r = q + 1 := by
      rw [hrewrite]
      exact Nat.mul_div_right (q + 1) hr
    have hmod : (d + 1) % r = 0 := by
      rw [hrewrite]
      exact Nat.mul_mod_right r (q + 1)
    unfold balPairSum
    rw [hdiv, hmod, hq, hsdef, hchoose]
    have hsub : r - s = 1 := by omega
    simp only [Nat.sub_zero, Nat.zero_mul, zero_add]
    rw [hsub]
    have hsr : s + 1 = r := hse
    rw [← hsr]
    ring

lemma one_le_max_of_sum_succ {r : ℕ} (hr : 0 < r) (f : Fin r → ℕ) (d : ℕ)
    (hsum : ∑ i, f i = d + 1) :
    ∃ i : Fin r, 1 ≤ f i ∧ ∀ j : Fin r, f j ≤ f i := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact ⟨⟨0, hr⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ f hne
  refine ⟨i, ?_, fun j => hmax j (Finset.mem_univ j)⟩
  by_contra hlt
  have hzero : f i = 0 := by omega
  have hall : ∀ j, f j = 0 := by
    intro j
    have := hmax j (Finset.mem_univ j)
    omega
  have hsum0 : ∑ j, f j = 0 := by simp [hall]
  omega

lemma sum_choose2_update {r : ℕ} (f : Fin r → ℕ) (i : Fin r) (v : ℕ) :
    (∑ j, Nat.choose (Function.update f i v j) 2) =
      (∑ j, Nat.choose (f j) 2) - Nat.choose (f i) 2 + Nat.choose v 2 := by
  have hfsum := Finset.add_sum_erase Finset.univ
    (fun j => Nat.choose (f j) 2) (Finset.mem_univ i)
  have husum := Finset.add_sum_erase Finset.univ
    (fun j => Nat.choose (Function.update f i v j) 2) (Finset.mem_univ i)
  have herase :
      (∑ j ∈ Finset.univ.erase i,
        Nat.choose (Function.update f i v j) 2) =
      (∑ j ∈ Finset.univ.erase i, Nat.choose (f j) 2) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [Function.update_of_ne hji]
  rw [Function.update_self, herase] at husum
  have hle : Nat.choose (f i) 2 ≤ ∑ j, Nat.choose (f j) 2 :=
    Finset.single_le_sum (f := fun j => Nat.choose (f j) 2)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma sum_choose2_decrement {r : ℕ} (f : Fin r → ℕ) (i : Fin r)
    (hfi : 1 ≤ f i) :
    (∑ j, Nat.choose (f j) 2) =
      (∑ j, Nat.choose (Function.update f i (f i - 1) j) 2) + (f i - 1) := by
  rw [sum_choose2_update f i (f i - 1)]
  have hchoose : Nat.choose (f i) 2 = Nat.choose (f i - 1) 2 + (f i - 1) := by
    obtain ⟨t, ht⟩ : ∃ t, f i = t + 1 := ⟨f i - 1, by omega⟩
    rw [ht]
    simp [choose_succ_two]
  have hlefi : Nat.choose (f i) 2 ≤ ∑ j, Nat.choose (f j) 2 :=
    Finset.single_le_sum (f := fun j => Nat.choose (f j) 2)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Convexity of `choose · 2`: the balanced distribution minimizes the sum of
pairwise-pair counts over all nonnegative sequences with fixed total. -/
theorem balPairSum_le_sum_choose2 (r d : ℕ) (hr : 0 < r)
    (f : Fin r → ℕ) (hsum : ∑ i, f i = d) :
    balPairSum r d ≤ ∑ i, Nat.choose (f i) 2 := by
  induction d generalizing f with
  | zero =>
      have hzero : ∀ i, f i = 0 := by
        intro i
        have hle : f i ≤ ∑ j, f j :=
          Finset.single_le_sum (f := f) (fun j _ => Nat.zero_le (f j))
            (Finset.mem_univ i)
        omega
      simp [hzero]
  | succ d ih =>
      obtain ⟨i, hfi, hmax⟩ := one_le_max_of_sum_succ hr f d hsum
      let g : Fin r → ℕ := Function.update f i (f i - 1)
      have hgsum : ∑ j, g j = d := by
        have hsum_update : ∑ j, g j = ∑ j, f j - 1 := by
          have hfsum := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
          have hgsum' := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
          have herase :
              (∑ j ∈ Finset.univ.erase i, g j) =
              (∑ j ∈ Finset.univ.erase i, f j) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            dsimp only [g]
            rw [Function.update_of_ne hji]
          have hgi : g i = f i - 1 := by
            dsimp only [g]
            rw [Function.update_self]
          rw [hgi, herase] at hgsum'
          omega
        omega
      have hih := ih g hgsum
      have hdecomp := sum_choose2_decrement f i hfi
      have hbal := balPairSum_succ r d hr
      have hM : d + 1 ≤ r * f i := by
        calc
          d + 1 = ∑ j, f j := hsum.symm
          _ ≤ ∑ _j : Fin r, f i := Finset.sum_le_sum fun j _ => hmax j
          _ = r * f i := by simp [Finset.sum_const]
      have hdivle : d / r ≤ f i - 1 := by
        have hcalc : d = d / r * r + d % r := by
          have h := Nat.div_add_mod d r
          rw [Nat.mul_comm r (d / r)] at h
          exact h.symm
        have hmodlt := Nat.mod_lt d hr
        have hlt : d < r * (f i - 1 + 1) := by
          have : r * (f i - 1 + 1) = r * f i := by
            congr 1
            omega
          omega
        have hrw : (f i - 1 + 1) * r = f i * r := by
          congr 1
          omega
        by_contra hnot
        have hle : f i - 1 + 1 ≤ d / r := by omega
        have hmul : r * (f i - 1 + 1) ≤ r * (d / r) :=
          Nat.mul_le_mul_left r hle
        have hcalc' : d = r * (d / r) + d % r := by
          rw [Nat.mul_comm r (d / r)]
          exact hcalc
        omega
      rw [hbal, hdecomp]
      have hih' : balPairSum r d ≤
          ∑ j, Nat.choose (Function.update f i (f i - 1) j) 2 := by
        simpa [g] using hih
      omega


/-- Explicit balanced distribution: the first `d % r` bins get `d / r + 1`,
the remaining bins get `d / r`. -/
def balVec (r d : ℕ) (i : Fin r) : ℕ :=
  if (i : ℕ) < d % r then d / r + 1 else d / r

lemma balVec_sum (r d : ℕ) (hr : 0 < r) :
    ∑ i : Fin r, balVec r d i = d := by
  let q := d / r
  let s := d % r
  have hs : s < r := Nat.mod_lt d hr
  have hd : d = q * r + s := by
    have h := Nat.div_add_mod d r
    rw [Nat.mul_comm r (d / r)] at h
    exact h.symm
  change (∑ i : Fin r, if (i : ℕ) < s then q + 1 else q) = d
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < s then q + 1 else q) r]
  rw [Finset.sum_ite]
  have hlt : (Finset.range r).filter (fun i : ℕ => i < s) = Finset.range s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨by omega, h⟩
  have hge : (Finset.range r).filter (fun i : ℕ => ¬ i < s) =
      Finset.range r \ Finset.range s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
  have hcard : (Finset.range r \ Finset.range s).card = r - s := by
    have hsubset : Finset.range s ⊆ Finset.range r := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    rw [Finset.card_sdiff]
    rw [Finset.inter_comm, Finset.inter_eq_right.mpr hsubset]
    simp
  rw [hlt, hge, Finset.sum_const, Finset.sum_const]
  simp only [Finset.card_range, nsmul_eq_mul, hcard]
  have hsr : s ≤ r := le_of_lt hs
  have hsub : r - s + s = r := Nat.sub_add_cancel hsr
  calc
    s * (q + 1) + (r - s) * q = s * q + s + (r - s) * q := by ring
    _ = (r - s) * q + s * q + s := by ring
    _ = ((r - s) + s) * q + s := by rw [Nat.add_mul]
    _ = r * q + s := by rw [hsub]
    _ = q * r + s := by rw [Nat.mul_comm r q]
    _ = d := hd.symm

lemma balVec_sum_choose2 (r d : ℕ) (hr : 0 < r) :
    (∑ i : Fin r, Nat.choose (balVec r d i) 2) = balPairSum r d := by
  let q := d / r
  let s := d % r
  have hs : s < r := Nat.mod_lt d hr
  change (∑ i : Fin r, Nat.choose
    (if (i : ℕ) < s then q + 1 else q) 2) = balPairSum r d
  have hfun : (fun i : Fin r => Nat.choose
      (if (i : ℕ) < s then q + 1 else q) 2) =
      (fun i : Fin r => if (i : ℕ) < s then
        Nat.choose (q + 1) 2 else Nat.choose q 2) := by
    funext i
    split_ifs <;> rfl
  rw [hfun, Fin.sum_univ_eq_sum_range
    (fun i => if i < s then Nat.choose (q + 1) 2 else Nat.choose q 2) r]
  rw [Finset.sum_ite]
  have hlt : (Finset.range r).filter (fun i : ℕ => i < s) = Finset.range s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by omega, h⟩
  have hge : (Finset.range r).filter (fun i : ℕ => ¬ i < s) =
      Finset.range r \ Finset.range s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
  have hcard : (Finset.range r \ Finset.range s).card = r - s := by
    have hsubset : Finset.range s ⊆ Finset.range r := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    rw [Finset.card_sdiff]
    rw [Finset.inter_comm, Finset.inter_eq_right.mpr hsubset]
    simp
  rw [hlt, hge, Finset.sum_const, Finset.sum_const, hcard]
  simp only [nsmul_eq_mul, Finset.card_range]
  unfold balPairSum
  change s * Nat.choose (q + 1) 2 + (r - s) * Nat.choose q 2 =
    s * Nat.choose (d / r + 1) 2 + (r - d % r) * Nat.choose (d / r) 2
  rfl

/-- Closed-form arithmetic lower bound for the second-layer shadow of a
`d`-set of root-neighbours in `A(m+k,k)`. -/
def BMin (k m d : ℕ) : ℕ :=
  d * (k - 1) * m - Nat.choose d 2 + balPairSum k d + balPairSum m d

/-- The balanced lower bound for the rooted `L_1 -> L_2` shadow incidence
formula. -/
theorem bMin_le_of_rowcol (k m d : ℕ) (hk : 0 < k) (hm : 0 < m)
    (f : Fin k → ℕ) (g : Fin m → ℕ)
    (hf : ∑ i, f i = d) (hg : ∑ j, g j = d) :
    BMin k m d ≤
      d * (k - 1) * m - Nat.choose d 2 +
        (∑ i, Nat.choose (f i) 2) + (∑ j, Nat.choose (g j) 2) := by
  unfold BMin
  have h1 := balPairSum_le_sum_choose2 k d hk f hf
  have h2 := balPairSum_le_sum_choose2 m d hm g hg
  omega

/-- Balanced row/column data attains `BMin`. -/
theorem BMin_eq_of_balanced (k m d : ℕ) (hk : 0 < k) (hm : 0 < m) :
    BMin k m d =
      d * (k - 1) * m - Nat.choose d 2 +
        (∑ i : Fin k, Nat.choose (balVec k d i) 2) +
        (∑ j : Fin m, Nat.choose (balVec m d j) 2) := by
  unfold BMin
  rw [balVec_sum_choose2 k d hk, balVec_sum_choose2 m d hm]


lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

lemma int_consecutive_mul_nonneg (z : ℤ) : 0 ≤ z * (z - 1) := by
  by_cases h : 0 ≤ z
  · by_cases h1 : 1 ≤ z
    · exact mul_nonneg h (by omega)
    · have hz : z = 0 := by omega
      subst z
      simp
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

lemma int_consecutive_succ_mul_nonneg (z : ℤ) : 0 ≤ z * (z + 1) := by
  by_cases h : 0 ≤ z
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

lemma two_mul_choose_two_int (n : ℕ) :
    2 * (Nat.choose n 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  by_cases hn : n = 0
  · subst n
    simp
  · have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have h := congrArg (fun x : ℕ => (x : ℤ)) (two_mul_choose_two n)
    push_cast at h
    rw [Nat.cast_sub h1] at h
    push_cast at h
    ring_nf at h ⊢
    exact h

/-- Elementary boundary-degree inequality:
`(r-1)*t - choose t 2 ≤ choose r 2` for every `r ≥ 2` and every degree `t`. -/
lemma degree_quad_le_choose2 (r t : ℕ) (hr : 2 ≤ r) :
    (r - 1) * t - Nat.choose t 2 ≤ Nat.choose r 2 := by
  by_cases hle : Nat.choose t 2 ≤ (r - 1) * t
  · have hcast : (((r - 1) * t - Nat.choose t 2 : ℕ) : ℤ) =
        (((r : ℤ) - 1) * (t : ℤ) - (Nat.choose t 2 : ℤ)) := by
      have hrcast : (((r - 1 : ℕ) : ℤ)) = (r : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r)]
        simp
      rw [Nat.cast_sub hle, Nat.cast_mul, hrcast]
    have hdr : ((r : ℤ) - 1) * (t : ℤ) - (Nat.choose t 2 : ℤ) ≤
        (Nat.choose r 2 : ℤ) := by
      have ht := two_mul_choose_two_int t
      have hrr := two_mul_choose_two_int r
      have hprod : 0 ≤ ((r : ℤ) - (t : ℤ)) * ((r : ℤ) - (t : ℤ) - 1) :=
        int_consecutive_mul_nonneg ((r : ℤ) - (t : ℤ))
      nlinarith
    have hgoal : ((((r - 1) * t - Nat.choose t 2 : ℕ) : ℤ)) ≤
        ((Nat.choose r 2 : ℕ) : ℤ) := by
      rw [hcast]
      exact hdr
    exact_mod_cast hgoal
  · have hzero : (r - 1) * t - Nat.choose t 2 = 0 := by
      exact Nat.sub_eq_zero_of_le (by omega)
    rw [hzero]
    exact Nat.zero_le _

/-- Swap-plus-high boundary inequality:
`p + (r-1)*b - choose (1+b) 2 ≤ choose r 2`
for `r ≥ 2` and `1 ≤ p ≤ r - 1`. -/
lemma swap_high_boundary_le (r p b : ℕ) (hr : 2 ≤ r) (hp1 : 1 ≤ p)
    (hp2 : p ≤ r - 1) :
    p + ((r - 1) * b - Nat.choose (1 + b) 2) ≤ Nat.choose r 2 := by
  have hchoose : Nat.choose (1 + b) 2 = Nat.choose b 2 + b := by
    simpa [Nat.add_comm] using choose_succ_two b
  by_cases hreq : r = 2
  · subst r
    have hp_eq : p = 1 := by omega
    subst p
    have hb : b ≤ Nat.choose (1 + b) 2 := by rw [hchoose]; omega
    have hzero : (2 - 1) * b - Nat.choose (1 + b) 2 = 0 := by
      apply Nat.sub_eq_zero_of_le
      simpa using hb
    have hzero' : b - Nat.choose (1 + b) 2 = 0 := by simpa using hzero
    have htarget : 1 + (b - Nat.choose (1 + b) 2) ≤ Nat.choose 2 2 := by
      rw [hzero']
      norm_num
    simpa using htarget
  · have hr3 : 3 ≤ r := by omega
    have hbase0 := degree_quad_le_choose2 (r - 1) b (by omega)
    have hr2 : r - 1 - 1 = r - 2 := by omega
    have hbase : (r - 2) * b - Nat.choose b 2 ≤ Nat.choose (r - 1) 2 := by
      simpa [hr2] using hbase0
    have hrr : Nat.choose r 2 = Nat.choose (r - 1) 2 + (r - 1) := by
      obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
      simp [choose_succ_two]
    by_cases hle : Nat.choose b 2 + b ≤ (r - 1) * b
    · have hle2 : Nat.choose b 2 ≤ (r - 2) * b := by
        have hsub : (r - 1) * b = (r - 2) * b + b := by
          have hcalc : r - 1 = (r - 2) + 1 := by omega
          rw [hcalc, Nat.add_mul, Nat.one_mul]
        omega
      have hsubeq : (r - 1) * b - (Nat.choose b 2 + b) =
          (r - 2) * b - Nat.choose b 2 := by
        have hsub : (r - 1) * b = (r - 2) * b + b := by
          have hcalc : r - 1 = (r - 2) + 1 := by omega
          rw [hcalc, Nat.add_mul, Nat.one_mul]
        omega
      rw [hchoose, hsubeq]
      omega
    · have hzero : (r - 1) * b - Nat.choose (1 + b) 2 = 0 := by
        rw [hchoose]
        omega
      rw [hzero]
      have hch : 1 ≤ Nat.choose r 2 := Nat.choose_pos hr
      omega

/-- Swap-internal inequality:
`p*α - choose α 2 ≤ (p+1-q)*α + choose q 2`
for `1 ≤ q ≤ p + 1`. -/
lemma swap_internal_le (p q α : ℕ) (_hq1 : 1 ≤ q) (hq2 : q ≤ p + 1) :
    p * α - Nat.choose α 2 ≤ (p + 1 - q) * α + Nat.choose q 2 := by
  by_cases hle : Nat.choose α 2 ≤ p * α
  · -- compare casts in ℤ; difference is (α-q)(α-q+1)/2 ≥ 0
    have hcastL : ((p * α - Nat.choose α 2 : ℕ) : ℤ) =
        (p : ℤ) * (α : ℤ) - (Nat.choose α 2 : ℤ) := by
      rw [Nat.cast_sub hle]
      push_cast
      ring
    have hcastR : (((p + 1 - q) * α + Nat.choose q 2 : ℕ) : ℤ) =
        (((p : ℤ) + 1 - (q : ℤ)) * (α : ℤ) + (Nat.choose q 2 : ℤ)) := by
      have hpq : q ≤ p + 1 := hq2
      have hsubcast : ((p + 1 - q : ℕ) : ℤ) = (p : ℤ) + 1 - (q : ℤ) := by
        rw [Nat.cast_sub hpq]
        push_cast
        ring
      rw [Nat.cast_add, Nat.cast_mul, hsubcast]
    have hint : (p : ℤ) * (α : ℤ) - (Nat.choose α 2 : ℤ) ≤
        (((p : ℤ) + 1 - (q : ℤ)) * (α : ℤ) + (Nat.choose q 2 : ℤ)) := by
      have hα := two_mul_choose_two_int α
      have hq' := two_mul_choose_two_int q
      have hprod : 0 ≤ ((α : ℤ) - (q : ℤ)) * ((α : ℤ) - (q : ℤ) + 1) :=
        int_consecutive_succ_mul_nonneg ((α : ℤ) - (q : ℤ))
      nlinarith
    have hgoal : ((p * α - Nat.choose α 2 : ℕ) : ℤ) ≤
        (((p + 1 - q) * α + Nat.choose q 2 : ℕ) : ℤ) := by
      rw [hcastL, hcastR]
      exact hint
    exact_mod_cast hgoal
  · have hzero : p * α - Nat.choose α 2 = 0 :=
      Nat.sub_eq_zero_of_le (by omega)
    rw [hzero]
    exact Nat.zero_le _

/-- The codegree constant `max(m - 1, 2)`. -/
def cCod (m : ℕ) : ℤ := max ((m : ℤ) - 1) 2

/-- Numerator of the symbolic `(r,p,q)` dual bound for `|∂_H O3|`. -/
def o3Num (m k l h r p q : ℕ) : ℤ :=
  (p : ℤ) * (((k : ℤ) - 2) * (m : ℤ)) * (l : ℤ)
    + ((r : ℤ) - 1) * ((k : ℤ) * (m : ℤ) - 3) * (h : ℤ)
    - cCod m * ((l : ℤ) * (h : ℤ) +
        (h : ℤ) * ((h : ℤ) - 1) / 2)
    - (h : ℤ) * ((r : ℤ) * ((r : ℤ) - 1) / 2)
    - (((p : ℤ) + 1 - (q : ℤ)) * (h : ℤ))
    - (l : ℤ) * ((q : ℤ) * ((q : ℤ) - 1) / 2)

/-- Integral ceiling lower bound from `o3Num / choose r 2`. -/
def o3CeilLower (m k l h r p q : ℕ) : ℤ :=
  - ((-(o3Num m k l h r p q)) / (Nat.choose r 2 : ℤ))

lemma o3CeilLower_le_iff (m k l h r p q : ℕ) (B : ℕ) (hr : 2 ≤ r) :
    o3CeilLower m k l h r p q ≤ (B : ℤ) ↔
      o3Num m k l h r p q ≤ (Nat.choose r 2 : ℤ) * (B : ℤ) := by
  unfold o3CeilLower
  have hden : (0 : ℤ) < (Nat.choose r 2 : ℤ) := by
    exact_mod_cast Nat.choose_pos hr
  have hdiv := Int.le_ediv_iff_mul_le (a := -(B : ℤ))
    (b := -(o3Num m k l h r p q)) (c := (Nat.choose r 2 : ℤ)) hden
  constructor
  · intro hle
    have h1 : -(B : ℤ) ≤ (-(o3Num m k l h r p q)) / (Nat.choose r 2 : ℤ) := by
      omega
    have h2 := hdiv.mp h1
    nlinarith
  · intro hle
    have h1 : -(B : ℤ) ≤ (-(o3Num m k l h r p q)) / (Nat.choose r 2 : ℤ) := by
      apply hdiv.mpr
      nlinarith
    omega

/-- If the summed dual inequality `o3Num ≤ choose r 2 * B` holds, then the
integral symbolic lower bound `o3CeilLower` is at most the boundary size `B`. -/
theorem o3_symbolic_bound (m k l h r p q B : ℕ) (hr : 2 ≤ r)
    (hdual : o3Num m k l h r p q ≤ (Nat.choose r 2 : ℤ) * (B : ℤ)) :
    o3CeilLower m k l h r p q ≤ (B : ℤ) :=
  (o3CeilLower_le_iff m k l h r p q B hr).2 hdual

-- Regression checks for the worked instances appearing in the proof notes.
example : BMin 4 5 5 = 66 := by decide
example : BMin 4 5 8 = 99 := by decide
example : BMin 4 5 20 = 180 := by decide
example : o3CeilLower 5 4 4 6 4 3 2 = 37 := by decide
example : o3CeilLower 5 4 5 21 8 7 5 = 32 := by decide

end Arrangement
