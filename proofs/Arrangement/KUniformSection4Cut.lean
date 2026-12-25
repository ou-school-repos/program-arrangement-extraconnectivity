import Arrangement.KUniformSection4Merge

/-!
# Section 4: cutting claim and largest-projection lemma (Lemma 7)
-/

namespace Arrangement

open Finset Classical

noncomputable section

/-! ## Chain-box estimates for `σ_d` -/

lemma sigma_box_face_le {d s i : ℕ} (hi : i < d) :
    boxSigma d s i ≤ d * ((s + 1) ^ i * s ^ (d - i - 1)) := by
  rcases i with _ | j
  · simp [boxSigma]
  · unfold boxSigma
    have hjd : j + 1 < d := by omega
    have hpos : 1 ≤ d - (j + 1) := by omega
    have hpow_s : s ^ (d - (j + 1)) =
        s ^ (d - (j + 1) - 1) * s := by
      have he : d - (j + 1) = (d - (j + 1) - 1) + 1 :=
        (Nat.sub_add_cancel hpos).symm
      conv_lhs => rw [he, pow_succ]
    have hpow_s1 : (s + 1) ^ (j + 1) =
        (s + 1) * (s + 1) ^ j := by rw [pow_succ']
    have hfirst : (s + 1) ^ (j + 1 - 1) * s ^ (d - (j + 1)) =
        s * ((s + 1) ^ j * s ^ (d - (j + 1) - 1)) := by
      rw [show j + 1 - 1 = j by omega, hpow_s]
      ring
    have hF : (s + 1) ^ (j + 1) * s ^ (d - (j + 1) - 1) =
        (s + 1) * ((s + 1) ^ j * s ^ (d - (j + 1) - 1)) := by
      rw [hpow_s1]
      ring
    have hterm1 : (j + 1) * (s + 1) ^ (j + 1 - 1) * s ^ (d - (j + 1)) ≤
        (j + 1) * ((s + 1) ^ (j + 1) * s ^ (d - (j + 1) - 1)) := by
      rw [mul_assoc, hfirst, hF]
      have hsle : s * ((s + 1) ^ j * s ^ (d - (j + 1) - 1)) ≤
          (s + 1) * ((s + 1) ^ j * s ^ (d - (j + 1) - 1)) :=
        Nat.mul_le_mul_right _ (Nat.le_succ s)
      exact Nat.mul_le_mul_left (j + 1) hsle
    have hterm2 : (d - (j + 1)) * (s + 1) ^ (j + 1) * s ^ (d - (j + 1) - 1) =
        (d - (j + 1)) * ((s + 1) ^ (j + 1) * s ^ (d - (j + 1) - 1)) := by
      rw [mul_assoc]
    rw [hterm2]
    calc (j + 1) * (s + 1) ^ (j + 1 - 1) * s ^ (d - (j + 1)) +
          (d - (j + 1)) * ((s + 1) ^ (j + 1) * s ^ (d - (j + 1) - 1))
        ≤ (j + 1) * ((s + 1) ^ (j + 1) * s ^ (d - (j + 1) - 1)) +
          (d - (j + 1)) * ((s + 1) ^ (j + 1) * s ^ (d - (j + 1) - 1)) :=
          Nat.add_le_add_right hterm1 _
      _ = d * ((s + 1) ^ (j + 1) * s ^ (d - (j + 1) - 1)) := by
          rw [← Nat.add_mul]
          congr 1
          omega

/-- `σ_d` of the next closed box `chainSize d (t+1)` is at most `d` times the
box face `B(s+1)/s²`, in real form. -/
lemma sigma_next_chain_le {d t : ℕ} (hd : 2 ≤ d)
    (hs : 1 ≤ t / d) (hi : t % d < d) :
    (sigma d (chainSize d (t + 1)) : ℝ) ≤
      (d : ℝ) * ((chainSize d t : ℝ) * ((t / d : ℕ) + 1 : ℝ) /
        ((t / d : ℕ) : ℝ) ^ 2) := by
  set s := t / d
  set i := t % d
  have ht_eq : t = d * s + i := (Nat.div_add_mod t d).symm
  have hdpos : 0 < d := by omega
  have hsreal : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hspos : (0 : ℝ) < (s : ℝ) := by linarith
  have hsne : (s : ℝ) ≠ 0 := ne_of_gt hspos
  have hB : chainSize d t = (s + 1) ^ i * s ^ (d - i) := by
    conv_lhs => rw [ht_eq]
    exact chainSize_eq hdpos hi
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hi1 | hi1
  · have ht1 : t + 1 = d * s + (i + 1) := by omega
    have hB' : chainSize d (t + 1) = (s + 1) ^ (i + 1) * s ^ (d - (i + 1)) := by
      conv_lhs => rw [ht1]
      exact chainSize_eq hdpos hi1
    have hsig : sigma d (chainSize d (t + 1)) = boxSigma d s (i + 1) := by
      rw [hB']
      have h := sigma_closed_box (d := d) (s := s) (j := i + 1) (by omega) hi1 hs
      rw [← ht1, hB'] at h
      exact h
    have hbox := sigma_box_face_le (d := d) (s := s) (i := i + 1) hi1
    have hcast : (sigma d (chainSize d (t + 1)) : ℝ) ≤
        (d : ℝ) * (((s + 1) ^ (i + 1) * s ^ (d - (i + 1) - 1) : ℕ) : ℝ) := by
      rw [hsig]
      exact_mod_cast hbox
    have hface : (((s + 1) ^ (i + 1) * s ^ (d - (i + 1) - 1) : ℕ) : ℝ) ≤
        ((chainSize d t : ℝ) * ((s : ℕ) + 1 : ℝ) / ((s : ℕ) : ℝ) ^ 2) := by
      rw [hB]
      push_cast
      have hExp : d - i = (d - (i + 1) - 1) + 2 := by omega
      have hpow : (s : ℝ) ^ (d - i) =
          (s : ℝ) ^ (d - (i + 1) - 1) * (s : ℝ) ^ 2 := by
        rw [hExp, pow_add]
      rw [hpow]
      field_simp [hsne]
      have heq : ((s : ℝ) + 1) ^ (i + 1) =
          ((s : ℝ) + 1) ^ i * ((s : ℝ) + 1) := by rw [pow_succ]
      rw [heq]
      have hpow_nonneg : (0 : ℝ) ≤ ((s : ℝ) + 1) ^ i := by positivity
      have hspow_nonneg : (0 : ℝ) ≤ (s : ℝ) ^ (d - (i + 1) - 1) := by positivity
      nlinarith [mul_nonneg hpow_nonneg hspow_nonneg]
    refine le_trans hcast ?_
    exact mul_le_mul_of_nonneg_left hface (by positivity)
  · have hid : i = d - 1 := by omega
    have hB : chainSize d t = (s + 1) ^ (d - 1) * s := by
      rw [hB, hid]
      have hsub : d - (d - 1) = 1 := by omega
      rw [hsub, pow_one]
    have ht1 : t + 1 = d * (s + 1) + 0 := by
      rw [ht_eq, hid, Nat.mul_succ]; omega
    have hB' : chainSize d (t + 1) = (s + 1) ^ d := by
      conv_lhs => rw [ht1]
      simpa using chainSize_eq (n := d) (s := s + 1) (i := 0) hdpos (by omega)
    have hbox := sigma_box_face_le (d := d) (s := s + 1) (i := 0) (by omega)
    simp only [pow_zero, one_mul, Nat.sub_zero] at hbox
    have hsig : sigma d (chainSize d (t + 1)) = boxSigma d (s + 1) 0 := by
      rw [hB']
      have h := sigma_closed_box (d := d) (s := s + 1) (j := 0) (by omega) (by omega) (by omega)
      rw [show d * (s + 1) + 0 = t + 1 by omega, hB'] at h
      exact h
    have hcast : (sigma d (chainSize d (t + 1)) : ℝ) ≤
        (d : ℝ) * (((s + 1) ^ (d - 1) : ℕ) : ℝ) := by
      rw [hsig]
      exact_mod_cast hbox
    have hface : (((s + 1) ^ (d - 1) : ℕ) : ℝ) ≤
        ((chainSize d t : ℝ) * ((s : ℕ) + 1 : ℝ) / ((s : ℕ) : ℝ) ^ 2) := by
      rw [hB]
      push_cast
      field_simp [hsne]
      have hpow_nonneg : (0 : ℝ) ≤ ((s : ℝ) + 1) ^ (d - 1) := by positivity
      have hspow_nonneg : (0 : ℝ) ≤ (s : ℝ) ^ (d - 2) := by positivity
      nlinarith [hpow_nonneg, hspow_nonneg, hsreal]
    refine le_trans hcast ?_
    exact mul_le_mul_of_nonneg_left hface (by positivity)

lemma chainSize_next_le_pow {d t : ℕ} (hd : 2 ≤ d)
    (hi : t % d < d) :
    chainSize d (t + 1) ≤ (t / d + 1) ^ d := by
  set s := t / d
  set i := t % d
  have ht_eq : t = d * s + i := (Nat.div_add_mod t d).symm
  have hdpos : 0 < d := by omega
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hi1 | hi1
  · have ht1 : t + 1 = d * s + (i + 1) := by omega
    have hB' : chainSize d (t + 1) = (s + 1) ^ (i + 1) * s ^ (d - (i + 1)) := by
      conv_lhs => rw [ht1]
      exact chainSize_eq hdpos hi1
    rw [hB']
    have hlepow : s ^ (d - (i + 1)) ≤ (s + 1) ^ (d - (i + 1)) :=
      Nat.pow_le_pow_left (Nat.le_succ s) _
    calc (s + 1) ^ (i + 1) * s ^ (d - (i + 1))
        ≤ (s + 1) ^ (i + 1) * (s + 1) ^ (d - (i + 1)) :=
          Nat.mul_le_mul_left _ hlepow
      _ = (s + 1) ^ ((i + 1) + (d - (i + 1))) := by rw [← pow_add]
      _ = (s + 1) ^ d := by congr 1; omega
  · have hid : i = d - 1 := by omega
    have ht1 : t + 1 = d * (s + 1) + 0 := by
      rw [ht_eq, hid, Nat.mul_succ]; omega
    have hB' : chainSize d (t + 1) = (s + 1) ^ d := by
      conv_lhs => rw [ht1]
      simpa using chainSize_eq (n := d) (s := s + 1) (i := 0) hdpos (by omega)
    rw [hB']

/-- An optimal `A`-set in dimension `d ≥ 2` has a coordinate with projection at
most `1.24 A / u`, whenever `u ≥ 10` and `u^d < A`. -/
lemma exists_opt_small_projection {d A : ℕ} (hd : 2 ≤ d) {u : ℝ} (hu : 10 ≤ u)
    (hAu : u ^ d < (A : ℝ)) :
    ∃ (W : Finset (ArrVertex (d * A) d)) (c : Fin d),
      W.card = A ∧ sum_unique_roots W = sigma d A ∧
      (unique_roots c W : ℝ) ≤ (124 / 100 : ℝ) * (A : ℝ) / u := by
  classical
  have hdpow_ge : (100 : ℝ) ≤ u ^ d := by
    have h2 : (2 : ℕ) ≤ d := hd
    have hu2 : (100 : ℝ) ≤ u ^ 2 := by nlinarith [hu, show (0 : ℝ) ≤ u by linarith]
    have hpowmono : u ^ 2 ≤ u ^ d := by
      have hu0 : (0 : ℝ) ≤ u := by linarith
      exact pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ u) h2
    linarith
  have hA1 : 1 ≤ A := by
    have hApos : (0 : ℝ) < (A : ℝ) := by linarith
    exact_mod_cast (by exact_mod_cast hApos : 0 < A)
  obtain ⟨Q, hcard, hdef, -, -, -⟩ := Fam_all (n := d * A) hA1 d (by omega) le_rfl
  set W := Q A with hW
  have hWcard : W.card = A := hcard A le_rfl
  have hWU : sum_unique_roots W = sigma d A := by
    have hdW : Claims.PaperLevel.defect W = cube d A := by
      simpa [hW] using hdef A le_rfl
    unfold Claims.PaperLevel.defect at hdW
    unfold cube at hdW
    rw [hWcard] at hdW
    have hsig := sigma_le_sum_unique_roots W
    have hUle := sum_unique_roots_le_card_mul W
    rw [hWcard] at hsig hUle
    have hmul : A * d = d * A := Nat.mul_comm A d
    omega
  -- choose a coordinate minimizing the projection cardinality
  have hun : (Finset.univ : Finset (Fin d)).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨c, -, hcmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Fin d)) (fun p => unique_roots p W) hun
  refine ⟨W, c, hWcard, hWU, ?_⟩
  set r := unique_roots c W
  have hdr : d * r ≤ sigma d A := by
    rw [← hWU, sum_unique_roots_eq_sum]
    calc d * unique_roots c W = ∑ _p : Fin d, unique_roots c W := by simp
      _ ≤ ∑ p : Fin d, unique_roots p W :=
          Finset.sum_le_sum (fun p _ => hcmin p (Finset.mem_univ _))
  -- chain-box upper bound on `sigma d A`
  have hdpos : 0 < d := by omega
  set t := chainIdx d A
  obtain ⟨htd, hBle, hAlt⟩ := chainIdx_spec hdpos hA1
  set s := t / d
  set i := t % d
  have ht_eq : t = d * s + i := (Nat.div_add_mod t d).symm
  have hi : i < d := Nat.mod_lt _ hdpos
  have hs : 1 ≤ s := by
    rw [Nat.le_div_iff_mul_le hdpos]
    simpa [t] using htd
  have hnextpow : chainSize d (t + 1) ≤ (s + 1) ^ d :=
    chainSize_next_le_pow hd (by simpa [s, t] using hi)
  have hA_lt_pow : (A : ℝ) < ((s : ℝ) + 1) ^ d := by
    have hlt : A < (s + 1) ^ d := lt_of_lt_of_le (by simpa [t] using hAlt) hnextpow
    have hcast : (A : ℝ) < ((s + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hlt
    push_cast at hcast
    exact hcast
  have hu_lt_s1 : u < (s : ℝ) + 1 := by
    have hpowlt : u ^ d < (((s : ℝ) + 1)) ^ d := lt_trans hAu hA_lt_pow
    exact lt_of_pow_lt_pow_left₀ d (by positivity) hpowlt
  have hs10 : 10 ≤ s := by
    have h9 : (9 : ℝ) < (s : ℝ) := by linarith
    have h9n : 9 < s := by exact_mod_cast h9
    omega
  have hsreal : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  have hspos : (0 : ℝ) < (s : ℝ) := by linarith
  have hsig_bound : (sigma d A : ℝ) ≤
      (d : ℝ) * ((chainSize d t : ℝ) * ((s : ℕ) + 1 : ℝ) / ((s : ℕ) : ℝ) ^ 2) := by
    calc (sigma d A : ℝ)
        ≤ (sigma d (chainSize d (t + 1)) : ℝ) := by
          exact_mod_cast Arrangement.sigma_mono d (le_of_lt (by simpa [t] using hAlt))
      _ ≤ _ := sigma_next_chain_le hd
          (by simpa [s, t] using hs) (by simpa [s, t] using hi)
  have hB_to_u : (chainSize d t : ℝ) * ((s : ℕ) + 1 : ℝ) / ((s : ℕ) : ℝ) ^ 2 ≤
      (124 / 100 : ℝ) * (A : ℝ) / u := by
    have hBleR : (chainSize d t : ℝ) ≤ (A : ℝ) := by exact_mod_cast hBle
    have hratio_le : (((s : ℝ) + 1) / (s : ℝ)) ^ 2 ≤ (121 / 100 : ℝ) := by
      have h1s : (1 : ℝ) / (s : ℝ) ≤ 1 / 10 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]
        exact_mod_cast hs10
      have hratio : ((s : ℝ) + 1) / (s : ℝ) ≤ (11 / 10 : ℝ) := by
        have : ((s : ℝ) + 1) / (s : ℝ) = 1 + 1 / (s : ℝ) := by
          field_simp [ne_of_gt hspos]
        rw [this]
        linarith
      have hnonneg : (0 : ℝ) ≤ ((s : ℝ) + 1) / (s : ℝ) := by positivity
      nlinarith [hratio, hnonneg]
    have hinv : (1 : ℝ) / ((s : ℝ) + 1) ≤ 1 / u := by
      rw [one_div_le_one_div (by positivity) (by linarith)]
      linarith [hu_lt_s1]
    have hEq : (chainSize d t : ℝ) * ((s : ℕ) + 1 : ℝ) / ((s : ℕ) : ℝ) ^ 2 =
        (chainSize d t : ℝ) * ((((s : ℝ) + 1) / (s : ℝ)) ^ 2) / ((s : ℝ) + 1) := by
      have hs1ne : (s : ℝ) + 1 ≠ 0 := by positivity
      field_simp [ne_of_gt hspos, hs1ne]
    rw [hEq]
    have hfactor_nonneg : (0 : ℝ) ≤ (((s : ℝ) + 1) / (s : ℝ)) ^ 2 := by positivity
    calc (chainSize d t : ℝ) * (((s : ℝ) + 1) / (s : ℝ)) ^ 2 / ((s : ℝ) + 1)
        ≤ (A : ℝ) * (((s : ℝ) + 1) / (s : ℝ)) ^ 2 / ((s : ℝ) + 1) := by
          have h1 : (chainSize d t : ℝ) * (((s : ℝ) + 1) / (s : ℝ)) ^ 2 ≤
              (A : ℝ) * (((s : ℝ) + 1) / (s : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hBleR hfactor_nonneg
          exact div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ (A : ℝ) * (121 / 100) / ((s : ℝ) + 1) := by
          have hA0 : (0 : ℝ) ≤ (A : ℝ) := by positivity
          have h2 : (A : ℝ) * (((s : ℝ) + 1) / (s : ℝ)) ^ 2 ≤
              (A : ℝ) * (121 / 100) := mul_le_mul_of_nonneg_left hratio_le hA0
          exact div_le_div_of_nonneg_right h2 (by positivity)
      _ ≤ (A : ℝ) * (121 / 100) * (1 / u) := by
          have hmul := mul_le_mul_of_nonneg_left hinv
            (mul_nonneg (by positivity : (0 : ℝ) ≤ (A : ℝ)) (by norm_num : (0 : ℝ) ≤ 121 / 100))
          calc (A : ℝ) * (121 / 100) / ((s : ℝ) + 1)
              = (A : ℝ) * (121 / 100) * (1 / ((s : ℝ) + 1)) := by ring
            _ ≤ (A : ℝ) * (121 / 100) * (1 / u) := hmul
      _ ≤ (124 / 100 : ℝ) * (A : ℝ) / u := by
          have hA0 : (0 : ℝ) ≤ (A : ℝ) := by positivity
          have hcoef : (A : ℝ) * (121 / 100) * (1 / u) =
              (121 / 100 : ℝ) * (A : ℝ) / u := by ring
          rw [hcoef]
          have hu0 : 0 < u := by linarith
          have hcoefle : (121 / 100 : ℝ) ≤ (124 / 100 : ℝ) := by norm_num
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoefle hA0) (le_of_lt hu0)
  have hr_bound : (r : ℝ) ≤ (124 / 100 : ℝ) * (A : ℝ) / u := by
    have hdrR : (d : ℝ) * (r : ℝ) ≤ (sigma d A : ℝ) := by exact_mod_cast hdr
    have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
    have hr_le_sig : (r : ℝ) ≤ (sigma d A : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdposR]
      linarith [hdrR]
    have hsig_div : (sigma d A : ℝ) / (d : ℝ) ≤
        (chainSize d t : ℝ) * ((s : ℕ) + 1 : ℝ) / ((s : ℕ) : ℝ) ^ 2 := by
      rw [div_le_iff₀ hdposR]
      have := hsig_bound
      -- multiply both sides by d? hsig_bound already `σ ≤ d * X`
      linarith
    exact le_trans hr_le_sig (le_trans hsig_div hB_to_u)
  simpa [r] using hr_bound


/-! ## Splitting a set by one coordinate symbol block -/

lemma unique_roots_subset {n d : ℕ} (p : Fin d) {X Y : Finset (ArrVertex n d)}
    (hXY : X ⊆ Y) : unique_roots p X ≤ unique_roots p Y := by
  unfold unique_roots
  exact Finset.card_le_card (Finset.image_subset_image hXY)

lemma sum_unique_roots_filter_le {n d : ℕ} (W : Finset (ArrVertex n d))
    (c : Fin d) (L : Finset (Fin n)) :
    let WL := W.filter (fun v => v.1 c ∈ L)
    let WR := W.filter (fun v => ¬ v.1 c ∈ L)
    sum_unique_roots WL + sum_unique_roots WR ≤
      sum_unique_roots W + unique_roots c W := by
  classical
  intro WL WR
  have hWLsub : WL ⊆ W := Finset.filter_subset _ _
  have hWRsub : WR ⊆ W := Finset.filter_subset _ _
  have hterm : ∀ p : Fin d,
      unique_roots p WL + unique_roots p WR ≤
        unique_roots p W + (if p = c then unique_roots c W else 0) := by
    intro p
    by_cases hpc : p = c
    · subst p
      have h1 := unique_roots_subset c hWLsub
      have h2 := unique_roots_subset c hWRsub
      rw [ite_eq_left rfl]
      omega
    · rw [ite_eq_right hpc]
      have hpart : WL ∪ WR = W := by
        ext v
        constructor
        · intro hv
          rcases Finset.mem_union.mp hv with hvL | hvR
          · exact (Finset.mem_filter.mp hvL).1
          · exact (Finset.mem_filter.mp hvR).1
        · intro hv
          by_cases hvc : v.1 c ∈ L
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hvc⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hvc⟩)
      have hdisj : Disjoint (WL.image (fun v => drop_pos v p))
          (WR.image (fun v => drop_pos v p)) := by
        rw [Finset.disjoint_left]
        intro y hyL hyR
        obtain ⟨v, hvWL, rfl⟩ := Finset.mem_image.mp hyL
        obtain ⟨w, hwWR, hw_eq⟩ := Finset.mem_image.mp hyR
        have hvL : v.1 c ∈ L := (Finset.mem_filter.mp hvWL).2
        have hwR : w.1 c ∉ L := (Finset.mem_filter.mp hwWR).2
        let q : {x : Fin d // x ≠ p} := ⟨c, fun h => hpc h.symm⟩
        have hval' : w.1 c = v.1 c := by
          have := congrFun hw_eq q
          simpa [drop_pos, q] using this
        exact hwR (hval'.symm ▸ hvL)
      have hunion_img : (WL.image (fun v => drop_pos v p)) ∪
          (WR.image (fun v => drop_pos v p)) =
          W.image (fun v => drop_pos v p) := by
        rw [← Finset.image_union, hpart]
      unfold unique_roots
      rw [← hunion_img, Finset.card_union_of_disjoint hdisj]
      omega
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hterm p)
  rw [sum_unique_roots_eq_sum, sum_unique_roots_eq_sum, sum_unique_roots_eq_sum]
  rw [← Finset.sum_add_distrib]
  calc ∑ p : Fin d, (unique_roots p WL + unique_roots p WR)
      ≤ ∑ p : Fin d, (unique_roots p W + (if p = c then unique_roots c W else 0)) := hsum
    _ = (∑ p : Fin d, unique_roots p W) +
          ∑ p : Fin d, (if p = c then unique_roots c W else 0) := by
        rw [Finset.sum_add_distrib]
    _ = (∑ p : Fin d, unique_roots p W) + unique_roots c W := by
        congr 1
        rw [Finset.sum_ite_eq' Finset.univ c]
        simp

lemma card_filter_mem_eq_sum {n d : ℕ} (W : Finset (ArrVertex n d))
    (c : Fin d) (L : Finset (Fin n)) :
    (W.filter (fun v => v.1 c ∈ L)).card =
      ∑ s ∈ L, (W.filter (fun v => v.1 c = s)).card := by
  induction L using Finset.induction_on with
  | empty => simp
  | insert s L hs ih =>
      have hdisj : Disjoint (W.filter (fun v => v.1 c = s))
          (W.filter (fun v => v.1 c ∈ L)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have hvs : v.1 c = s := (Finset.mem_filter.mp hv1).2
        have hmem : v.1 c ∈ L := (Finset.mem_filter.mp hv2).2
        exact hs (hvs ▸ hmem)
      have hset : W.filter (fun v => v.1 c ∈ insert s L) =
          (W.filter (fun v => v.1 c = s)) ∪
            (W.filter (fun v => v.1 c ∈ L)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨hv, hvc | hvc⟩
          · exact Or.inl ⟨hv, hvc⟩
          · exact Or.inr ⟨hv, hvc⟩
        · rintro (⟨hv, hvc⟩ | ⟨hv, hvc⟩)
          · exact ⟨hv, Or.inl hvc⟩
          · exact ⟨hv, Or.inr hvc⟩
      rw [hset, Finset.card_union_of_disjoint hdisj, ih, Finset.sum_insert hs]

lemma layer_card_le_unique_roots {n d : ℕ} (W : Finset (ArrVertex n d))
    (c : Fin d) (s : Fin n) :
    (W.filter (fun v => v.1 c = s)).card ≤ unique_roots c W := by
  let X := W.filter (fun v => v.1 c = s)
  have hXsub : X ⊆ W := Finset.filter_subset _ _
  have himg_le : (X.image (fun v => drop_pos v c)).card ≤ unique_roots c W := by
    unfold unique_roots
    exact Finset.card_le_card (Finset.image_subset_image hXsub)
  have hinj : Set.InjOn (fun v : ArrVertex n d => drop_pos v c) (X : Set _) := by
    intro v hv w hw heq
    have hvX : v ∈ X := by simpa using hv
    have hwX : w ∈ X := by simpa using hw
    have hvc : v.1 c = s := (Finset.mem_filter.mp hvX).2
    have hwc : w.1 c = s := (Finset.mem_filter.mp hwX).2
    apply Subtype.ext
    funext i
    by_cases hic : i = c
    · subst hic; rw [hvc, hwc]
    · have h := congrFun heq ⟨i, hic⟩
      simpa [drop_pos] using h
  have hcard : (X.image (fun v => drop_pos v c)).card = X.card :=
    Finset.card_image_of_injOn hinj
  rw [← hcard]
  exact himg_le

/-- Maximal subset of layers of total size at most `R/2`; any omitted layer
would push the sum above `R/2`. -/
lemma exists_subset_sum_le_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ) (R : ℕ) :
    ∃ L : Finset ι,
      (∑ x ∈ L, f x) ≤ R / 2 ∧
      ∀ x ∉ L, R / 2 + 1 ≤ (∑ y ∈ L, f y) + f x := by
  classical
  let C : ℕ := Fintype.card ι + 1
  let good : Finset ι → Prop := fun L => (∑ x ∈ L, f x) ≤ R / 2
  let S : Finset (Finset ι) := (Finset.univ : Finset (Finset ι)).filter good
  have hSch : (∅ : Finset ι) ∈ S := by
    simp [S, good]
  have hSne : S.Nonempty := ⟨∅, hSch⟩
  let obj : Finset ι → ℕ := fun L => (∑ x ∈ L, f x) * C + L.card
  obtain ⟨L, hLS, hLmax⟩ :=
    Finset.exists_max_image S obj hSne
  have hLgood : (∑ x ∈ L, f x) ≤ R / 2 := by
    have := (Finset.mem_filter.mp hLS).2
    simpa [good] using this
  refine ⟨L, hLgood, ?_⟩
  intro x hxL
  by_contra hlt
  have hle : (∑ y ∈ L, f y) + f x ≤ R / 2 := by omega
  let L' : Finset ι := insert x L
  have hsum' : ∑ y ∈ L', f y = (∑ y ∈ L, f y) + f x := by
    rw [Finset.sum_insert hxL]
    omega
  have hL'mem : L' ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, good]
    rw [hsum']
    exact hle
  have hmax := hLmax L' hL'mem
  have hobj' : obj L' = obj L + f x * C + 1 := by
    simp only [obj, L', Finset.card_insert_of_notMem hxL, hsum']
    ring
  have hCpos : 0 < C := by positivity
  have hinc : 0 < f x * C + 1 := by omega
  omega


/-- Cutting an optimal set along a coordinate with small projection. -/
lemma cut_optimal_set {n d A : ℕ} (hApos : 0 < A)
    (W : Finset (ArrVertex n d)) (c : Fin d)
    (hWcard : W.card = A) (hWU : sum_unique_roots W = sigma d A)
    {u : ℝ} (hu : 10 ≤ u)
    (hr : (unique_roots c W : ℝ) ≤ (124 / 100 : ℝ) * (A : ℝ) / u) :
    ∃ A1 A2 : ℕ, A1 + A2 = A ∧
      (A1 : ℝ) ≤ (63 / 100 : ℝ) * (A : ℝ) ∧
      (A2 : ℝ) ≤ (63 / 100 : ℝ) * (A : ℝ) ∧
      (sigma d A1 : ℝ) + (sigma d A2 : ℝ) ≤
        (sigma d A : ℝ) + (124 / 100 : ℝ) * (A : ℝ) / u := by
  classical
  let layer : Fin n → ℕ := fun s => (W.filter (fun v => v.1 c = s)).card
  have hsum_layer : ∑ s : Fin n, layer s = A := by
    have h := card_filter_mem_eq_sum W c Finset.univ
    have hleft : (W.filter (fun v => v.1 c ∈ (Finset.univ : Finset (Fin n)))).card = W.card := by
      congr 1
      ext v
      simp
    rw [hleft, hWcard] at h
    simpa [layer] using h.symm
  obtain ⟨L, hLle, hLpush⟩ :=
    exists_subset_sum_le_half layer A
  set A1 := (W.filter (fun v => v.1 c ∈ L)).card
  set A2 := (W.filter (fun v => ¬ v.1 c ∈ L)).card
  have hA1eq : A1 = ∑ s ∈ L, layer s := card_filter_mem_eq_sum W c L
  have hWLsub : W.filter (fun v => v.1 c ∈ L) ⊆ W := Finset.filter_subset _ _
  have hWRsub : W.filter (fun v => ¬ v.1 c ∈ L) ⊆ W := Finset.filter_subset _ _
  -- partition cardinalities
  have hpart : (W.filter (fun v => v.1 c ∈ L)) ∪
      (W.filter (fun v => ¬ v.1 c ∈ L)) = W := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with hvL | hvR
      · exact (Finset.mem_filter.mp hvL).1
      · exact (Finset.mem_filter.mp hvR).1
    · intro hv
      by_cases hvc : v.1 c ∈ L
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hvc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hvc⟩)
  have hdisj : Disjoint (W.filter (fun v => v.1 c ∈ L))
      (W.filter (fun v => ¬ v.1 c ∈ L)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
  have hA12 : A1 + A2 = A := by
    dsimp [A1, A2]
    rw [← Finset.card_union_of_disjoint hdisj, hpart, hWcard]
  -- an omitted layer witnesses that `A1` is within `layer x0` of `A/2`
  have hLne : L ≠ Finset.univ := by
    intro hLU
    have hthis : ∑ s : Fin n, layer s = ∑ s ∈ L, layer s := by rw [hLU]
    have hAeq : A = A1 := by omega
    have hA1le : A1 ≤ A / 2 := by rw [hA1eq]; exact hLle
    omega
  have hex : ∃ x0 : Fin n, x0 ∉ L := by
    by_contra h
    push Not at h
    exact hLne (Finset.eq_univ_of_forall h)
  obtain ⟨x0, hx0⟩ := hex
  have hpush0 : A / 2 + 1 ≤ ∑ s ∈ L, layer s + layer x0 := hLpush x0 hx0
  have hlayer_le_r : layer x0 ≤ unique_roots c W := layer_card_le_unique_roots W c x0
  -- real bound on the omitted layer
  have hu_pos : 0 < u := by linarith
  have hlayer_real : ((layer x0 : ℕ) : ℝ) ≤ (124 / 1000 : ℝ) * (A : ℝ) := by
    have h1 : ((layer x0 : ℕ) : ℝ) ≤ (unique_roots c W : ℝ) := by exact_mod_cast hlayer_le_r
    have h2 : (unique_roots c W : ℝ) ≤ (124 / 100 : ℝ) * (A : ℝ) * (1 / u) := by
      simpa [div_eq_mul_inv] using hr
    have hinv : (1 : ℝ) / u ≤ 1 / 10 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      exact hu
    have hA0 : (0 : ℝ) ≤ (A : ℝ) := by positivity
    have hcoef : (0 : ℝ) ≤ (124 / 100 : ℝ) * (A : ℝ) := mul_nonneg (by norm_num) hA0
    have h3 := mul_le_mul_of_nonneg_left hinv hcoef
    have h3' : ((124 / 100 : ℝ) * (A : ℝ)) * (1 / u) ≤
        ((124 / 100 : ℝ) * (A : ℝ)) * (1 / 10) := h3
    have h3'eq : ((124 / 100 : ℝ) * (A : ℝ)) * (1 / 10) =
        (124 / 1000 : ℝ) * (A : ℝ) := by ring
    have h3'' : ((124 / 100 : ℝ) * (A : ℝ)) * (1 / u) ≤
        (124 / 1000 : ℝ) * (A : ℝ) := by
      rwa [h3'eq] at h3'
    exact le_trans h1 (le_trans h2 h3'')
  have hhalf_lt : (A : ℝ) / 2 < (A1 : ℝ) + (layer x0 : ℝ) := by
    have hA_le : A ≤ 2 * (A / 2) + 1 := by omega
    have hA_leR : (A : ℝ) ≤ 2 * ((A / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hA_le
    have hpushR : ((A / 2 + 1 : ℕ) : ℝ) ≤
        ((∑ s ∈ L, layer s + layer x0 : ℕ) : ℝ) := by exact_mod_cast hpush0
    have hpushR' : ((A / 2 : ℕ) : ℝ) + 1 ≤ (A1 : ℝ) + (layer x0 : ℝ) := by
      rw [hA1eq]
      simpa using hpushR
    linarith
  have hA1_real_le : (A1 : ℝ) ≤ (A : ℝ) / 2 := by
    have h : A1 ≤ A / 2 := by rw [hA1eq]; exact hLle
    have hR : (A1 : ℝ) ≤ ((A / 2 : ℕ) : ℝ) := by exact_mod_cast h
    have hfloor : ((A / 2 : ℕ) : ℝ) ≤ (A : ℝ) / 2 := by
      have hdivnat : 2 * (A / 2) ≤ A := by omega
      have hdivR : (2 : ℝ) * ((A / 2 : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast hdivnat
      linarith
    exact le_trans hR hfloor
  have hA2_real_lt : (A2 : ℝ) < (A : ℝ) / 2 + (layer x0 : ℝ) := by
    have hsumR : (A2 : ℝ) = (A : ℝ) - (A1 : ℝ) := by
      have := congrArg (fun z : ℕ => (z : ℝ)) hA12
      push_cast at this
      linarith
    rw [hsumR]
    linarith
  have hA1_bound : (A1 : ℝ) ≤ (63 / 100 : ℝ) * (A : ℝ) := by
    have hA0 : (0 : ℝ) ≤ (A : ℝ) := by positivity
    nlinarith [hA1_real_le, hA0]
  have hA2_bound : (A2 : ℝ) ≤ (63 / 100 : ℝ) * (A : ℝ) := by
    have hA0 : (0 : ℝ) ≤ (A : ℝ) := by positivity
    nlinarith [hA2_real_lt, hlayer_real, hA0]
  -- projection-sum inequality
  have hU_le : sum_unique_roots (W.filter (fun v => v.1 c ∈ L)) +
      sum_unique_roots (W.filter (fun v => ¬ v.1 c ∈ L)) ≤
      sum_unique_roots W + unique_roots c W :=
    sum_unique_roots_filter_le W c L
  have hsig_le_U1 : sigma d A1 ≤ sum_unique_roots (W.filter (fun v => v.1 c ∈ L)) := by
    dsimp [A1]
    exact sigma_le_sum_unique_roots _
  have hsig_le_U2 : sigma d A2 ≤ sum_unique_roots (W.filter (fun v => ¬ v.1 c ∈ L)) := by
    dsimp [A2]
    exact sigma_le_sum_unique_roots _
  have hsig_sum : (sigma d A1 : ℝ) + (sigma d A2 : ℝ) ≤
      (sum_unique_roots W : ℝ) + (unique_roots c W : ℝ) := by
    have h1 : (sigma d A1 : ℝ) ≤
        (sum_unique_roots (W.filter (fun v => v.1 c ∈ L)) : ℝ) := by exact_mod_cast hsig_le_U1
    have h2 : (sigma d A2 : ℝ) ≤
        (sum_unique_roots (W.filter (fun v => ¬ v.1 c ∈ L)) : ℝ) := by exact_mod_cast hsig_le_U2
    have hU_R : (sum_unique_roots (W.filter (fun v => v.1 c ∈ L)) : ℝ) +
        (sum_unique_roots (W.filter (fun v => ¬ v.1 c ∈ L)) : ℝ) ≤
        (sum_unique_roots W : ℝ) + (unique_roots c W : ℝ) := by exact_mod_cast hU_le
    linarith
  refine ⟨A1, A2, hA12, hA1_bound, hA2_bound, ?_⟩
  have hsig_sum' : (sigma d A1 : ℝ) + (sigma d A2 : ℝ) ≤
      (sigma d A : ℝ) + (unique_roots c W : ℝ) := by
    rw [← hWU]
    exact hsig_sum
  linarith [hsig_sum', hr]

/-- **Cutting claim** used in Lemma 7. -/
theorem cutting_claim {d A : ℕ} (hd : 2 ≤ d) {u : ℝ} (hu : 10 ≤ u)
    (hAu : u ^ d < (A : ℝ)) :
    ∃ A1 A2 : ℕ, A1 + A2 = A ∧
      (A1 : ℝ) ≤ (63 / 100 : ℝ) * (A : ℝ) ∧
      (A2 : ℝ) ≤ (63 / 100 : ℝ) * (A : ℝ) ∧
      (sigma d A1 : ℝ) + (sigma d A2 : ℝ) ≤
        (sigma d A : ℝ) + (124 / 100 : ℝ) * (A : ℝ) / u := by
  have hApos : 0 < A := by
    have hu0 : (0 : ℝ) < u := by linarith
    have hpowpos : (0 : ℝ) < u ^ d := by positivity
    have : (0 : ℝ) < (A : ℝ) := lt_trans hpowpos hAu
    exact_mod_cast this
  obtain ⟨W, c, hWcard, hWU, hr⟩ := exists_opt_small_projection hd hu hAu
  exact cut_optimal_set hApos W c hWcard hWU hu hr


/-! ## Slicing recurrence for the ordinary deficit -/

lemma sigma_le_pool_add_sum {n K : ℕ} (S : Finset (ArrVertex n (K + 1))) :
    sigma (K + 1) S.card ≤
      (projectionPool S).card + ∑ s : Fin n, sigma K (sliceAt S s).card := by
  classical
  have hK : 1 ≤ K + 1 := by omega
  let L : List ℕ := (Finset.univ : Finset (Fin n)).toList.map
    (fun s => (sliceAt S s).card)
  have hsumL : L.sum = S.card := by
    rw [Finset.sum_map_toList]
    exact sum_card_sliceAt S
  have hP : ∀ x ∈ L, x ≤ (projectionPool S).card := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact card_sliceAt_le_pool S s
  have h := sigma_list_partition_bound (K := K) L (projectionPool S).card hP
  rw [hsumL, List.map_map] at h
  have hsumMap : (List.map (sigma K ∘ fun s : Fin n => (sliceAt S s).card)
      (Finset.univ : Finset (Fin n)).toList).sum =
      ∑ s : Fin n, sigma K (sliceAt S s).card := by
    rw [Finset.sum_map_toList]
    rfl
  change sigma (K + 1) S.card ≤
    (projectionPool S).card + (List.map (sigma K ∘ fun s : Fin n => (sliceAt S s).card)
      (Finset.univ : Finset (Fin n)).toList).sum at h
  rw [hsumMap] at h
  exact h

/-- Slicing decomposition of the ordinary deficit. -/
theorem deltaDef_last_decomposition {n K : ℕ}
    (S : Finset (ArrVertex n (K + 1))) :
    deltaDef S = deltaLast S + ∑ s : Fin n, deltaDef (sliceAt S s) := by
  have hU := sum_unique_roots_slice S
  have hσ := sigma_le_pool_add_sum S
  have hle : ∀ s ∈ (Finset.univ : Finset (Fin n)),
      sigma K (sliceAt S s).card ≤ sum_unique_roots (sliceAt S s) :=
    fun s _ => sigma_le_sum_unique_roots _
  have htsub : ∑ s : Fin n,
      (sum_unique_roots (sliceAt S s) - sigma K (sliceAt S s).card) =
      (∑ s : Fin n, sum_unique_roots (sliceAt S s)) -
        ∑ s : Fin n, sigma K (sliceAt S s).card :=
    Finset.sum_tsub_distrib
      (s := (Finset.univ : Finset (Fin n)))
      (f := fun s => sum_unique_roots (sliceAt S s))
      (g := fun s => sigma K (sliceAt S s).card) hle
  unfold deltaDef deltaLast
  rw [hU, htsub]
  have hss : ∑ s : Fin n, sigma K (sliceAt S s).card ≤
      ∑ s : Fin n, sum_unique_roots (sliceAt S s) :=
    Finset.sum_le_sum hle
  have hPss : (projectionPool S).card +
      ∑ s : Fin n, sigma K (sliceAt S s).card - sigma (K + 1) S.card +
      ((∑ s : Fin n, sum_unique_roots (sliceAt S s)) -
        ∑ s : Fin n, sigma K (sliceAt S s).card) =
      (projectionPool S).card +
        ∑ s : Fin n, sum_unique_roots (sliceAt S s) - sigma (K + 1) S.card := by
    omega
  exact hPss.symm

lemma unique_roots_last_rotToLast {n K : ℕ} (q : Fin (K + 1))
    (S : Finset (ArrVertex n (K + 1))) :
    unique_roots (Fin.last K) (rotToLast q S) = unique_roots q S := by
  classical
  let e : Fin (K + 1) ≃ Fin (K + 1) := Equiv.swap (Fin.last K) q
  let eSub : {x : Fin (K + 1) // x ≠ Fin.last K} ≃ {x : Fin (K + 1) // x ≠ q} :=
    { toFun := fun x => ⟨e x.1, by
        intro hx
        have hxe : e x.1 = q := hx
        have : x.1 = e q := by
          have hh := congrArg e hxe
          simpa [e] using hh
        have hq : e q = Fin.last K := by simp [e]
        exact x.2 (this.trans hq)⟩
      invFun := fun y => ⟨e y.1, by
        intro hx
        have hxe : e y.1 = Fin.last K := hx
        have : y.1 = e (Fin.last K) := by
          have hh := congrArg e hxe
          simpa [e] using hh
        have hl : e (Fin.last K) = q := by simp [e]
        exact y.2 (this.trans hl)⟩
      left_inv := by intro x; apply Subtype.ext; simp [e]
      right_inv := by intro y; apply Subtype.ext; simp [e] }
  let Φ : ({x : Fin (K + 1) // x ≠ q} → Fin n) →
      ({x : Fin (K + 1) // x ≠ Fin.last K} → Fin n) :=
    fun f x => f (eSub x)
  have hΦinj : Function.Injective Φ := by
    intro f g hfg
    funext y
    have hxy := congrFun hfg (eSub.symm y)
    simpa [Φ] using hxy
  have himg : (rotToLast q S).image (fun v => drop_pos v (Fin.last K)) =
      (S.image (fun v => drop_pos v q)).map
        ⟨Φ, hΦinj⟩ := by
    ext f
    constructor
    · intro hf
      rw [Finset.mem_image] at hf
      obtain ⟨w, hw, rfl⟩ := hf
      rw [rotToLast] at hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
      refine Finset.mem_map.mpr ⟨drop_pos v q, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
      · funext x
        change (permEmb e v).1 x.1 = drop_pos v q (eSub x)
        rfl
    · intro hf
      rw [Finset.mem_map] at hf
      obtain ⟨g, hg, rfl⟩ := hf
      rw [Finset.mem_image] at hg
      obtain ⟨v, hv, rfl⟩ := hg
      refine Finset.mem_image.mpr ⟨permEmb e v, ?_, ?_⟩
      · rw [rotToLast]
        exact Finset.mem_map_of_mem _ hv
      · funext x
        -- `Φ (drop_pos v q)` agrees with dropping the last coordinate
        change drop_pos v q (eSub x) = (permEmb e v).1 x.1
        rfl
  unfold unique_roots
  rw [himg, Finset.card_map]


/-! ## Iterating the cutting claim -/

lemma cut_round {d : ℕ} (hd : 2 ≤ d) {u p B : ℝ} (hu : 10 ≤ u)
    (hpge : u ^ d ≤ p) (L : List ℕ)
    (hB : ∀ x ∈ L, (x : ℝ) ≤ B) :
    ∃ L' : List ℕ, L'.sum = L.sum ∧
      (∀ y ∈ L', (y : ℝ) ≤ max p ((63 / 100 : ℝ) * B)) ∧
      ((L'.map (sigma d)).sum : ℝ) ≤
        ((L.map (sigma d)).sum : ℝ) + (124 / 100 : ℝ) * (L.sum : ℝ) / u := by
  classical
  induction L with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons x t ih =>
      have hBt : ∀ z ∈ t, (z : ℝ) ≤ B := fun z hz => hB z (by simp [hz])
      obtain ⟨L', hsumL', hboundL', hsigL'⟩ := ih hBt
      by_cases hxp : (x : ℝ) ≤ p
      · refine ⟨x :: L', by simp [hsumL'], ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_trans hxp (le_max_left _ _)
          · exact hboundL' y hy'
        · simp only [List.map_cons, List.sum_cons, Nat.cast_add]
          have hsumR : ((x + t.sum : ℕ) : ℝ) = (x : ℝ) + (t.sum : ℝ) := by push_cast; rfl
          have hcost : (124 / 100 : ℝ) * ((x : ℝ) + (t.sum : ℝ)) / u =
              (124 / 100 : ℝ) * (x : ℝ) / u +
                (124 / 100 : ℝ) * (t.sum : ℝ) / u := by ring
          rw [hcost]
          have hcost_nonneg : 0 ≤ (124 / 100 : ℝ) * (x : ℝ) / u := by positivity
          linarith
      · push Not at hxp
        have hux : u ^ d < (x : ℝ) := lt_of_le_of_lt hpge hxp
        obtain ⟨x1, x2, hx12, hx1b, hx2b, hxsig⟩ := cutting_claim hd hu hux
        refine ⟨x1 :: x2 :: L', ?_, ?_, ?_⟩
        · simp only [List.sum_cons]
          rw [hsumL']
          omega
        · intro y hy
          rcases List.mem_cons.mp hy with hy1 | hy'
          · rw [hy1]
            have hxl : (x : ℝ) ≤ B := hB x (by simp)
            have h2 : (63 / 100 : ℝ) * (x : ℝ) ≤ (63 / 100 : ℝ) * B :=
              mul_le_mul_of_nonneg_left hxl (by norm_num)
            exact le_trans hx1b (le_trans h2 (le_max_right _ _))
          · rcases List.mem_cons.mp hy' with hy2 | hy''
            · rw [hy2]
              have hxl : (x : ℝ) ≤ B := hB x (by simp)
              have h2 : (63 / 100 : ℝ) * (x : ℝ) ≤ (63 / 100 : ℝ) * B :=
                mul_le_mul_of_nonneg_left hxl (by norm_num)
              exact le_trans hx2b (le_trans h2 (le_max_right _ _))
            · exact hboundL' y hy''
        · simp only [List.map_cons, List.sum_cons, Nat.cast_add]
          have hsumR : ((x + t.sum : ℕ) : ℝ) = (x : ℝ) + (t.sum : ℝ) := by push_cast; rfl
          have hcost : (124 / 100 : ℝ) * ((x : ℝ) + (t.sum : ℝ)) / u =
              (124 / 100 : ℝ) * (x : ℝ) / u +
                (124 / 100 : ℝ) * (t.sum : ℝ) / u := by ring
          rw [hcost]
          linarith

lemma cut_rounds {d : ℕ} (hd : 2 ≤ d) {u p : ℝ} (hu : 10 ≤ u)
    (hp0 : 0 ≤ p) (hpge : u ^ d ≤ p) :
    ∀ (t : ℕ) (B : ℝ) (L : List ℕ), (∀ x ∈ L, (x : ℝ) ≤ B) →
      ∃ L' : List ℕ, L'.sum = L.sum ∧
        (∀ y ∈ L', (y : ℝ) ≤ max p (((63 / 100 : ℝ) ^ t) * B)) ∧
        ((L'.map (sigma d)).sum : ℝ) ≤
          ((L.map (sigma d)).sum : ℝ) +
            (t : ℝ) * ((124 / 100 : ℝ) * (L.sum : ℝ) / u) := by
  intro t
  induction t with
  | zero =>
      intro B L hB
      refine ⟨L, rfl, ?_, ?_⟩
      · intro y hy
        have h := hB y hy
        have hcap : max p (((63 / 100 : ℝ) ^ 0) * B) = max p B := by simp
        rw [hcap]
        exact le_trans h (le_max_right _ _)
      · simp
  | succ t ih =>
      intro B L hB
      obtain ⟨L1, hsum1, hbound1, hsig1⟩ := ih B L hB
      let Bt : ℝ := max p (((63 / 100 : ℝ) ^ t) * B)
      have hbound1' : ∀ y ∈ L1, (y : ℝ) ≤ Bt := hbound1
      obtain ⟨L2, hsum2, hbound2, hsig2⟩ :=
        cut_round hd hu hpge L1 hbound1'
      refine ⟨L2, hsum2.trans hsum1, ?_, ?_⟩
      · intro y hy
        have h := hbound2 y hy
        have hlemax : max p ((63 / 100 : ℝ) * Bt) ≤
            max p (((63 / 100 : ℝ) ^ (t + 1)) * B) := by
          dsimp [Bt]
          rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 63 / 100)]
          have hple : (63 / 100 : ℝ) * p ≤ p := by nlinarith [hp0]
          have heq : (63 / 100 : ℝ) * (((63 / 100 : ℝ) ^ t) * B) =
              ((63 / 100 : ℝ) ^ (t + 1)) * B := by rw [pow_succ']; ring
          apply max_le
          · exact le_max_left _ _
          · apply max_le
            · exact le_trans hple (le_max_left _ _)
            · rw [heq]
              exact le_max_right _ _
        exact le_trans h hlemax
      · have hsum1R : ((L1.sum : ℕ) : ℝ) = (L.sum : ℝ) := by exact_mod_cast hsum1
        calc ((L2.map (sigma d)).sum : ℝ)
            ≤ ((L1.map (sigma d)).sum : ℝ) +
                (124 / 100 : ℝ) * (L1.sum : ℝ) / u := hsig2
          _ ≤ (((L.map (sigma d)).sum : ℝ) +
                (t : ℝ) * ((124 / 100 : ℝ) * (L.sum : ℝ) / u)) +
                (124 / 100 : ℝ) * (L.sum : ℝ) / u := by
              rw [hsum1R]
              linarith [hsig1]
          _ = ((L.map (sigma d)).sum : ℝ) +
                ((t + 1 : ℕ) : ℝ) * ((124 / 100 : ℝ) * (L.sum : ℝ) / u) := by
              push_cast; ring

/-! ## Logarithmic estimates for the cutting iteration -/

lemma logb_two_one_div_63_100_ge :
    (13 / 20 : ℝ) ≤ Real.logb 2 (100 / 63 : ℝ) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : (74 / 163 : ℝ) ≤ Real.log (100 / 63 : ℝ) := by
    have hx0 : (0 : ℝ) ≤ 37 / 63 := by norm_num
    have h := Real.le_log_one_add_of_nonneg (x := (37 / 63 : ℝ)) hx0
    have hone : (1 : ℝ) + 37 / 63 = 100 / 63 := by norm_num
    have hratio : 2 * (37 / 63 : ℝ) / ((37 / 63 : ℝ) + 2) = 74 / 163 := by norm_num
    rw [hone, hratio] at h
    exact h
  rw [Real.logb]
  rw [le_div_iff₀ hlog2pos]
  calc (13 / 20 : ℝ) * Real.log 2
      ≤ (13 / 20 : ℝ) * 0.6931471808 := by
        have h2 := Real.log_two_lt_d9
        nlinarith
    _ ≤ 74 / 163 := by norm_num
    _ ≤ Real.log (100 / 63 : ℝ) := hlog_ge

lemma logb_two_le_linear_of_ge_32 {x : ℝ} (hx : 32 ≤ x) :
    Real.logb 2 x ≤ 5 + (x - 32) / (32 * 0.693) := by
  have hln2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2ge : (0.693 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hxpos : 0 < x := by linarith
  have h32pos : (0 : ℝ) < x / 32 := by positivity
  have hlogsplit : Real.log x = 5 * Real.log 2 + Real.log (x / 32) := by
    have hxeq : x = 32 * (x / 32) := by field_simp
    conv_lhs => rw [hxeq]
    rw [Real.log_mul (by norm_num) h32pos.ne']
    have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
      have h := Real.log_pow (2 : ℝ) 5
      norm_num at h
      exact h
    rw [h32]
  have hlogratio : Real.log (x / 32) ≤ x / 32 - 1 :=
    Real.log_le_sub_one_of_pos h32pos
  have hratio_nonneg : 0 ≤ x / 32 - 1 := by
    have : (1 : ℝ) ≤ x / 32 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 32)]
      linarith
    linarith
  have h1 : Real.logb 2 x = 5 + Real.log (x / 32) / Real.log 2 := by
    rw [Real.logb, hlogsplit]
    field_simp [hln2pos.ne']
  rw [h1]
  have hdiv_le : Real.log (x / 32) / Real.log 2 ≤ (x / 32 - 1) / 0.693 := by
    have hlog2le : Real.log (x / 32) * 0.693 ≤ (x / 32 - 1) * Real.log 2 := by
      have hmul := mul_le_mul_of_nonneg_left hln2ge hratio_nonneg
      nlinarith [hlogratio]
    exact (div_le_div_iff₀ hln2pos (by norm_num : (0 : ℝ) < 0.693)).mpr hlog2le
  have hdiv_le2 : (x / 32 - 1) / 0.693 ≤ (x - 32) / (32 * 0.693) := by
    have heq : (x / 32 - 1) / 0.693 = (x - 32) / (32 * 0.693) := by
      field_simp
    rw [heq]
  linarith

lemma large_lambda_ineq {x : ℝ} (hx : 32 ≤ x) :
    (81 / 25 : ℝ) + (2387 / 1250 : ℝ) * Real.logb 2 x ≤ x / 2 := by
  have hlog := logb_two_le_linear_of_ge_32 hx
  have hcoef : (0 : ℝ) ≤ (2387 / 1250 : ℝ) := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hlog hcoef
  have hmain : (81 / 25 : ℝ) + (2387 / 1250 : ℝ) *
      (5 + (x - 32) / (32 * 0.693)) ≤ x / 2 := by
    have h32 : (0 : ℝ) < 32 * 0.693 := by norm_num
    rw [show (81 / 25 : ℝ) + (2387 / 1250 : ℝ) *
        (5 + (x - 32) / (32 * 0.693)) =
        (81 / 25 + (2387 / 1250) * 5) +
          (2387 / 1250) * ((x - 32) / (32 * 0.693)) by ring]
    have hden : (2387 / 1250 : ℝ) / (32 * 0.693) ≤ (1 / 2 - 1 / 10 : ℝ) := by
      norm_num
    -- use linear function comparison in `x - 32`
    have hx32 : (0 : ℝ) ≤ x - 32 := by linarith
    have hcoef2 : (2387 / 1250 : ℝ) * ((x - 32) / (32 * 0.693)) ≤
        (2 / 5 : ℝ) * (x - 32) := by
      have heq : (2387 / 1250 : ℝ) * ((x - 32) / (32 * 0.693)) =
          ((2387 / 1250) / (32 * 0.693)) * (x - 32) := by ring
      rw [heq]
      have hden' : ((2387 / 1250 : ℝ) / (32 * 0.693)) ≤ (2 / 5 : ℝ) := by
        have hval : (2387 / 1250 : ℝ) / (32 * 0.693) ≤ (2 / 5 : ℝ) := by norm_num
        exact hval
      exact mul_le_mul_of_nonneg_right hden' hx32
    have hconst : (81 / 25 + (2387 / 1250) * 5 : ℝ) ≤ 64 / 5 := by norm_num
    have hbound1 : (81 / 25 + (2387 / 1250) * 5) +
        (2387 / 1250 : ℝ) * ((x - 32) / (32 * 0.693)) ≤
        (64 / 5 : ℝ) + (2 / 5 : ℝ) * (x - 32) := add_le_add hconst hcoef2
    have hbound2 : (64 / 5 : ℝ) + (2 / 5 : ℝ) * (x - 32) ≤ x / 2 := by linarith
    linarith
  linarith

lemma exists_pow_mul_le {B g : ℝ} (hB : 0 < B) (hg : 0 < g) (hlam : 1 ≤ B / g) :
    ∃ t : ℕ, ((63 / 100 : ℝ) ^ t) * B ≤ g ∧
      (t : ℝ) ≤ (77 / 50 : ℝ) * Real.logb 2 (B / g) + 1 := by
  set lam : ℝ := B / g with hlamdef
  have hlam1 : 1 ≤ lam := hlam
  have hlampos : 0 < lam := by linarith
  set c : ℝ := 13 / 20 with hcdef
  have hcpos : 0 < c := by norm_num [c]
  have hloglam : 0 ≤ Real.logb 2 lam := by
    rw [Real.logb]
    apply div_nonneg
    · exact Real.log_nonneg hlam1
    · exact le_of_lt (Real.log_pos (by norm_num))
  let t : ℕ := Nat.ceil (Real.logb 2 lam / c)
  refine ⟨t, ?_, ?_⟩
  · -- `(63/100)^t * lam ≤ 1`
    have htge : Real.logb 2 lam / c ≤ (t : ℝ) := by
      dsimp [t]
      exact Nat.le_ceil _
    have ht_bound : Real.logb 2 lam ≤ (t : ℝ) * c := by
      have := mul_le_mul_of_nonneg_right htge (le_of_lt hcpos)
      field_simp [hcpos.ne'] at this
      linarith
    have hbase : (63 / 100 : ℝ) = ((100 / 63 : ℝ))⁻¹ := by norm_num
    have hlogbase : Real.logb 2 (63 / 100 : ℝ) = - Real.logb 2 (100 / 63 : ℝ) := by
      rw [hbase, Real.logb_inv]
    have hlog_inv : c ≤ Real.logb 2 (100 / 63 : ℝ) := by
      simpa [c] using logb_two_one_div_63_100_ge
    have hlogprod : Real.logb 2 (((63 / 100 : ℝ) ^ t) * lam) ≤ 0 := by
      have hpos : ((63 / 100 : ℝ) ^ t) * lam ≠ 0 := by
        have hbasepos : (63 / 100 : ℝ) ≠ 0 := by norm_num
        positivity
      rw [Real.logb_mul (by
        have hbasepos : (63 / 100 : ℝ) ≠ 0 := by norm_num
        positivity) hlampos.ne', Real.logb_pow, hlogbase]
      have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hlog_inv ht_nonneg
      have hBA : Real.logb 2 lam ≤
          (t : ℝ) * Real.logb 2 (100 / 63 : ℝ) := le_trans ht_bound hmul
      have hneg : (t : ℝ) * (-Real.logb 2 (100 / 63 : ℝ)) =
          -((t : ℝ) * Real.logb 2 (100 / 63 : ℝ)) := by ring
      rw [hneg]
      linarith [hBA]
    have hprodpos : 0 < ((63 / 100 : ℝ) ^ t) * lam := by
      have hbasepos : (0 : ℝ) < 63 / 100 := by norm_num
      positivity
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hln_nonpos : Real.log (((63 / 100 : ℝ) ^ t) * lam) ≤ 0 := by
      rw [Real.logb] at hlogprod
      have hmul := mul_le_mul_of_nonneg_right hlogprod (le_of_lt hlog2pos)
      rw [div_mul_cancel₀ _ hlog2pos.ne', zero_mul] at hmul
      exact hmul
    have hprodle1 : ((63 / 100 : ℝ) ^ t) * lam ≤ 1 :=
      (Real.log_nonpos_iff (le_of_lt hprodpos)).mp hln_nonpos
    have hB_eq : B = lam * g := by rw [hlamdef]; field_simp [hg.ne']
    calc ((63 / 100 : ℝ) ^ t) * B
        = (((63 / 100 : ℝ) ^ t) * lam) * g := by rw [hB_eq]; ring
      _ ≤ 1 * g := mul_le_mul_of_nonneg_right hprodle1 (le_of_lt hg)
      _ = g := one_mul g
  · have ht_lt : (t : ℝ) < Real.logb 2 lam / c + 1 := by
      dsimp [t]
      have hx0 : 0 ≤ Real.logb 2 lam / c := div_nonneg hloglam (le_of_lt hcpos)
      exact_mod_cast Nat.ceil_lt_add_one hx0
    have h1c : (1 : ℝ) / c ≤ 77 / 50 := by
      dsimp [c]; norm_num
    have hx : Real.logb 2 lam / c ≤ (77 / 50 : ℝ) * Real.logb 2 lam := by
      have heq : Real.logb 2 lam / c = (1 / c) * Real.logb 2 lam := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right h1c hloglam
    linarith


/-! ## Lemma 7: largest projection -/

lemma rpow_inv_nat_pow {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : n ≠ 0) :
    (a ^ (1 / (n : ℝ))) ^ n = a := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  calc (a ^ (1 / (n : ℝ))) ^ n
      = (a ^ (1 / (n : ℝ))) ^ ((n : ℝ)) := by rw [Real.rpow_natCast]
    _ = a ^ ((1 / (n : ℝ)) * (n : ℝ)) := by rw [← Real.rpow_mul ha]
    _ = a := by
        have h1 : (1 / (n : ℝ)) * (n : ℝ) = 1 := by field_simp
        rw [h1, Real.rpow_one]

/-- **Lemma 7 (largest projection).**  For every coordinate `c`,
`k * |π_c Q| ≤ 24 σ_k(|Q|) + 2 k Δ(Q)`. -/
theorem max_unique_roots_le {n k : ℕ} (hk : 2 ≤ k)
    (Q : Finset (ArrVertex n k)) (hQ : 1 ≤ Q.card) (c : Fin k) :
    k * unique_roots c Q ≤ 24 * sigma k Q.card + 2 * k * deltaDef Q := by
  classical
  let a : ℕ := Q.card
  have ha1 : 1 ≤ a := hQ
  have hapos : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hun : (Finset.univ : Finset (Fin k)).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨q, -, hqmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin k)) (fun p => unique_roots p Q) hun
  set M := unique_roots q Q with hMdef
  have hMmax : ∀ p : Fin k, unique_roots p Q ≤ M :=
    fun p => hqmax p (Finset.mem_univ _)
  by_cases hk2 : k = 2
  · subst k
    have hMleU : unique_roots q Q ≤ sum_unique_roots Q := by
      rw [sum_unique_roots_eq_sum]
      exact Finset.single_le_sum
        (s := Finset.univ) (f := fun p : Fin 2 => unique_roots p Q)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    have hUeq : sum_unique_roots Q = sigma 2 Q.card + deltaDef Q := by
      unfold deltaDef
      have hle := sigma_le_sum_unique_roots Q
      omega
    have hMtarget : 2 * M ≤ 24 * sigma 2 Q.card + 2 * 2 * deltaDef Q := by
      have hMle : M ≤ sigma 2 Q.card + deltaDef Q := by
        rw [← hUeq]
        exact hMleU
      omega
    have hc := hMmax c
    omega
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
    have hd : 2 ≤ d := by omega
    have hk1 : 1 ≤ d + 1 := by omega
    let T := rotToLast q Q
    have hTcard : T.card = a := by
      dsimp [T, rotToLast]
      exact Finset.card_map _
    have hTsum : sum_unique_roots T = sum_unique_roots Q := by
      dsimp [T]
      exact sum_unique_roots_rotToLast q Q
    have hTdelta : deltaDef T = deltaDef Q := by
      unfold deltaDef
      rw [hTcard, hTsum]
    have hPcard : (projectionPool T).card = M := by
      rw [← unique_roots_last_eq_card_pool T]
      dsimp [T]
      exact unique_roots_last_rotToLast q Q
    set Pnat := (projectionPool T).card with hPnatdef
    let u : ℝ := (a : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ))
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hapos _
    have hu_pow : u ^ (d + 1) = (a : ℝ) := by
      dsimp [u]
      have hne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc (((a : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ))) ^ (d + 1))
          = (((a : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ))) ^ (((d + 1 : ℕ) : ℝ))) := by
            rw [Real.rpow_natCast]
        _ = (a : ℝ) ^ ((1 / ((d + 1 : ℕ) : ℝ)) * ((d + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_mul (le_of_lt hapos)]
        _ = (a : ℝ) := by
            have h1 : (1 / ((d + 1 : ℕ) : ℝ)) * ((d + 1 : ℕ) : ℝ) = 1 := by
              field_simp
            rw [h1, Real.rpow_one]
    have hu_d_eq : u ^ d = (a : ℝ) / u := by
      have hmul : u ^ d * u = (a : ℝ) := by
        rw [← pow_succ, hu_pow]
      exact (eq_div_iff hu_pos.ne').mpr hmul
    set g : ℝ := u ^ d with hgdef
    have hg_pos : 0 < g := by dsimp [g]; positivity
    have hagu : (a : ℝ) / u = g := hu_d_eq.symm
    have ha_rpow : (a : ℝ) ^ ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ)) = g := by
      have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
      have hden : (d : ℝ) + 1 ≠ 0 := by positivity
      have hexp2 : ((d + 1 : ℕ) : ℝ) * ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ)) =
          (d : ℝ) := by
        rw [hcast]
        field_simp [hden]
        ring
      dsimp [g]
      calc (a : ℝ) ^ ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ))
          = (u ^ (d + 1)) ^ ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ)) := by
              rw [hu_pow]
        _ = (u ^ ((d + 1 : ℕ) : ℝ)) ^
              ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ)) := by
              rw [Real.rpow_natCast]
        _ = u ^ (((d + 1 : ℕ) : ℝ) *
              ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ))) := by
              rw [Real.rpow_mul (le_of_lt hu_pos)]
        _ = u ^ (d : ℝ) := by rw [hexp2]
        _ = u ^ d := by rw [Real.rpow_natCast]
    have hLoom : (((d + 1 : ℕ) : ℝ)) * g ≤ (sigma (d + 1) a : ℝ) := by
      have h := sigma_lower_real (d := d + 1) hk1 ha1
      rwa [ha_rpow] at h
    have finish_bound : ∀ (M0 : ℕ), M0 = M →
        (((d + 1 : ℕ) : ℝ) * (M0 : ℝ) ≤
          24 * (sigma (d + 1) a : ℝ) +
            2 * ((d + 1 : ℕ) : ℝ) * (deltaDef Q : ℝ)) →
        (d + 1) * M0 ≤ 24 * sigma (d + 1) a + 2 * (d + 1) * deltaDef Q := by
      intro M0 hM0 hreal
      have hcast : ((((d + 1) * M0 : ℕ)) : ℝ) ≤
          ((24 * sigma (d + 1) a + 2 * (d + 1) * deltaDef Q : ℕ) : ℝ) := by
        have hreal' := hreal
        push_cast at hreal' ⊢
        linarith only [hreal']
      exact_mod_cast hcast
    have hMtarget : (d + 1) * M ≤
        24 * sigma (d + 1) a + 2 * (d + 1) * deltaDef Q := by
      by_cases hu10 : u < 10
      · have hMcard : M ≤ a := by
          dsimp [M]
          exact unique_roots_le_card_gen q Q
        have hMleR : (M : ℝ) ≤ (a : ℝ) := by exact_mod_cast hMcard
        have hua : (a : ℝ) = u * g := by
          dsimp [g]
          rw [← hu_pow, pow_succ']
        have hag_lt : (a : ℝ) < 10 * g := by
          rw [hua]
          nlinarith only [hu_pos, hg_pos, hu10]
        have hKg_lt : ((d + 1 : ℕ) : ℝ) * (M : ℝ) <
            10 * (((d + 1 : ℕ) : ℝ) * g) := by
          have hkpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
          nlinarith only [hMleR, hag_lt, hkpos]
        have hreal : (((d + 1 : ℕ) : ℝ) * (M : ℝ)) ≤
            24 * (sigma (d + 1) a : ℝ) +
              2 * ((d + 1 : ℕ) : ℝ) * (deltaDef Q : ℝ) := by
          have hsig0 : 0 ≤ 24 * (sigma (d + 1) a : ℝ) := by positivity
          have hdel0 : 0 ≤ 2 * ((d + 1 : ℕ) : ℝ) * (deltaDef Q : ℝ) := by positivity
          nlinarith only [hKg_lt, hLoom, hsig0, hdel0]
        exact finish_bound M rfl hreal
      · have hu10' : 10 ≤ u := by linarith
        have hu1 : 1 ≤ u := by linarith
        have hd2 : 2 ≤ d := hd
        have hg_ge_100 : 100 ≤ g := by
          dsimp [g]
          have hpow_le : u ^ 2 ≤ u ^ d := pow_le_pow_right₀ hu1 hd2
          have hu2 : 100 ≤ u ^ 2 := by nlinarith only [hu10']
          linarith
        have hg1 : 1 ≤ g := by linarith
        let pNat : ℕ := Nat.ceil g
        let p : ℝ := (pNat : ℝ)
        have hp_ge : g ≤ p := by
          dsimp [p, pNat]
          exact Nat.le_ceil g
        have hp_lt : p < g + 1 := by
          dsimp [p, pNat]
          exact Nat.ceil_lt_add_one (le_of_lt hg_pos)
        have hp0 : 0 ≤ p := by dsimp [p]; positivity
        have hp_le_2g : p ≤ 2 * g := by linarith
        have hpge_cut : u ^ d ≤ p := hp_ge
        by_cases hMp : M ≤ pNat
        · have hMleR : (M : ℝ) ≤ p := by
            dsimp [p]
            exact_mod_cast hMp
          have hMle2g : (M : ℝ) ≤ 2 * g := le_trans hMleR hp_le_2g
          have hreal : (((d + 1 : ℕ) : ℝ) * (M : ℝ)) ≤
              24 * (sigma (d + 1) a : ℝ) +
                2 * ((d + 1 : ℕ) : ℝ) * (deltaDef Q : ℝ) := by
            have hkpos : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by positivity
            have hsig0 : 0 ≤ 24 * (sigma (d + 1) a : ℝ) := by positivity
            have hdel0 : 0 ≤ 2 * ((d + 1 : ℕ) : ℝ) * (deltaDef Q : ℝ) := by positivity
            nlinarith only [hMle2g, hLoom, hsig0, hdel0]
          exact finish_bound M rfl hreal
        · have hp_lt_M_nat : pNat < M := Nat.lt_of_not_le hMp
          have hp_lt_M : p < (M : ℝ) := by
            dsimp [p]
            exact_mod_cast hp_lt_M_nat
          have hMpos : 0 < M := lt_of_le_of_lt (Nat.zero_le pNat) hp_lt_M_nat
          have hlam1 : 1 ≤ (M : ℝ) / g := by
            rw [le_div_iff₀ hg_pos]
            linarith
          obtain ⟨t, hpowMt, htbound⟩ :=
            exists_pow_mul_le (B := (M : ℝ)) (g := g)
              (by exact_mod_cast hMpos) hg_pos hlam1
          let L0 : List ℕ := (activeSlices T).toList.map
            (fun s => (sliceAt T s).card)
          have hL0sum : L0.sum = a := by
            dsimp [L0]
            rw [Finset.sum_map_toList]
            exact (sum_slice_active T).trans hTcard
          have hpoolM : (projectionPool T).card = M := by
            rw [← hPnatdef, hPcard]
          have hL0B : ∀ x ∈ L0, (x : ℝ) ≤ (M : ℝ) := by
            intro x hx
            obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx
            have hle := card_sliceAt_le_pool T s
            rw [hpoolM] at hle
            exact_mod_cast hle
          obtain ⟨L', hL'sum0, hbound, hsigcost⟩ :=
            cut_rounds (d := d) hd hu10' hp0 hpge_cut t (M : ℝ) L0 hL0B
          have hcap : max p (((63 / 100 : ℝ) ^ t) * (M : ℝ)) ≤ p :=
            max_le le_rfl (le_trans hpowMt hp_ge)
          have hL'boundR : ∀ y ∈ L', (y : ℝ) ≤ p :=
            fun y hy => le_trans (hbound y hy) hcap
          have hL'bound : ∀ y ∈ L', y ≤ pNat := by
            intro y hy
            have h' := hL'boundR y hy
            dsimp [p] at h'
            exact_mod_cast h'
          have hL'sum : L'.sum = a := hL'sum0.trans hL0sum
          have hsigpart := sigma_list_partition_bound (K := d) L' pNat hL'bound
          rw [hL'sum] at hsigpart
          have hsigpartR : (sigma (d + 1) a : ℝ) ≤
              p + ((L'.map (sigma d)).sum : ℝ) := by
            dsimp [p]
            exact_mod_cast hsigpart
          have hL0sig : (L0.map (sigma d)).sum =
              ∑ s : Fin n, sigma d (sliceAt T s).card := by
            dsimp [L0]
            rw [List.map_map, Finset.sum_map_toList]
            exact sum_sigma_slice_active T
          set InitSum : ℕ := ∑ s : Fin n, sigma d (sliceAt T s).card
          have hsigcost' : ((L'.map (sigma d)).sum : ℝ) ≤
              (InitSum : ℝ) + (t : ℝ) * ((124 / 100 : ℝ) * g) := by
            have h := hsigcost
            have hL0sumR : ((L0.sum : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast hL0sum
            have hfrac : (124 / 100 : ℝ) * (a : ℝ) / u =
                (124 / 100 : ℝ) * g := by
              rw [show (124 / 100 : ℝ) * (a : ℝ) / u =
                  (124 / 100 : ℝ) * ((a : ℝ) / u) by ring, hagu]
            rw [hL0sumR, hfrac] at h
            have hL0sigR : ((L0.map (sigma d)).sum : ℝ) = (InitSum : ℝ) := by
              rw [hL0sig]
            rwa [hL0sigR] at h
          have hdeltaLastR : (deltaLast T : ℝ) =
              (M : ℝ) + (InitSum : ℝ) - (sigma (d + 1) a : ℝ) := by
            unfold deltaLast
            rw [hTcard, hpoolM]
            have hle : sigma (d + 1) a ≤ M + InitSum := by
              have h := sigma_le_pool_add_sum T
              rw [hTcard, hpoolM] at h
              exact h
            rw [Nat.cast_sub hle]
            push_cast
            ring
          have hdeltaLast_ge : (M : ℝ) - p -
              (t : ℝ) * ((124 / 100 : ℝ) * g) ≤ (deltaLast T : ℝ) := by
            linarith only [hdeltaLastR, hsigpartR, hsigcost']
          have hdeltaDef_ge : (deltaLast T : ℝ) ≤ (deltaDef T : ℝ) := by
            have hdec := deltaDef_last_decomposition T
            have hsum0 : 0 ≤ ∑ s : Fin n, deltaDef (sliceAt T s) := Nat.zero_le _
            have hle : deltaLast T ≤ deltaDef T := by omega
            exact_mod_cast hle
          have hDel_ge : (M : ℝ) - p -
              (t : ℝ) * ((124 / 100 : ℝ) * g) ≤ (deltaDef Q : ℝ) := by
            rw [hTdelta] at hdeltaDef_ge
            linarith
          by_cases hlam32 : 32 ≤ (M : ℝ) / g
          · have hlarge := large_lambda_ineq hlam32
            have hmulcost := mul_le_mul_of_nonneg_right htbound
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 124 / 100) (le_of_lt hg_pos))
            have hpcost : p + (t : ℝ) * ((124 / 100 : ℝ) * g) ≤
                (((81 / 25 : ℝ) + (2387 / 1250 : ℝ) *
                  Real.logb 2 ((M : ℝ) / g)) * g) := by
              nlinarith only [hmulcost, hp_le_2g, hg_pos]
            have hlamg : ((M : ℝ) / g) * g = (M : ℝ) := by
              field_simp [hg_pos.ne']
            have hhalf : (((81 / 25 : ℝ) + (2387 / 1250 : ℝ) *
                Real.logb 2 ((M : ℝ) / g)) * g) ≤ (M : ℝ) / 2 := by
              have := mul_le_mul_of_nonneg_right hlarge (le_of_lt hg_pos)
              linarith
            have hMle2Del : (M : ℝ) ≤ 2 * (deltaDef Q : ℝ) := by
              linarith
            have hreal : (((d + 1 : ℕ) : ℝ) * (M : ℝ)) ≤
                24 * (sigma (d + 1) a : ℝ) +
                  2 * ((d + 1 : ℕ) : ℝ) * (deltaDef Q : ℝ) := by
              have hkpos : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by positivity
              have hmul := mul_le_mul_of_nonneg_left hMle2Del hkpos
              have hsig0 : 0 ≤ 24 * (sigma (d + 1) a : ℝ) := by positivity
              nlinarith only [hmul, hsig0]
            exact finish_bound M rfl hreal
          · have hlam_lt : (M : ℝ) / g < 32 := by linarith
            have hlam_pos : 0 < (M : ℝ) / g := by positivity
            have hloglt : Real.logb 2 ((M : ℝ) / g) < 5 := by
              have hmono := Real.logb_lt_logb (b := 2)
                (by norm_num : (1 : ℝ) < 2) hlam_pos hlam_lt
              have h32 : Real.logb 2 (32 : ℝ) = 5 := by
                rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.logb_pow]
                have hlog22 : Real.logb 2 (2 : ℝ) = 1 :=
                  Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
                rw [hlog22]
                norm_num
              simpa [h32] using hmono
            have ht_le9R : (t : ℝ) ≤ 9 := by
              have h80 : (77 / 50 : ℝ) * 5 + 1 = 87 / 10 := by norm_num
              nlinarith only [htbound, hloglt]
            have hp_cost_le24 : p + (t : ℝ) * ((124 / 100 : ℝ) * g) ≤ 24 * g := by
              have htcost : (t : ℝ) * ((124 / 100 : ℝ) * g) ≤
                  9 * ((124 / 100 : ℝ) * g) :=
                mul_le_mul_of_nonneg_right ht_le9R
                  (mul_nonneg (by norm_num : (0 : ℝ) ≤ 124 / 100) (le_of_lt hg_pos))
              nlinarith only [hp_le_2g, htcost, hg_pos]
            have hMle : (M : ℝ) ≤ 24 * g + (deltaDef Q : ℝ) := by
              linarith
            have hreal : (((d + 1 : ℕ) : ℝ) * (M : ℝ)) ≤
                24 * (sigma (d + 1) a : ℝ) +
                  2 * ((d + 1 : ℕ) : ℝ) * (deltaDef Q : ℝ) := by
              have hkpos : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by positivity
              have hmul := mul_le_mul_of_nonneg_left hMle hkpos
              have hΔ0 : 0 ≤ ((d + 1 : ℕ) : ℝ) * (deltaDef Q : ℝ) := by positivity
              nlinarith only [hmul, hLoom, hΔ0]
            exact finish_bound M rfl hreal
    have hc := hMmax c
    exact le_trans (Nat.mul_le_mul_left _ hc) hMtarget

end

end Arrangement
