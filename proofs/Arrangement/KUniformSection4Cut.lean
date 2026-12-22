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


end

end Arrangement
