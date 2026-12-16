import Arrangement.LevRudnevSlice2
import Arrangement.LevRudnevBox

/-!
# Slice sizes: general monotonicity, anti-monotonicity in the slice index, face bound,
and the σ-decomposition `σ_{d+1}(m) = α_0(m) + ∑_c σ_d(α_c(m))`
-/

namespace Arrangement

theorem alpha_mono (d c : ℕ) {m m' : ℕ} (h : m ≤ m') : alpha d c m ≤ alpha d c m' := by
  induction m', h using Nat.le_induction with
  | base => exact le_refl _
  | succ m' _ ih => exact le_trans ih (alpha_mono_succ d c m')

theorem alpha_anti : ∀ d c m, alpha d (c + 1) m ≤ alpha d c m := by
  intro d
  induction d with
  | zero => intro c m; simp only [alpha]; split_ifs <;> omega
  | succ d ih =>
    intro c m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [alpha_zero_size]
    obtain ⟨s, i, hi, hs, ht, hex, hB, hB2⟩ := shell_data d m hm
    rw [alpha_succ_unfold d (c + 1) m hm hi ht, alpha_succ_unfold d c m hm hi ht]
    by_cases hi0 : i = 0
    · subst hi0
      have hF : fsz (d + 2) ((d + 2) * s + 0) = s ^ (d + 1) := by
        rw [fsz_eq (by omega) (by omega)]; simp
      rw [hF] at hB2
      simp only [ite_true]
      split_ifs <;> omega
    · simp only [hi0, ite_false]
      have := ih c (m - chainSize (d + 2) ((d + 2) * s + i))
      split_ifs <;> first | omega | exact Nat.zero_le _

/-- Slice of an initial segment contained in a face of the next box. -/
lemma alpha_le_face (d s j c r : ℕ) (hs : 1 ≤ s) (hj : j < d + 1) (hc : c ≤ s)
    (hr : r ≤ (s + 1) ^ (j + 1) * s ^ (d - j)) : alpha d c r ≤ (s + 1) ^ j * s ^ (d - j) := by
  refine le_trans (alpha_mono d c hr) ?_
  rcases Nat.lt_or_ge j d with hjd | hjd
  · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hN : 0 < d' + 2 := by omega
    have hF : (s + 1) ^ (j + 1) * s ^ (d' + 1 - j) = chainSize (d' + 2) ((d' + 2) * s + (j + 1)) := by
      rw [chainSize_eq hN (by omega)]; congr 2; omega
    have := alpha_closed d' c ((d' + 2) * s + (j + 1)) (by nlinarith)
    have hmod : ((d' + 2) * s + (j + 1)) % (d' + 2) = j + 1 := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
    have hdv : ((d' + 2) * s + (j + 1)) / (d' + 2) = s := by
      rw [Nat.mul_add_div hN, Nat.div_eq_of_lt (by omega)]; simp
    rw [hF, this, hmod, hdv]
    simp only [show j + 1 ≠ 0 by omega, ite_false, hc, ite_true]
    rw [← hF]
    have : (s + 1) ^ (j + 1) * s ^ (d' + 1 - j) = (s + 1) * ((s + 1) ^ j * s ^ (d' + 1 - j)) := by ring
    rw [this]; exact le_of_eq (Nat.mul_div_cancel_left _ (by omega))
  · obtain rfl : d = j := by omega
    have e : (s + 1) ^ (d + 1) * s ^ (d - d) = (s + 1) ^ (d + 1) := by rw [Nat.sub_self]; simp
    have e2 : (s + 1) ^ d * s ^ (d - d) = (s + 1) ^ d := by rw [Nat.sub_self]; simp
    rw [e, e2, alpha_cube]
    split_ifs <;> omega

lemma sigma_add_face {e t x : ℕ} (he : 1 ≤ e) (ht : e ≤ t) (hx : x ≤ fsz e t) :
    sigma e (chainSize e t + x) = sigma e (chainSize e t) + sigma (e - 1) x := by
  rcases e with _ | _ | n
  · omega
  · have hp : 1 ≤ chainSize 1 t := chainSize_pos (by omega) (by simpa using ht)
    simp [sigma, show chainSize 1 t ≠ 0 by omega]
  · have hx' : x ≤ fsz (n + 2) t := hx
    have := sigma_shell (n := n) (t := t) (x := chainSize (n + 2) t + x) ht (Nat.le_add_right _ _)
      (by rw [chainSize_succ_eq (by omega)]; omega)
    simpa using this

theorem alpha_sigma : ∀ (d m N : ℕ), (m = 0 ∨ ext (d + 1) m < N) →
    sigma (d + 1) m = alpha d 0 m + ∑ c ∈ Finset.range N, sigma d (alpha d c m) := by
  intro d
  induction d with
  | zero =>
    intro m N h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [sigma, alpha]
    · simp [sigma, alpha, hm.ne', hm]
  | succ d ih =>
    intro m N h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [sigma_zero, alpha_zero_size]
    obtain ⟨s, i, hi, hs, ht, hex, hB, hB2⟩ := shell_data d m hm
    rcases h with h | h
    · omega
    rw [hex] at h
    have hN : 0 < d + 2 := by omega
    have hnt : d + 2 ≤ (d + 2) * s + i := by nlinarith
    have hsh := sigma_shell (n := d) (t := (d + 2) * s + i) hnt hB
      (by rw [chainSize_succ_eq hN]; omega)
    rw [hsh, Finset.sum_congr rfl (fun c _ => by rw [alpha_succ_unfold d c m hm hi ht]),
      alpha_succ_unfold d 0 m hm hi ht]
    set B := chainSize (d + 2) ((d + 2) * s + i) with hBd
    by_cases hi0 : i = 0
    · subst hi0
      simp only [ite_true]
      have hI : chainSize (d + 1) ((d + 1) * s + 0) = s ^ (d + 1) := by
        rw [chainSize_eq (by omega) (by omega)]; simp
      have hB' : B = s * s ^ (d + 1) := by
        rw [hBd, chainSize_eq hN (by omega : 0 < d + 2)]; simp; ring
      have hcap := box_cap_s (d := d + 1) (s := s) (j := 0) (by omega) (by omega) hs
      rw [hI] at hcap
      have hsum : ∑ c ∈ Finset.range N,
          sigma (d + 1) (if c < s then s ^ (d + 1) else if c = s then m - B else 0) =
          s * sigma (d + 1) (s ^ (d + 1)) + sigma (d + 1) (m - B) := by
        rw [← sum_trunc2 (sigma (d + 1) (s ^ (d + 1))) (sigma (d + 1) (m - B)) (N := N) (by omega)]
        apply Finset.sum_congr rfl; intro c _; split_ifs <;> simp [sigma_zero]
      have h0s : 0 < s := hs
      rw [hsum, hB', hcap]
      simp only [h0s, ite_true]
      ring
    · simp only [hi0, ite_false]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj : j < d + 1 := by omega
      set C := chainSize (d + 1) ((d + 1) * s + j) with hCd
      have hBC : B = (s + 1) * C := by
        rw [hBd, hCd, chainSize_eq hN hi, chainSize_eq (by omega) hj,
          show d + 2 - (j + 1) = d + 1 - j by omega]; ring
      have hdiv : B / (s + 1) = C := by rw [hBC]; exact Nat.mul_div_cancel_left _ (by omega)
      have hF : fsz (d + 2) ((d + 2) * s + (j + 1)) = (s + 1) ^ (j + 1) * s ^ (d - j) := by
        rw [fsz_eq hN hi]; congr 2; omega
      have hrF : m - B ≤ (s + 1) ^ (j + 1) * s ^ (d - j) := by
        rw [← hF]; omega
      have hfC : fsz (d + 1) ((d + 1) * s + j) = (s + 1) ^ j * s ^ (d - j) := by
        rw [fsz_eq (by omega) hj]; simp
      have hterm : ∀ c, c ≤ s → sigma (d + 1) (C + alpha d c (m - B)) =
          sigma (d + 1) C + sigma d (alpha d c (m - B)) := by
        intro c hc
        have := sigma_add_face (e := d + 1) (t := (d + 1) * s + j) (x := alpha d c (m - B))
          (by omega) (by nlinarith) (by rw [hfC]; exact alpha_le_face d s j c _ hs hj hc hrF)
        simpa using this
      have hsum : ∑ c ∈ Finset.range N,
          sigma (d + 1) (if c ≤ s then C + alpha d c (m - B) else 0) =
          (s + 1) * sigma (d + 1) C + ∑ c ∈ Finset.range (s + 1), sigma d (alpha d c (m - B)) := by
        have h1 : ∀ c ∈ Finset.range N, sigma (d + 1) (if c ≤ s then C + alpha d c (m - B) else 0) =
            (if c ≤ s then sigma (d + 1) C + sigma d (alpha d c (m - B)) else 0) := by
          intro c _
          by_cases hc : c ≤ s
          · simp only [hc, ite_true]; exact hterm c hc
          · simp only [hc, ite_false, sigma_zero]
        rw [Finset.sum_congr rfl h1,
          sum_trunc (fun c => sigma (d + 1) C + sigma d (alpha d c (m - B))) (by omega),
          Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hr : m - B = 0 ∨ ext (d + 1) (m - B) < s + 1 := by
        rcases Nat.eq_zero_or_pos (m - B) with h0 | h0
        · exact Or.inl h0
        · right
          have := ext_resid (d := d) (s := s) (i := j + 1) (r := m - B) hi hs h0 (by omega)
          omega
      have hih := ih (m - B) (s + 1) hr
      have hcap := box_cap_s1 (d := d + 1) (s := s) (j := j) (by omega) hj hs
      rw [← hCd, ← hBC] at hcap
      rw [hdiv, hsum, hcap, hih]
      simp only [Nat.zero_le, ite_true]
      omega

lemma le_chainIdx {n t x : ℕ} (hn : 0 < n) (_ht : n ≤ t) (hx : 1 ≤ x) (h : chainSize n t ≤ x) :
    t ≤ chainIdx n x := by
  obtain ⟨u1, u2, u3⟩ := chainIdx_spec hn hx
  by_contra hc
  have := chainSize_le_of_le hn (show n ≤ chainIdx n x + 1 by omega) (show chainIdx n x + 1 ≤ t by omega)
  omega

lemma chainSize_pred_lt {n t : ℕ} (hn : 0 < n) (ht : n ≤ t) :
    chainSize n (t - 1) < chainSize n t := by
  rcases ht.eq_or_lt with h | h
  · subst h
    have h0 : chainSize n (n - 1) = 0 := by
      have := chainSize_eq (n := n) (s := 0) (i := n - 1) hn (by omega)
      rw [show n * 0 + (n - 1) = n - 1 by simp] at this
      rw [this, show n - (n - 1) = 1 by omega]; simp
    rw [h0, chainSize_n hn]; omega
  · have := chainSize_succ_lt hn (show n ≤ t - 1 by omega)
    rwa [show t - 1 + 1 = t by omega] at this

/-- The number of slices of the `a`-point prefix that can be nonempty. -/
def kedge (n a : ℕ) : ℕ := chainIdx n (a - 1) / n + 1

lemma chainIdx_one (m : ℕ) : chainIdx 1 m = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · decide
  · exact chainIdx_eq (by omega) (by omega) (by simp [chainSize, Nat.mod_one])
      (by simp [chainSize, Nat.mod_one])

theorem alpha_vanish (k c a : ℕ) (hc : kedge (k + 1) a ≤ c) : alpha k c a = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact alpha_zero_size k c
  rcases k with _ | d
  · unfold kedge at hc
    rw [chainIdx_one, Nat.div_one] at hc
    simp only [alpha]; rw [ite_eq_right (by omega)]
  · obtain ⟨s, i, hi, hs, ht, hex, hB, hB2⟩ := shell_data d a ha
    have hN : 0 < d + 2 := by omega
    have hnt : d + 2 ≤ (d + 2) * s + i := by nlinarith
    unfold kedge at hc
    rw [alpha_succ_unfold d c a ha hi ht]
    set K := chainIdx (d + 2) (a - 1) / (d + 2) with hK
    set B := chainSize (d + 2) ((d + 2) * s + i) with hBd
    clear_value K
    by_cases hi0 : i = 0
    · subst hi0
      simp only [ite_true]
      have hKs : s - 1 ≤ K := by
        rcases Nat.lt_or_ge s 2 with h2 | h2
        · omega
        · have hbig : d + 2 ≤ (d + 2) * s + 0 - 1 := by
            have := Nat.mul_le_mul_left (d + 2) h2; omega
          have hge := le_chainIdx (n := d + 2) (t := (d + 2) * s + 0 - 1) (x := a - 1) hN
            hbig (by
              have := chainSize_pos hN hbig
              have := chainSize_pred_lt hN hnt
              omega) (by have := chainSize_pred_lt hN hnt; omega)
          rw [hK]
          have : s - 1 ≤ ((d + 2) * s + 0 - 1) / (d + 2) := by
            rw [Nat.le_div_iff_mul_le hN]
            obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            have e1 : (d + 2) * (s' + 1) = (d + 2) * s' + (d + 2) := by ring
            have e2 : s' * (d + 2) = (d + 2) * s' := by ring
            omega
          exact le_trans this (Nat.div_le_div_right hge)
      split_ifs with h1 h2
      · omega
      · subst h2
        by_contra hne
        have hgt : B + 1 ≤ a := by omega
        have := le_chainIdx (n := d + 2) (t := (d + 2) * c + 0) (x := a - 1) hN hnt (by
          have := chainSize_pos hN hnt; omega) (by omega)
        have h3 : c ≤ K := by
          rw [hK]; rw [Nat.le_div_iff_mul_le hN]
          calc c * (d + 2) = (d + 2) * c + 0 := by ring
            _ ≤ _ := this
        omega
      · rfl
    · simp only [hi0, ite_false]
      rw [ite_eq_right]
      intro hcs
      have hbig : d + 2 ≤ (d + 2) * s + i - 1 := by
        have := Nat.mul_le_mul_left (d + 2) hs; have := Nat.pos_of_ne_zero hi0; omega
      have hge := le_chainIdx (n := d + 2) (t := (d + 2) * s + i - 1) (x := a - 1) hN
        hbig (by
          have := chainSize_pos hN hbig
          have := chainSize_pred_lt hN hnt
          omega) (by have := chainSize_pred_lt hN hnt; omega)
      have : s ≤ K := by
        rw [hK, Nat.le_div_iff_mul_le hN]
        calc s * (d + 2) = (d + 2) * s := by ring
          _ ≤ (d + 2) * s + i - 1 := by have := Nat.pos_of_ne_zero hi0; omega
          _ ≤ _ := hge
      omega

lemma alpha_vanish_le (k c m a : ℕ) (h : m ≤ a) (hc : kedge (k + 1) a ≤ c) : alpha k c m = 0 := by
  have := alpha_mono k c h
  have := alpha_vanish k c a hc
  omega

/-- Slice sizes of every `m ≤ a` add up to `m` over the first `kedge a` slices. -/
theorem alpha_sum_kedge (k m a : ℕ) (h : m ≤ a) :
    ∑ c ∈ Finset.range (kedge (k + 1) a), alpha k c m = m := by
  have hs := alpha_sum k m (kedge (k + 1) a + ext (k + 1) m + 1) (Or.inr (by omega))
  have hsub : ∑ c ∈ Finset.range (kedge (k + 1) a), alpha k c m =
      ∑ c ∈ Finset.range (kedge (k + 1) a + ext (k + 1) m + 1), alpha k c m := by
    apply Finset.sum_subset
    · intro c hc; simp only [Finset.mem_range] at *; omega
    · intro c _ hnc
      simp only [Finset.mem_range, not_lt] at hnc
      exact alpha_vanish_le k c m a h hnc
  rw [hsub]; exact hs

theorem alpha_sigma_kedge (k m a : ℕ) (h : m ≤ a) :
    sigma (k + 1) m = alpha k 0 m + ∑ c ∈ Finset.range (kedge (k + 1) a), sigma k (alpha k c m) := by
  rw [alpha_sigma k m (kedge (k + 1) a + ext (k + 1) m + 1) (Or.inr (by omega))]
  congr 1
  symm
  apply Finset.sum_subset
  · intro c hc; simp only [Finset.mem_range] at *; omega
  · intro c _ hnc
    simp only [Finset.mem_range, not_lt] at hnc
    rw [alpha_vanish_le k c m a h hnc, sigma_zero]

end Arrangement
