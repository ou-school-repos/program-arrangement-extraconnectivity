import Arrangement.LevRudnevLemma

/-!
# Slice sizes of the cube-order prefix along coordinate 1 (Lev–Rudnev, Step 1.3 / nested family)

`alpha d c m` is the size of the `c`-th slice (along the first coordinate) of the `m`-point initial
segment of the cube order in dimension `d`.  Defined arithmetically from the shell recursion.
-/

namespace Arrangement

/-- Slice size `α^{(d)}_c(m)`, `d ≥ 1` given as `d+1`. -/
def alpha : ℕ → ℕ → ℕ → ℕ
  | 0, c, m => if c < m then 1 else 0
  | d + 1, c, m =>
    if m = 0 then 0 else
      let n := d + 2
      let t := chainIdx n m
      let s := t / n
      let i := t % n
      let B := chainSize n t
      if i = 0 then
        (if c < s then s ^ (n - 1) else if c = s then m - B else 0)
      else
        (if c ≤ s then B / (s + 1) + alpha d c (m - B) else 0)


/-- Largest first-coordinate extent of the `m`-point prefix in dimension `n`. -/
def ext (n m : ℕ) : ℕ := chainIdx n m / n

lemma alpha_zero_size (d c : ℕ) : alpha d c 0 = 0 := by
  cases d <;> simp [alpha]

lemma sum_trunc (f : ℕ → ℕ) {s N : ℕ} (h : s + 1 ≤ N) :
    ∑ c ∈ Finset.range N, (if c ≤ s then f c else 0) = ∑ c ∈ Finset.range (s + 1), f c := by
  induction N, h using Nat.le_induction with
  | base =>
    apply Finset.sum_congr rfl
    intro c hc; rw [Finset.mem_range] at hc; rw [ite_eq_left (by omega)]
  | succ N hN ih =>
    rw [Finset.sum_range_succ, ih]; have : ¬ (N ≤ s) := by omega
    simp [this]

lemma sum_trunc2 (a r : ℕ) {s N : ℕ} (h : s + 1 ≤ N) :
    ∑ c ∈ Finset.range N, (if c < s then a else if c = s then r else 0) = s * a + r := by
  induction N, h using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ]
    have : ∑ c ∈ Finset.range s, (if c < s then a else if c = s then r else 0) = s * a := by
      rw [Finset.sum_congr rfl (g := fun _ => a)]
      · simp
      · intro c hc; simp at hc; simp [hc]
    rw [this]; simp
  | succ N hN ih =>
    rw [Finset.sum_range_succ, ih]; have : ¬ (N < s) := by omega
    have h2 : N ≠ s := by omega
    simp [this, h2]


/-- Shell data for `m ≥ 1` in dimension `d+2`. -/
lemma shell_data (d m : ℕ) (hm : 1 ≤ m) :
    ∃ s i, i < d + 2 ∧ 1 ≤ s ∧ chainIdx (d + 2) m = (d + 2) * s + i ∧
      ext (d + 2) m = s ∧ chainSize (d + 2) ((d + 2) * s + i) ≤ m ∧
      m < chainSize (d + 2) ((d + 2) * s + i) + fsz (d + 2) ((d + 2) * s + i) := by
  have hN : 0 < d + 2 := by omega
  obtain ⟨h1, h2, h3⟩ := chainIdx_spec hN hm
  set t := chainIdx (d + 2) m with ht
  have e : t = (d + 2) * (t / (d + 2)) + t % (d + 2) := (Nat.div_add_mod t (d + 2)).symm
  have hi : t % (d + 2) < d + 2 := Nat.mod_lt _ hN
  have hs : 1 ≤ t / (d + 2) := by
    rw [Nat.le_div_iff_mul_le hN]; omega
  refine ⟨t / (d + 2), t % (d + 2), hi, hs, e, rfl, ?_, ?_⟩
  · rw [← e]; exact h2
  · rw [← e, ← chainSize_succ_eq hN]; exact h3

/-- A residue inside the shell has first-coordinate extent at most `s`. -/
lemma ext_resid {d s i r : ℕ} (hi : i < d + 2) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (h : r < fsz (d + 2) ((d + 2) * s + i)) : ext (d + 1) r ≤ s := by
  have hN : 0 < d + 1 := by omega
  rw [fsz_eq (by omega) hi] at h
  obtain ⟨T, hT1, hT2, hT3⟩ : ∃ T, d + 1 ≤ T ∧ T ≤ (d + 1) * (s + 1) ∧
      chainSize (d + 1) T = (s + 1) ^ i * s ^ (d + 2 - 1 - i) := by
    rcases Nat.lt_or_ge i (d + 1) with hlt | hge
    · refine ⟨(d + 1) * s + i, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · rw [chainSize_eq hN hlt]; congr 2
    · have : i = d + 1 := by omega
      subst this
      refine ⟨(d + 1) * (s + 1) + 0, ?_, by omega, ?_⟩
      · nlinarith
      · rw [chainSize_eq hN hN]; simp
  obtain ⟨u1, u2, u3⟩ := chainIdx_spec hN hr
  set u := chainIdx (d + 1) r
  have hu : u < T := by
    by_contra hc
    have := chainSize_le_of_le hN hT1 (not_lt.mp hc)
    omega
  unfold ext
  rw [Nat.div_le_iff_le_mul_add_pred hN]
  have e2 : (d + 1) * (s + 1) = (d + 1) * s + (d + 1) := by ring
  omega

lemma alpha_succ_unfold (d c m : ℕ) (hm : 1 ≤ m) {s i : ℕ} (hi : i < d + 2)
    (ht : chainIdx (d + 2) m = (d + 2) * s + i) :
    alpha (d + 1) c m =
      if i = 0 then (if c < s then s ^ (d + 1) else if c = s then m - chainSize (d + 2) ((d + 2) * s + i) else 0)
      else (if c ≤ s then chainSize (d + 2) ((d + 2) * s + i) / (s + 1)
              + alpha d c (m - chainSize (d + 2) ((d + 2) * s + i)) else 0) := by
  have hN : 0 < d + 2 := by omega
  have e1 : (d + 2) * s + i = chainIdx (d + 2) m := ht.symm
  have h1 : chainIdx (d + 2) m / (d + 2) = s := by
    rw [ht, Nat.mul_add_div hN, Nat.div_eq_of_lt hi]; simp
  have h2 : chainIdx (d + 2) m % (d + 2) = i := by
    rw [ht, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hi
  simp only [alpha, ite_eq_right (show m ≠ 0 by omega)]
  rw [h1, h2, ← ht]
  simp

theorem alpha_sum : ∀ (d m N : ℕ), (m = 0 ∨ ext (d + 1) m < N) →
    ∑ c ∈ Finset.range N, alpha d c m = m := by
  intro d
  induction d with
  | zero =>
    intro m N h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [alpha_zero_size]
    · rcases h with h | h
      · omega
      · have hext : ext 1 m = m := by
          unfold ext
          rw [Nat.div_one]
          apply chainIdx_eq (by omega) (by omega)
          · simp [chainSize, Nat.mod_one]
          · simp [chainSize, Nat.mod_one]
        rw [Nat.zero_add, hext] at h
        have := sum_trunc2 1 0 (s := m) (N := N) (by omega)
        simp only [alpha]
        rw [← Finset.sum_congr rfl (fun c _ => (show (if c < m then 1 else if c = m then 0 else 0) = (if c < m then 1 else 0) by split_ifs <;> rfl))] at *
        simpa using this
  | succ d ih =>
    intro m N h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [alpha_zero_size]
    · obtain ⟨s, i, hi, hs, ht, hex, hB, hB2⟩ := shell_data d m hm
      rcases h with h | h
      · omega
      · rw [hex] at h
        rw [Finset.sum_congr rfl (fun c _ => alpha_succ_unfold d c m hm hi ht)]
        have hN : 0 < d + 2 := by omega
        have hsN : s + 1 ≤ N := by omega
        set B := chainSize (d + 2) ((d + 2) * s + i) with hBdef
        by_cases hi0 : i = 0
        · subst hi0
          have hB' : B = s ^ (d + 2) := by
            rw [hBdef, Nat.add_zero, chainSize_eq hN hN]; simp
          simp only [ite_true]
          rw [sum_trunc2 _ _ hsN, hB']
          have : s * s ^ (d + 1) = s ^ (d + 2) := by ring
          omega
        · simp only [hi0, ite_false]
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          have hBC : B = (s + 1) * ((s + 1) ^ j * s ^ (d + 2 - (j + 1))) := by
            rw [hBdef, chainSize_eq hN hi]; ring
          have hdiv : B / (s + 1) = (s + 1) ^ j * s ^ (d + 2 - (j + 1)) := by
            rw [hBC]; exact Nat.mul_div_cancel_left _ (by omega)
          rw [hdiv]
          set C := (s + 1) ^ j * s ^ (d + 2 - (j + 1))
          rw [sum_trunc (fun c => C + alpha d c (m - B)) hsN, Finset.sum_add_distrib]
          have hr : m - B = 0 ∨ ext (d + 1) (m - B) < s + 1 := by
            rcases Nat.eq_zero_or_pos (m - B) with h0 | h0
            · exact Or.inl h0
            · right
              have := ext_resid (d := d) (s := s) (i := j + 1) (r := m - B) hi hs h0 (by omega)
              omega
          rw [ih (m - B) (s + 1) hr]
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
          omega

end Arrangement
