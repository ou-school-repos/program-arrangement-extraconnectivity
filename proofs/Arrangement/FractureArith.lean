import Arrangement.CrossTop

/-!
# Arithmetic of the power-of-two partition gap

`E_seq j = Σ_{i<j} popcount i` (maximum number of cube edges on `j` vertices).
This file proves the arithmetic content of `PartitionGapArithmetic`:

* `E_complement`:  `E(2^d − s) + d·s = E(2^d) + E(s)` for `s ≤ 2^d`;
* `phi_ge`: `Φ_d(s) := (d−1)s − 2E(s) ≥ d−1` for `1 ≤ s < 2^(d−1)`, `d ≥ 2`.
  Equivalently the two-part gap `E(a) + E(b) + b + (d−1) ≤ E(2^d)` for
  `a + b = 2^d`, `1 ≤ b < a`.
-/

namespace Arrangement

/-- Top-bit split of `E_seq`: `E(2^j + x) = E(2^j) + E(x) + x` for `x ≤ 2^j`. -/
lemma E_two_pow_add' (j x : ℕ) (hx : x ≤ 2 ^ j) :
    E_seq (2 ^ j + x) = E_seq (2 ^ j) + E_seq x + x := by
  have h := E_seq_sum_decomposition (j + 1) x (by simpa using hx)
  simpa using h

lemma E_two_pow_succ (j : ℕ) : E_seq (2 ^ (j + 1)) = 2 * E_seq (2 ^ j) + 2 ^ j := by
  rw [pow_succ, mul_comm, E_seq_even]

lemma E_complement (d s : ℕ) (hs : s ≤ 2 ^ d) :
    (E_seq (2 ^ d - s) : ℤ) + d * s = E_seq (2 ^ d) + E_seq s := by
  induction d generalizing s with
  | zero =>
    have : s = 0 ∨ s = 1 := by simp at hs; omega
    rcases this with rfl | rfl <;> simp [E_seq, popcount]
  | succ d ih =>
    have hpow := E_seq_pow d
    have hpowZ : (2 * E_seq (2 ^ d) : ℤ) = d * 2 ^ d := by exact_mod_cast hpow
    have hsucc : (E_seq (2 ^ (d + 1)) : ℤ) = 2 * E_seq (2 ^ d) + 2 ^ d := by
      exact_mod_cast E_two_pow_succ d
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
    by_cases hle : s ≤ 2 ^ d
    · have hx : 2 ^ d - s ≤ 2 ^ d := Nat.sub_le _ _
      have heq : 2 ^ (d + 1) - s = 2 ^ d + (2 ^ d - s) := by omega
      have h := E_two_pow_add' d (2 ^ d - s) hx
      have hih := ih s hle
      rw [heq]
      have hcast : ((2 ^ d - s : ℕ) : ℤ) = 2 ^ d - s := by
        rw [Nat.cast_sub hle]; push_cast; ring
      have h' : (E_seq (2 ^ d + (2 ^ d - s)) : ℤ) =
          E_seq (2 ^ d) + E_seq (2 ^ d - s) + ((2 ^ d : ℤ) - s) := by
        rw [h]; push_cast [hcast]; ring
      rw [h', hsucc]
      push_cast
      linarith
    · have hgt : 2 ^ d < s := by omega
      obtain ⟨x, rfl⟩ : ∃ x, s = 2 ^ d + x := ⟨s - 2 ^ d, by omega⟩
      have hx : x ≤ 2 ^ d := by omega
      have heq : 2 ^ (d + 1) - (2 ^ d + x) = 2 ^ d - x := by omega
      have hih := ih x hx
      have h := E_two_pow_add' d x hx
      rw [heq, h]
      push_cast
      rw [hsucc]
      nlinarith [hih, hpowZ]

/-- Nonnegativity of `Φ(u) = (e+1)u − 2E(u)` on `[0, 2^(e+1)]`, given the gap bound
below `2^(e+1)`. -/
lemma phi_nonneg_of_ih (e : ℕ)
    (ih : ∀ s : ℕ, 1 ≤ s → s < 2 ^ (e + 1) →
      (e : ℤ) + 1 ≤ (e + 1) * s - 2 * E_seq s)
    (u : ℕ) (hu : u ≤ 2 ^ (e + 1)) :
    0 ≤ ((e : ℤ) + 1) * u - 2 * E_seq u := by
  rcases Nat.eq_zero_or_pos u with rfl | hpos
  · simp [E_seq]
  rcases lt_or_eq_of_le hu with hlt | heq
  · have := ih u hpos hlt
    linarith
  · subst heq
    have hp : (2 * E_seq (2 ^ (e + 1)) : ℤ) = (e + 1 : ℕ) * 2 ^ (e + 1) := by
      exact_mod_cast E_seq_pow (e + 1)
    push_cast at hp ⊢
    linarith

/-- **Two-part gap.** For `d = e + 2` and `1 ≤ s < 2^(d-1)`:
`(d−1)s − 2E(s) ≥ d−1`. -/
theorem phi_ge (e : ℕ) (s : ℕ) (h1 : 1 ≤ s) (h2 : s < 2 ^ (e + 1)) :
    (e : ℤ) + 1 ≤ (e + 1) * s - 2 * E_seq s := by
  induction e generalizing s with
  | zero =>
    have : s = 1 := by simp at h2; omega
    subst this
    simp [E_seq, popcount]
  | succ e ih =>
    have hpow : (2 : ℕ) ^ (e + 1 + 1) = 2 * 2 ^ (e + 1) := by rw [pow_succ]; ring
    rcases Nat.even_or_odd' s with ⟨t, rfl | rfl⟩
    · -- s = 2t
      have ht1 : 1 ≤ t := by omega
      have ht2 : t < 2 ^ (e + 1) := by omega
      have hih := ih t ht1 ht2
      have hE : (E_seq (2 * t) : ℤ) = 2 * E_seq t + t := by
        exact_mod_cast E_seq_even t
      push_cast
      rw [hE]
      nlinarith [hih]
    · -- s = 2t + 1
      have hle : t + 1 ≤ 2 ^ (e + 1) := by omega
      have hE : (E_seq (2 * t + 1) : ℤ) = E_seq t + E_seq (t + 1) + t := by
        exact_mod_cast E_seq_odd t
      have hnn := phi_nonneg_of_ih e ih (t + 1) hle
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · simp [E_seq, popcount]
      · have hih := ih t htpos (by omega)
        push_cast at hnn ⊢
        rw [hE]
        nlinarith [hih, hnn]

/-- Two-part gap in `ℕ` form: `a + b = 2^(e+2)`, `1 ≤ b < 2^(e+1)`. -/
theorem two_part_gap (e a b : ℕ) (hab : a + b = 2 ^ (e + 2)) (hb1 : 1 ≤ b)
    (hb2 : b < 2 ^ (e + 1)) :
    E_seq a + E_seq b + b + (e + 1) ≤ E_seq (2 ^ (e + 2)) := by
  have hb : b ≤ 2 ^ (e + 2) := by
    have : 2 ^ (e + 1) ≤ 2 ^ (e + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hc := E_complement (e + 2) b hb
  have ha : 2 ^ (e + 2) - b = a := by omega
  rw [ha] at hc
  have hphi := phi_ge e b hb1 hb2
  have : (E_seq a : ℤ) + E_seq b + b + (e + 1) ≤ E_seq (2 ^ (e + 2)) := by
    push_cast at hc
    nlinarith [hc, hphi]
  exact_mod_cast this

lemma fz_foldr_max_le (l : List ℕ) (y : ℕ) (h : ∀ x ∈ l, x ≤ y) :
    l.foldr max 0 ≤ y := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr]
    exact max_le (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

lemma fz_le_foldr_max (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.foldr]
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

lemma fz_foldr_max_mem (l : List ℕ) (hne : l ≠ []) (hpos : ∀ a ∈ l, 0 < a) :
    l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    simp only [List.foldr]
    by_cases ht : t = []
    · subst ht; simp
    · have := ih ht (fun x hx => hpos x (by simp [hx]))
      rcases max_choice a (t.foldr max 0) with h | h
      · rw [h]; simp
      · rw [h]; simp [this]

lemma fz_length_le_sum (l : List ℕ) (hpos : ∀ a ∈ l, 0 < a) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have := ih (fun x hx => hpos x (by simp [hx]))
    have := hpos a (by simp)
    omega

lemma fz_foldr_max_lt_sum (l : List ℕ) (hpos : ∀ a ∈ l, 0 < a) (hlen : 2 ≤ l.length) :
    l.foldr max 0 < l.sum := by
  induction l with
  | nil => simp at hlen
  | cons a t ih =>
    simp only [List.foldr, List.sum_cons]
    have ha := hpos a (by simp)
    have ht : t ≠ [] := by rintro rfl; simp at hlen
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil t ht
    have hxp := hpos x (by simp [hx])
    have hxs : x ≤ t.sum := by
      have := fz_le_foldr_max t x hx
      exact this.trans (foldr_max_le_sum t)
    have hmle := foldr_max_le_sum t
    have : 0 < t.sum := by omega
    omega

/-- **Power-of-two partition gap** (`PartitionGapArithmetic`): every partition of
`2^d` into at least two positive parts other than `(h,h)`, `h = 2^(d-1)`, satisfies
`Σ E(parts) + 2^d + (d−1) ≤ E(2^d) + max parts`. -/
theorem partition_gap_arith (d : ℕ) (l : List ℕ) (hd : 1 ≤ d) (hpos : ∀ a ∈ l, 0 < a)
    (hlen : 2 ≤ l.length) (hsum : l.sum = 2 ^ d)
    (hne : l ≠ [2 ^ (d - 1), 2 ^ (d - 1)]) :
    (l.map E_seq).sum + 2 ^ d + (d - 1) ≤ E_seq (2 ^ d) + l.foldr max 0 := by
  induction d generalizing l with
  | zero => omega
  | succ d ih =>
    simp only [Nat.add_sub_cancel] at hne ⊢
    have hlne : l ≠ [] := by rintro rfl; simp at hlen
    set M := l.foldr max 0 with hM
    have hMmem : M ∈ l := fz_foldr_max_mem l hlne hpos
    have hMpos : 0 < M := hpos M hMmem
    set l' := l.erase M with hl'
    have hperm : l.Perm (M :: l') := List.perm_cons_erase hMmem
    have hl'pos : ∀ a ∈ l', 0 < a := fun a ha => hpos a (List.mem_of_mem_erase ha)
    have hl'len : l'.length + 1 = l.length := by
      have := hperm.length_eq; simp at this; omega
    have hsum' : M + l'.sum = 2 ^ (d + 1) := by
      have := hperm.sum_eq; simp at this; omega
    have hEsum : (l.map E_seq).sum = E_seq M + (l'.map E_seq).sum := by
      have := (hperm.map E_seq).sum_eq; simpa using this
    set N := l'.sum with hN
    set M' := l'.foldr max 0 with hM'
    have hl'ne : l' ≠ [] := by rintro h; rw [h] at hl'len; simp at hl'len; omega
    have hNpos : 1 ≤ N := by
      have := fz_length_le_sum l' hl'pos
      have : 1 ≤ l'.length := by
        rcases l' with _ | ⟨x, t⟩
        · exact absurd rfl hl'ne
        · simp
      omega
    have hM'le : M' ≤ M := fz_foldr_max_le l' M (fun x hx =>
      fz_le_foldr_max l x (List.mem_of_mem_erase hx))
    have hM'N : M' ≤ N := foldr_max_le_sum l'
    have hlist : (l'.map E_seq).sum + N - M' ≤ E_seq N := E_seq_list_sum_le l' M' le_rfl
    have hpow2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
    have hdl : d < 2 ^ d := Nat.lt_two_pow_self
    -- Reduction: goal is `E M + ΣE l' + 2^(d+1) + d ≤ E(2^(d+1)) + M`
    rw [hEsum]
    rcases lt_trichotomy M (2 ^ d) with hlt | heq | hgt
    · -- M < h : use b = M
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := by
        rcases d with _ | e
        · simp at hlt; omega
        · exact ⟨e, rfl⟩
      have e1 : (2 : ℕ) ^ (e + 1) = 2 * 2 ^ e := by ring
      have e2 : (2 : ℕ) ^ (e + 2) = 4 * 2 ^ e := by ring
      have e3 : (2 : ℕ) ^ (e + 1 + 1) = 4 * 2 ^ e := by ring
      have := two_part_gap e N M (by omega) hMpos (by simpa using hlt)
      simp only [show e + 1 + 1 = e + 2 from rfl] at *
      omega
    · -- M = h
      have hNh : N = 2 ^ d := by omega
      by_cases hl1 : l'.length = 1
      · exfalso
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl1
        have hxN : x = 2 ^ d := by
          have : N = x := by rw [hN, hx]; simp
          omega
        apply hne
        have hp : l.Perm [2 ^ d, 2 ^ d] := by
          have := hperm; rw [hx, heq, hxN] at this; exact this
        have : l.Perm (List.replicate 2 (2 ^ d)) := by simpa using hp
        simpa using List.perm_replicate.mp this
      · have hl2 : 2 ≤ l'.length := by
          have : 1 ≤ l'.length := by
            rcases l' with _ | ⟨x, t⟩
            · exact absurd rfl hl'ne
            · simp
          omega
        have hlt' := fz_foldr_max_lt_sum l' hl'pos hl2
        obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := by
          rcases d with _ | e
          · have := fz_length_le_sum l' hl'pos; simp at hNh; omega
          · exact ⟨e, rfl⟩
        have e1 : (2 : ℕ) ^ (e + 1) = 2 * 2 ^ e := by ring
        have e2 : (2 : ℕ) ^ (e + 2) = 4 * 2 ^ e := by ring
        have e3 : (2 : ℕ) ^ (e + 1 + 1) = 4 * 2 ^ e := by ring
        by_cases hhalf : l' = [2 ^ e, 2 ^ e]
        · have hMp : M' = 2 ^ e := by
            rw [hM', hhalf]; simp
          have hE1 := E_two_pow_succ e
          have hE2 := E_two_pow_succ (e + 1)
          have hE' : (l'.map E_seq).sum = 2 * E_seq (2 ^ e) := by
            rw [hhalf]; simp; ring
          have hlt2 : e < 2 ^ e := Nat.lt_two_pow_self
          have hMh : M = 2 ^ (e + 1) := heq
          have hEM : E_seq M = E_seq (2 ^ (e + 1)) := by rw [hMh]
          simp only [show e + 1 + 1 = e + 2 from rfl] at *
          omega
        · have hih := ih l' (by omega) hl'pos hl2 hNh (by simpa using hhalf)
          have hlt'' : M' < N := hlt'
          have hih' : (l'.map E_seq).sum + 2 ^ (e + 1) + e ≤
              E_seq (2 ^ (e + 1)) + M' := by
            have := hih
            simp only [Nat.add_sub_cancel] at this
            exact this
          have hMh : M = 2 ^ (e + 1) := heq
          have hEM : E_seq M = E_seq (2 ^ (e + 1)) := by rw [hMh]
          have hE2 := E_two_pow_succ (e + 1)
          simp only [show e + 1 + 1 = e + 2 from rfl] at *
          omega
    · -- M > h : use b = N
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := by
        rcases d with _ | e
        · simp at hgt; omega
        · exact ⟨e, rfl⟩
      have e1 : (2 : ℕ) ^ (e + 1) = 2 * 2 ^ e := by ring
      have e2 : (2 : ℕ) ^ (e + 2) = 4 * 2 ^ e := by ring
      have e3 : (2 : ℕ) ^ (e + 1 + 1) = 4 * 2 ^ e := by ring
      have := two_part_gap e M N (by omega) hNpos (by omega)
      simp only [show e + 1 + 1 = e + 2 from rfl] at *
      omega

end Arrangement
