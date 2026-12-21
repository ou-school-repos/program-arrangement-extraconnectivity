import Arrangement.FractureArith
import Arrangement.CubeClosureArithmetic

/-!
# Arithmetic for the secondary fracture gap

Arithmetic input for the secondary fracture gap (paper Conjecture
`secondary-gap`).
-/

namespace Arrangement

/-! ## Exact values below powers of two -/

lemma E_seq_two_pow_sub_one (e : ℕ) (he : 1 ≤ e) :
    E_seq (2 ^ e - 1) + e = e * 2 ^ (e - 1) := by
  have hpos : 0 < 2 ^ e := pow_pos (by norm_num) e
  have hpos1 : 1 ≤ 2 ^ e := by omega
  have hrec : E_seq (2 ^ e) = E_seq (2 ^ e - 1) + e := by
    have hsub : 2 ^ e - 1 + 1 = 2 ^ e := Nat.sub_add_cancel hpos1
    conv_lhs => rw [← hsub]
    change E_seq (2 ^ e - 1) + popcount (2 ^ e - 1) = _
    rw [popcount_two_pow_sub_one]
  have hpow := E_seq_pow e
  have hsplit : 2 ^ e = 2 * 2 ^ (e - 1) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega]
    rw [pow_succ]
    ring
  have h2 : 2 * (E_seq (2 ^ e - 1) + e) = 2 * (e * 2 ^ (e - 1)) := by
    rw [← hrec, hpow, hsplit]
    ring
  omega

lemma popcount_two_pow_sub_two (e : ℕ) (he : 1 ≤ e) :
    popcount (2 ^ e - 2) = e - 1 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hp : 2 ^ (e' + 1) - 2 = 2 * (2 ^ e' - 1) := by
    rw [pow_succ]; omega
  rw [hp, popcount_even, popcount_two_pow_sub_one]
  omega

lemma E_seq_two_pow_sub_two (e : ℕ) (he : 1 ≤ e) :
    E_seq (2 ^ e - 2) + (e - 1) = E_seq (2 ^ e - 1) := by
  have hge : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hp : 2 ^ e - 2 + 1 = 2 ^ e - 1 := by omega
  have hrec : E_seq (2 ^ e - 1) =
      E_seq (2 ^ e - 2) + popcount (2 ^ e - 2) := by
    conv_lhs => rw [← hp]
    rfl
  rw [hrec, popcount_two_pow_sub_two e he]

/-! ## The two-part secondary deficit -/

/-- `F_d(b) = (d-1)b - 2E(b) - popcount(b) ≥ d-2` below `2^(d-1)-1`. -/
theorem secondary_two_part_arith (d : ℕ) (hd : 3 ≤ d) (b : ℕ) (hb1 : 1 ≤ b)
    (hb2 : b < 2 ^ (d - 1) - 1) :
    d - 2 + 2 * E_seq b + popcount b ≤ (d - 1) * b := by
  revert b
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro b hb1 hb2
    by_cases hd3 : d = 3
    · subst hd3
      have hb3 : b ≤ 2 := by norm_num at hb2 ⊢; omega
      interval_cases b
      · rw [E_seq_one, popcount_one]
      · rw [E_seq_two]
        have hp2 : popcount 2 = 1 := by
          rw [show 2 = 2 * 1 by norm_num, popcount_even, popcount_one]
        rw [hp2]
    · have hd4 : 4 ≤ d := by omega
      by_cases hb1' : b = 1
      · subst hb1'
        rw [E_seq_one, popcount_one]
        omega
      · have hb2' : 2 ≤ b := by omega
        rcases Nat.even_or_odd' b with ⟨t, hb | hb⟩
        · -- b = 2 t
          subst hb
          have ht1 : 1 ≤ t := by omega
          have hpow : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
            conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega]
            rw [pow_succ]
            ring
          have ht_le : t ≤ 2 ^ (d - 2) - 1 := by omega
          by_cases htmax : t = 2 ^ (d - 2) - 1
          · subst htmax
            have he1 : 1 ≤ d - 1 := by omega
            have hb_eq : 2 * (2 ^ (d - 2) - 1) = 2 ^ (d - 1) - 2 := by
              rw [hpow]; omega
            rw [hb_eq]
            have hd1m : d - 1 - 1 = d - 2 := by omega
            have hEsub := E_seq_two_pow_sub_two (d - 1) he1
            have hpcsub := popcount_two_pow_sub_two (d - 1) he1
            have hEone := E_seq_two_pow_sub_one (d - 1) he1
            rw [hd1m] at hEsub hpcsub
            rw [show d - 1 - 1 = d - 2 by omega] at hEone
            rw [hpcsub]
            have hEsub' : E_seq (2 ^ (d - 1) - 2) + (d - 2) =
                E_seq (2 ^ (d - 1) - 1) := hEsub
            have hEone' : E_seq (2 ^ (d - 1) - 1) + (d - 1) =
                (d - 1) * 2 ^ (d - 2) := hEone
            have hR : (d - 1) * (2 ^ (d - 1) - 2) + 2 * (d - 1) =
                2 * ((d - 1) * 2 ^ (d - 2)) := by
              rw [hpow]
              have hd1 : d - 1 = (d - 2) + 1 := by omega
              have hq : 2 * 2 ^ (d - 2) ≥ 2 := by
                have : 1 ≤ 2 ^ (d - 2) := by
                  exact Nat.one_le_pow _ _ (by positivity)
                omega
              rw [Nat.mul_sub_left_distrib]
              ring_nf
              omega
            omega
          · rw [E_seq_even, popcount_even]
            have ht2 : t < 2 ^ ((d - 1) - 1) - 1 := by
              have : (d - 1) - 1 = d - 2 := by omega
              rw [this]; omega
            have hih := ih (d - 1) (by omega) (by omega) t ht1 ht2
            have hih' : d - 3 + 2 * E_seq t + popcount t ≤ (d - 2) * t := by
              have hsub1 : (d - 1) - 1 = d - 2 := by omega
              have hsub2 : (d - 1) - 2 = d - 3 := by omega
              rw [hsub1, hsub2] at hih
              exact hih
            have hR : (d - 1) * (2 * t) =
                2 * ((d - 2) * t) + 2 * t := by
              have hd1 : d - 1 = (d - 2) + 1 := by omega
              rw [hd1, add_mul]
              ring
            rw [hR]
            omega
        · -- b = 2 t + 1
          subst hb
          have ht1 : 1 ≤ t := by omega
          have hpow : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
            conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega]
            rw [pow_succ]
            ring
          have ht2 : t < 2 ^ ((d - 1) - 1) - 1 := by
            have : (d - 1) - 1 = d - 2 := by omega
            rw [this]; omega
          have hih := ih (d - 1) (by omega) (by omega) t ht1 ht2
          have hih' : d - 3 + 2 * E_seq t + popcount t ≤ (d - 2) * t := by
            have hsub1 : (d - 1) - 1 = d - 2 := by omega
            have hsub2 : (d - 1) - 2 = d - 3 := by omega
            rw [hsub1, hsub2] at hih
            exact hih
          have hpc_odd : popcount (2 * t + 1) = popcount t + 1 := popcount_odd t
          have hpc_bound : popcount t ≤ d - 2 := by
            have : t < 2 ^ (d - 2) := by omega
            exact popcount_le_of_lt this
          have hEsc : E_seq (t + 1) = E_seq t + popcount t := rfl
          rw [E_seq_odd, hEsc, hpc_odd]
          have hR : (d - 1) * (2 * t + 1) =
              2 * ((d - 2) * t) + (d - 1) + 2 * t := by
            have hd1 : d - 1 = (d - 2) + 1 := by omega
            rw [hd1, add_mul]
            ring
          rw [hR]
          omega


/-- Integer form of the two-part secondary deficit. -/
lemma secondary_two_part_arith_Z (d : ℕ) (hd : 3 ≤ d) (b : ℕ) (hb1 : 1 ≤ b)
    (hb2 : b < 2 ^ (d - 1) - 1) :
    (d : ℤ) - 2 ≤ ((d : ℤ) - 1) * b - 2 * E_seq b - popcount b := by
  have h := secondary_two_part_arith d hd b hb1 hb2
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hcast : (((d - 2 : ℕ) : ℤ) + 2 * (E_seq b : ℤ) + (popcount b : ℤ)) ≤
      (((d - 1 : ℕ) : ℤ) * (b : ℤ)) := by
    have h' : ((d - 2 + 2 * E_seq b + popcount b : ℕ) : ℤ) ≤
        (((d - 1) * b : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h'
    exact h'
  have h1 : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by
    rw [Nat.cast_sub hd2]; norm_num
  have h2 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by
    rw [Nat.cast_sub hd1]; norm_num
  rw [h1, h2] at hcast
  linarith

/-! ## Splitting loss at powers of two -/

lemma le_two_pow_pred (e : ℕ) (he : 1 ≤ e) : e ≤ 2 ^ (e - 1) := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  change e' + 1 ≤ 2 ^ e'
  induction e' with
  | zero => norm_num
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
    omega

lemma E_seq_pow_split_loss (e : ℕ) (he : 1 ≤ e) (l : List ℕ)
    (hpos : ∀ a ∈ l, 0 < a) (hlen : 2 ≤ l.length) (hsum : l.sum = 2 ^ e) :
    (l.map E_seq).sum + e ≤ E_seq (2 ^ e) := by
  classical
  by_cases hne : l = [2 ^ (e - 1), 2 ^ (e - 1)]
  · subst hne
    have h22 : 2 ^ (e - 1) = 2 ^ (e - 1) := rfl
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hsucc : E_seq (2 ^ e) = 2 * E_seq (2 ^ (e - 1)) + 2 ^ (e - 1) := by
      have h := E_two_pow_succ (e - 1)
      rwa [show e - 1 + 1 = e by omega] at h
    rw [hsucc]
    have hle := le_two_pow_pred e he
    omega
  · have hgap := partition_gap_arith e l he hpos hlen hsum hne
    have hMlt := fz_foldr_max_lt_sum l hpos hlen
    omega

/-! ## The two-part defect identity -/

lemma E_seq_pow_sub_one_eq (d : ℕ) (_hd : 1 ≤ d) :
    E_seq (2 ^ d) = E_seq (2 ^ d - 1) + d := by
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hsub : 2 ^ d - 1 + 1 = 2 ^ d := Nat.sub_add_cancel hpos
  conv_lhs => rw [← hsub]
  change E_seq (2 ^ d - 1) + popcount (2 ^ d - 1) = _
  rw [popcount_two_pow_sub_one]

/-- Exact two-part defect identity: `T = F_d(M) + M` where
`T = E(2^d - 1) - E(M) - E(2^d - 1 - M)`. -/
lemma two_part_T_eq (d M : ℕ) (hd : 1 ≤ d) (hM : M + 1 ≤ 2 ^ d) :
    (E_seq (2 ^ d - 1) : ℤ) - E_seq M - E_seq (2 ^ d - 1 - M)
      = ((d : ℤ) - 1) * M - 2 * E_seq M - popcount M + M := by
  have hs : M + 1 ≤ 2 ^ d := hM
  have hcomp := E_complement d (M + 1) hs
  have hN : 2 ^ d - (M + 1) = 2 ^ d - 1 - M := by omega
  rw [hN] at hcomp
  have hpowZ : (E_seq (2 ^ d) : ℤ) = E_seq (2 ^ d - 1) + d := by
    exact_mod_cast E_seq_pow_sub_one_eq d hd
  have hEs : E_seq (M + 1) = E_seq M + popcount M := rfl
  have hEsZ : (E_seq (M + 1) : ℤ) = E_seq M + popcount M := by
    exact_mod_cast hEs
  rw [hEsZ] at hcomp
  have hcomp' : (E_seq (2 ^ d - 1 - M) : ℤ) + (d : ℤ) * (M + 1)
      = E_seq (2 ^ d) + (E_seq M + popcount M) := by
    simpa [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using hcomp
  have hMZ : (M : ℤ) + 1 = (M : ℤ) + 1 := rfl
  nlinarith [hcomp', hpowZ]


lemma E_seq_pow_eq (e : ℕ) (he : 1 ≤ e) : E_seq (2 ^ e) = e * 2 ^ (e - 1) := by
  have h1 := E_seq_pow_sub_one_eq e he
  have h2 := E_seq_two_pow_sub_one e he
  omega

/-- **Secondary partition gap.** Every partition of `2^d - 1` (`d ≥ 3`) into
at least two positive parts other than `{2^(d-1)-1, 2^(d-1)}` satisfies
`Σ E(a_i) + (2^d - 1) + (d - 2) ≤ E(2^d - 1) + max a_i`. -/
theorem secondary_partition_gap (d : ℕ) (hd : 3 ≤ d) (l : List ℕ)
    (hpos : ∀ a ∈ l, 0 < a) (hlen : 2 ≤ l.length) (hsum : l.sum = 2 ^ d - 1)
    (hne : ¬ l.Perm [2 ^ (d - 1) - 1, 2 ^ (d - 1)]) :
    (l.map E_seq).sum + l.sum + (d - 2) ≤ E_seq (2 ^ d - 1) + l.foldr max 0 := by
  classical
  revert l
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro l hpos hlen hsum hne
    have hlne : l ≠ [] := by rintro rfl; simp at hlen
    have hpowd : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega]
      rw [pow_succ]
      ring
    have hgeh : 4 ≤ 2 ^ (d - 1) := by
      have h1 : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
        conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega]
        rw [pow_succ]
        ring
      have h2 : 2 ≤ 2 ^ (d - 2) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (d - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    set M := l.foldr max 0 with hMdef
    have hMmem : M ∈ l := fz_foldr_max_mem l hlne hpos
    have hMpos : 0 < M := hpos M hMmem
    set l' := l.erase M with hl'def
    have hperm : l.Perm (M :: l') := List.perm_cons_erase hMmem
    have hl'pos : ∀ a ∈ l', 0 < a := fun a ha => hpos a (List.mem_of_mem_erase ha)
    have hl'len1 : l'.length + 1 = l.length := by
      have := hperm.length_eq; simp at this; omega
    have hl'ne : l' ≠ [] := by
      rintro h
      have : l.length = 1 := by rw [← hl'len1, h]; simp
      omega
    have hl'len_pos : 1 ≤ l'.length := by
      rcases l' with _ | ⟨x, t⟩
      · exact absurd rfl hl'ne
      · simp
    set N := l'.sum with hNdef
    set M' := l'.foldr max 0 with hM'def
    have hsumMN : M + N = 2 ^ d - 1 := by
      have h := hperm.sum_eq
      simp only [List.sum_cons] at h
      rw [hNdef, ← hsum]
      exact h.symm
    have hEsum : (l.map E_seq).sum = E_seq M + (l'.map E_seq).sum := by
      have := (hperm.map E_seq).sum_eq
      simpa using this
    have hM'leM : M' ≤ M := by
      rw [hM'def]
      apply fz_foldr_max_le l' M
      intro x hx
      exact fz_le_foldr_max l x (List.mem_of_mem_erase hx)
    have hM'N : M' ≤ N := by
      rw [hM'def, hNdef]
      exact foldr_max_le_sum l'
    have hNpos : 1 ≤ N := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l' hl'ne
      have hx' := hl'pos x hx
      have : x ≤ N := by
        rw [hNdef]
        exact (fz_le_foldr_max l' x hx).trans (foldr_max_le_sum l')
      omega
    have hlist := E_seq_list_sum_le l' M' le_rfl
    have hlist' : (l'.map E_seq).sum + N - M' ≤ E_seq N := by
      simpa [← hNdef] using hlist
    have hbound_nat : (l'.map E_seq).sum + N ≤ E_seq N + M' := by
      omega
    have hboundZ : ((l'.map E_seq).sum : ℤ) ≤ (E_seq N : ℤ) + (M' : ℤ) - (N : ℤ) := by
      have hz : ((l'.map E_seq).sum : ℤ) + (N : ℤ) ≤ (E_seq N : ℤ) + (M' : ℤ) := by
        exact_mod_cast hbound_nat
      linarith
    have hEsumZ : ((l.map E_seq).sum : ℤ) = (E_seq M : ℤ) + (l'.map E_seq).sum := by
      exact_mod_cast hEsum
    have hsumZ : ((l.sum : ℕ) : ℤ) = (M : ℤ) + (N : ℤ) := by
      have : l.sum = M + N := by omega
      exact_mod_cast this

    have hgoalZ : ((l.map E_seq).sum : ℤ) + (l.sum : ℤ) + ((d : ℤ) - 2) ≤
        (E_seq (2 ^ d - 1) : ℤ) + (M : ℤ) := by
      rw [hEsumZ, hsumZ]
      have hEmAdd : E_seq (2 ^ d - 1) + 1 =
          E_seq (2 ^ (d - 1) - 1) + E_seq (2 ^ (d - 1)) + 2 ^ (d - 1) := by
        have h := E_seq_odd (2 ^ (d - 1) - 1)
        have harg : 2 * (2 ^ (d - 1) - 1) + 1 = 2 ^ d - 1 := by omega
        have hst : 2 ^ (d - 1) - 1 + 1 = 2 ^ (d - 1) := by omega
        rw [hst, harg] at h
        omega
      have hEmZ : (E_seq (2 ^ d - 1) : ℤ) + 1 =
          (E_seq (2 ^ (d - 1) - 1) : ℤ) + (E_seq (2 ^ (d - 1)) : ℤ) +
            (2 ^ (d - 1) : ℤ) := by
        have hcast := congrArg (fun x : ℕ => (x : ℤ)) hEmAdd
        push_cast at hcast
        exact hcast
      by_cases hMlow : M < 2 ^ (d - 1) - 1
      · -- M ≤ 2^(d-1) - 2
        have hMle2 : M ≤ 2 ^ (d - 1) - 2 := by omega
        have hMpow : M + 1 ≤ 2 ^ d := by omega
        have hTid := two_part_T_eq d M (by omega) hMpow
        have hNm : 2 ^ d - 1 - M = N := by omega
        rw [hNm] at hTid
        have hFz := secondary_two_part_arith_Z d hd M hMpos (by omega)
        have hM'M : (M' : ℤ) ≤ M := by exact_mod_cast hM'leM
        linarith [hTid, hFz, hM'M, hboundZ]
      · -- M ≥ 2^(d-1) - 1
        have hMge : 2 ^ (d - 1) - 1 ≤ M := by omega
        rcases eq_or_lt_of_le hMge with hMeq1 | hMgt1
        · -- M = 2^(d-1) - 1 : split `l'` partitions `2^(d-1)`
          have hMval : M = 2 ^ (d - 1) - 1 := hMeq1.symm
          have hNval : N = 2 ^ (d - 1) := by omega
          have hl'len2 : 2 ≤ l'.length := by
            by_contra hlt
            have hle : l'.length ≤ 1 := by omega
            have heq1 : l'.length = 1 := by omega
            obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp heq1
            have hxN : x = N := by rw [hNdef, hx]; simp
            have hxM' : x = M' := by rw [hM'def, hx]; simp
            omega
          have hsplit_raw := E_seq_pow_split_loss (d - 1) (by omega) l' hl'pos
            hl'len2 (by rw [← hNdef]; exact hNval)
          have hsplit : (l'.map E_seq).sum + (d - 1) ≤ E_seq (2 ^ (d - 1)) := by
            simpa using hsplit_raw
          have hsplitZ : ((l'.map E_seq).sum : ℤ) + ((d : ℤ) - 1) ≤
              (E_seq (2 ^ (d - 1)) : ℤ) := by
            have hcast : (((l'.map E_seq).sum + (d - 1) : ℕ) : ℤ) ≤
                (E_seq (2 ^ (d - 1)) : ℤ) := by exact_mod_cast hsplit
            rw [Nat.cast_add] at hcast
            have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by
              rw [Nat.cast_sub (by omega)]; norm_num
            rw [hd1] at hcast
            exact hcast
          have hEM : (E_seq M : ℤ) = (E_seq (2 ^ (d - 1) - 1) : ℤ) := by rw [hMval]
          have hMZ : (M : ℤ) + 1 = (2 ^ (d - 1) : ℤ) := by
            exact_mod_cast (show M + 1 = 2 ^ (d - 1) by omega)
          have hNZ : (N : ℤ) = (2 ^ (d - 1) : ℤ) := by exact_mod_cast hNval
          linarith [hsplitZ, hEmZ, hEM, hMZ, hNZ]
        · have hMgeh : 2 ^ (d - 1) ≤ M := by omega
          rcases eq_or_lt_of_le hMgeh with hMeq2 | hMgt2
          · -- M = 2^(d-1) : split `l'` partitions `2^(d-1) - 1`
            have hMval : M = 2 ^ (d - 1) := hMeq2.symm
            have hNval : N = 2 ^ (d - 1) - 1 := by omega
            have hl'len2 : 2 ≤ l'.length := by
              by_contra hlt
              have hle : l'.length ≤ 1 := by omega
              have heq1 : l'.length = 1 := by omega
              obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp heq1
              have hxN : x = N := by rw [hNdef, hx]; simp
              have hx' : x = 2 ^ (d - 1) - 1 := by omega
              have hp : l.Perm [2 ^ (d - 1), 2 ^ (d - 1) - 1] := by
                have := hperm
                rw [hx, show M = 2 ^ (d - 1) from hMval, hx'] at this
                exact this
              have hswap : [2 ^ (d - 1), 2 ^ (d - 1) - 1].Perm
                  [2 ^ (d - 1) - 1, 2 ^ (d - 1)] := List.Perm.swap _ _ []
              exact hne (hp.trans hswap)
            have hlossNat : (l'.map E_seq).sum + (d - 2) ≤
                E_seq (2 ^ (d - 1) - 1) := by
              by_cases hd3 : d = 3
              · subst d
                have hsum3 : l'.sum = 3 := by
                  rw [← hNdef]
                  norm_num at hNval ⊢
                  exact hNval
                have hM'lt : M' < 3 := by
                  have hlt := fz_foldr_max_lt_sum l' hl'pos hl'len2
                  rw [← hM'def, hsum3] at hlt
                  exact hlt
                have hE3 : E_seq 3 = 2 := by
                  have h := E_seq_odd 1
                  rw [E_seq_one, E_seq_two] at h
                  omega
                have hlist3 := E_seq_list_sum_le l' M' le_rfl
                rw [hsum3] at hlist3
                rw [hE3] at hlist3
                have hbound3 : (l'.map E_seq).sum + 1 ≤ 2 := by omega
                have hred : 2 ^ (3 - 1) - 1 = 3 := by norm_num
                rw [hred, hE3]
                exact hbound3
              · have hd4 : 4 ≤ d := by omega
                have hsum' : l'.sum = 2 ^ (d - 1) - 1 := by
                  rw [← hNdef]; exact hNval
                by_cases hstd : l'.Perm [2 ^ ((d - 1) - 1) - 1, 2 ^ ((d - 1) - 1)]
                · have he : (d - 1) - 1 = d - 2 := by omega
                  rw [he] at hstd
                  have hEperm : (l'.map E_seq).sum =
                      E_seq (2 ^ (d - 2) - 1) + E_seq (2 ^ (d - 2)) := by
                    have h := (hstd.map E_seq).sum_eq
                    simpa using h
                  have hsep : 2 ^ (d - 2) = 2 * 2 ^ (d - 3) := by
                    conv_lhs => rw [show d - 2 = (d - 3) + 1 by omega]
                    rw [pow_succ]; ring
                  have hB : E_seq (2 ^ (d - 2) - 1) + (d - 2) =
                      (d - 2) * 2 ^ (d - 3) :=
                    E_seq_two_pow_sub_one (d - 2) (by omega)
                  have hC : E_seq (2 ^ (d - 2)) = (d - 2) * 2 ^ (d - 3) :=
                    E_seq_pow_eq (d - 2) (by omega)
                  have hD : E_seq (2 ^ (d - 1) - 1) + (d - 1) =
                      (d - 1) * 2 ^ (d - 2) :=
                    E_seq_two_pow_sub_one (d - 1) (by omega)
                  have hE23 : E_seq (2 ^ (d - 2) - 1) + E_seq (2 ^ (d - 2)) +
                      (d - 2) = (d - 2) * 2 ^ (d - 2) := by
                    calc
                      E_seq (2 ^ (d - 2) - 1) + E_seq (2 ^ (d - 2)) + (d - 2)
                          = (E_seq (2 ^ (d - 2) - 1) + (d - 2)) +
                              E_seq (2 ^ (d - 2)) := by ring
                      _ = (d - 2) * 2 ^ (d - 3) + (d - 2) * 2 ^ (d - 3) := by
                        rw [hB, hC]
                      _ = (d - 2) * (2 * 2 ^ (d - 3)) := by ring
                      _ = (d - 2) * 2 ^ (d - 2) := by rw [← hsep]
                  have hpowge : d - 1 ≤ 2 ^ (d - 2) := by
                    have h := Nat.lt_two_pow_self (n := d - 2)
                    omega
                  have hloss : E_seq (2 ^ (d - 2) - 1) + E_seq (2 ^ (d - 2)) +
                      (d - 2) ≤ E_seq (2 ^ (d - 1) - 1) := by
                    have hchain : E_seq (2 ^ (d - 2) - 1) + E_seq (2 ^ (d - 2)) +
                        (d - 2) + (d - 1) ≤ E_seq (2 ^ (d - 1) - 1) + (d - 1) := by
                      rw [hD]
                      calc
                        E_seq (2 ^ (d - 2) - 1) + E_seq (2 ^ (d - 2)) + (d - 2) + (d - 1)
                            = (d - 2) * 2 ^ (d - 2) + (d - 1) := by rw [hE23]
                        _ ≤ (d - 2) * 2 ^ (d - 2) + 2 ^ (d - 2) := by omega
                        _ = (d - 1) * 2 ^ (d - 2) := by
                          rw [show d - 1 = (d - 2) + 1 by omega]
                          ring
                    omega
                  rw [hEperm]
                  exact hloss
                · have hih := ih (d - 1) (by omega) (by omega) l' hl'pos hl'len2 hsum' hstd
                  have hih' : (l'.map E_seq).sum + N + (d - 3) ≤
                      E_seq (2 ^ (d - 1) - 1) + M' := by
                    have h := hih
                    rw [show (d - 1) - 2 = d - 3 by omega, ← hM'def, ← hNdef] at h
                    exact h
                  have hM'ltN : M' < N := by
                    have h := fz_foldr_max_lt_sum l' hl'pos hl'len2
                    rw [← hM'def, ← hNdef] at h
                    exact h
                  have hmid : (l'.map E_seq).sum + (d - 2) + M' ≤
                      E_seq (2 ^ (d - 1) - 1) + M' := by omega
                  omega
            have hlossZ : ((l'.map E_seq).sum : ℤ) + ((d : ℤ) - 2) ≤
                (E_seq (2 ^ (d - 1) - 1) : ℤ) := by
              have hcast : (((l'.map E_seq).sum + (d - 2) : ℕ) : ℤ) ≤
                  (E_seq (2 ^ (d - 1) - 1) : ℤ) := by exact_mod_cast hlossNat
              rw [Nat.cast_add] at hcast
              have hd2 : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by
                rw [Nat.cast_sub (by omega)]; norm_num
              rw [hd2] at hcast
              exact hcast
            have hEM : (E_seq M : ℤ) = (E_seq (2 ^ (d - 1)) : ℤ) := by rw [hMval]
            have hMZ : (M : ℤ) = (2 ^ (d - 1) : ℤ) := by exact_mod_cast hMval
            have hNZ : (N : ℤ) = (2 ^ (d - 1) : ℤ) - 1 := by
              have h : (N : ℤ) + 1 = (2 ^ (d - 1) : ℤ) := by
                exact_mod_cast (show N + 1 = 2 ^ (d - 1) by omega)
              linarith
            linarith [hlossZ, hEmZ, hEM, hMZ, hNZ]
          · -- M > 2^(d-1)
            have hNle : N ≤ 2 ^ (d - 1) - 2 := by omega
            have hNpow : N + 1 ≤ 2 ^ d := by omega
            have hTid := two_part_T_eq d N (by omega) hNpow
            have hNm : 2 ^ d - 1 - N = M := by omega
            rw [hNm] at hTid
            have hFz := secondary_two_part_arith_Z d hd N hNpos (by omega)
            have hM'Nz : (M' : ℤ) ≤ N := by exact_mod_cast hM'N
            have hcomm : (E_seq (2 ^ d - 1) : ℤ) - E_seq M - E_seq N =
                (E_seq (2 ^ d - 1) : ℤ) - E_seq N - E_seq M := by ring
            linarith [hTid, hFz, hM'Nz, hcomm, hboundZ]
    have hgoalZ' : ((l.map E_seq).sum : ℤ) + (l.sum : ℤ) + ((d - 2 : ℕ) : ℤ) ≤
        (E_seq (2 ^ d - 1) : ℤ) + (M : ℤ) := by
      have hd2 : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      linarith [hgoalZ]
    have hgoalZ'' : (((l.map E_seq).sum + l.sum + (d - 2) : ℕ) : ℤ) ≤
        (((E_seq (2 ^ d - 1) + M : ℕ)) : ℤ) := by
      simp only [Nat.cast_add]
      exact hgoalZ'
    exact_mod_cast hgoalZ''

end Arrangement
