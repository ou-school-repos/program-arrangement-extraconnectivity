import Arrangement.LevRudnevSigma

/-!
# Chain facts for the Lev–Rudnev cube order

`chainSize n t` is strictly increasing for `t ≥ n`, and `chainIdx n m` is the index of the
largest closed box not exceeding `m`.
-/

namespace Arrangement

lemma chainSize_eq {n s i : ℕ} (hn : 0 < n) (hi : i < n) :
    chainSize n (n * s + i) = (s + 1) ^ i * s ^ (n - i) := by
  unfold chainSize
  have h1 : (n * s + i) / n = s := by
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hi]; simp
  have h2 : (n * s + i) % n = i := by
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hi
  rw [h1, h2]

lemma chainSize_succ_lt {n t : ℕ} (hn : 0 < n) (ht : n ≤ t) :
    chainSize n t < chainSize n (t + 1) := by
  obtain ⟨s, i, hi, rfl⟩ : ∃ s i, i < n ∧ t = n * s + i :=
    ⟨t / n, t % n, Nat.mod_lt _ hn, (Nat.div_add_mod t n).symm⟩
  have hs : 1 ≤ s := by
    by_contra h
    have : s = 0 := by omega
    subst this; omega
  rw [chainSize_eq hn hi]
  by_cases hi1 : i + 1 < n
  · rw [show n * s + i + 1 = n * s + (i + 1) from by ring, chainSize_eq hn hi1]
    obtain ⟨j, hj⟩ : ∃ j, n - i = j + 1 := ⟨n - i - 1, by omega⟩
    have hj2 : n - (i + 1) = j := by omega
    rw [hj, hj2]
    have hpos : 0 < (s + 1) ^ i * s ^ j := by positivity
    have e1 : (s + 1) ^ i * s ^ (j + 1) = s * ((s + 1) ^ i * s ^ j) := by ring
    have e2 : (s + 1) ^ (i + 1) * s ^ j = (s + 1) * ((s + 1) ^ i * s ^ j) := by ring
    rw [e1, e2]; nlinarith
  · have hin : i = n - 1 := by omega
    have hn1 : n * s + i + 1 = n * (s + 1) + 0 := by
      rw [hin, Nat.mul_succ]; omega
    rw [hn1, chainSize_eq hn hn]
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have hin' : i = j := by omega
    rw [hin', show j + 1 - j = 1 from by omega, Nat.sub_zero, pow_zero, one_mul, pow_one, pow_succ]
    nlinarith [pow_pos (Nat.succ_pos s) j]

lemma chainSize_n {n : ℕ} (hn : 0 < n) : chainSize n n = 1 := by
  have := chainSize_eq (n := n) (s := 1) (i := 0) hn hn
  simpa using this

lemma chainSize_big {n m : ℕ} (hn : 0 < n) : m < chainSize n (n * (m + 1)) := by
  have := chainSize_eq (n := n) (s := m + 1) (i := 0) hn hn
  rw [add_zero] at this
  rw [this]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  calc m < m + 1 := Nat.lt_succ_self m
    _ ≤ (m + 1) ^ n := Nat.le_self_pow (by omega) _

/-- Specification of `chainIdx`. -/
lemma chainIdx_spec {n m : ℕ} (hn : 0 < n) (hm : 1 ≤ m) :
    n ≤ chainIdx n m ∧ chainSize n (chainIdx n m) ≤ m ∧ m < chainSize n (chainIdx n m + 1) := by
  have hb : n ≤ n * (m + 1) := Nat.le_mul_of_pos_right n (by omega)
  have hP : chainSize n n ≤ m := by rw [chainSize_n hn]; exact hm
  refine ⟨Nat.le_findGreatest hb hP, Nat.findGreatest_spec (P := fun t => chainSize n t ≤ m) hb hP, ?_⟩
  by_contra hcon
  replace hcon := not_lt.mp hcon
  have hle : chainIdx n m ≤ n * (m + 1) := Nat.findGreatest_le _
  have hlt : chainIdx n m < n * (m + 1) := by
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      have hsp := Nat.findGreatest_spec (P := fun t => chainSize n t ≤ m) hb hP
      have h' : chainSize n (n * (m + 1)) ≤ m := by
        have : chainIdx n m = n * (m + 1) := h
        rw [← this]; exact hsp
      exact absurd (chainSize_big (n := n) (m := m) hn) (by omega)
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hlt hcon

end Arrangement
