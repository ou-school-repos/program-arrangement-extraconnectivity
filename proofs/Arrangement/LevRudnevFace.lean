import Arrangement.LevRudnevRec

/-!
# Face sizes of the cube-order chain

`fsz N t = chainSize N (t+1) - chainSize N t` has the explicit form `(s+1)^i s^(N-1-i)` for
`t = N s + i`; it is weakly increasing in `t`, and (for `t ≥ N`) it is a closed size in dimension
`N-1`.
-/

namespace Arrangement

/-- Face size: the amount the chain grows from index `t` to `t+1`. -/
def fsz (N t : ℕ) : ℕ := (t / N + 1) ^ (t % N) * (t / N) ^ (N - 1 - t % N)

lemma fsz_eq {N s i : ℕ} (hN : 0 < N) (hi : i < N) :
    fsz N (N * s + i) = (s + 1) ^ i * s ^ (N - 1 - i) := by
  unfold fsz
  have h1 : (N * s + i) / N = s := by rw [Nat.mul_add_div hN, Nat.div_eq_of_lt hi]; simp
  have h2 : (N * s + i) % N = i := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hi
  rw [h1, h2]

lemma chainSize_succ_eq {N t : ℕ} (hN : 0 < N) :
    chainSize N (t + 1) = chainSize N t + fsz N t := by
  obtain ⟨s, i, hi, rfl⟩ : ∃ s i, i < N ∧ t = N * s + i :=
    ⟨t / N, t % N, Nat.mod_lt _ hN, (Nat.div_add_mod t N).symm⟩
  rw [fsz_eq hN hi, chainSize_eq hN hi]
  obtain ⟨j, rfl⟩ : ∃ j, N = i + j + 1 := ⟨N - i - 1, by omega⟩
  rcases j with _ | j
  · -- N = i + 1 : the successor is the next full cube
    have h : (i + 0 + 1) * s + i + 1 = (i + 0 + 1) * (s + 1) + 0 := by ring
    rw [h, chainSize_eq (by omega : 0 < i + 0 + 1) (by omega : 0 < i + 0 + 1)]
    have b1 : i + 0 + 1 - 0 = i + 1 := by omega
    have b2 : i + 0 + 1 - 1 - i = 0 := by omega
    have b3 : i + 0 + 1 - i = 1 := by omega
    simp only [b1, b2, b3, pow_zero, one_mul, mul_one, pow_one]
    rw [pow_succ]; ring
  · have h : (i + (j + 1) + 1) * s + i + 1 = (i + (j + 1) + 1) * s + (i + 1) := by ring
    rw [h, chainSize_eq (by omega : 0 < i + (j + 1) + 1) (by omega : i + 1 < i + (j + 1) + 1)]
    have a1 : i + (j + 1) + 1 - (i + 1) = j + 1 := by omega
    have a2 : i + (j + 1) + 1 - i = j + 2 := by omega
    have a3 : i + (j + 1) + 1 - 1 - i = j + 1 := by omega
    rw [a1, a2, a3]; ring

lemma chainSize_le_of_le {n a b : ℕ} (hn : 0 < n) (ha : n ≤ a) (hab : a ≤ b) :
    chainSize n a ≤ chainSize n b := by
  rcases hab.eq_or_lt with h | h
  · rw [h]
  · exact (chainSize_lt_of_lt hn ha h).le

lemma fsz_mono {N t : ℕ} (hN : 0 < N) : fsz N t ≤ fsz N (t + 1) := by
  obtain ⟨s, i, hi, rfl⟩ : ∃ s i, i < N ∧ t = N * s + i :=
    ⟨t / N, t % N, Nat.mod_lt _ hN, (Nat.div_add_mod t N).symm⟩
  by_cases h1 : i + 1 < N
  · rw [show N * s + i + 1 = N * s + (i + 1) from by ring, fsz_eq hN hi, fsz_eq hN h1]
    obtain ⟨k, hk⟩ : ∃ k, N - 1 - i = k + 1 := ⟨N - 2 - i, by omega⟩
    have hk2 : N - 1 - (i + 1) = k := by omega
    rw [hk, hk2]
    have : (s + 1) ^ i * s ^ (k + 1) ≤ (s + 1) ^ (i + 1) * s ^ k := by
      have e1 : (s + 1) ^ i * s ^ (k + 1) = ((s + 1) ^ i * s ^ k) * s := by ring
      have e2 : (s + 1) ^ (i + 1) * s ^ k = ((s + 1) ^ i * s ^ k) * (s + 1) := by ring
      rw [e1, e2]; exact Nat.mul_le_mul_left _ (Nat.le_succ s)
    exact this
  · have hin : i + 1 = N := by omega
    have h2 : N * s + i + 1 = N * (s + 1) + 0 := by
      rw [Nat.mul_succ]; omega
    rw [h2, fsz_eq hN hi, fsz_eq hN hN]
    have a1 : N - 1 - i = 0 := by omega
    have a2 : i = N - 1 := by omega
    rw [a1, a2]
    simp

lemma fsz_closed {n t : ℕ} (ht : n + 2 ≤ t) :
    ∃ t', n + 1 ≤ t' ∧ chainSize (n + 1) t' = fsz (n + 2) t := by
  obtain ⟨t', ht', hc, -⟩ := closed_step (n := n) (t := t + 1) (by omega)
  have e : t + 1 - 1 = t := by omega
  rw [e, chainSize_succ_eq (by omega : 0 < n + 2)] at hc
  exact ⟨t', ht', by omega⟩

lemma sigma_one {d : ℕ} (hd : 0 < d) : sigma d 1 = d := by
  have h := sigma_closed hd (le_refl d)
  rw [chainSize_n hd] at h
  rw [h]
  have := bsig_eq (n := d) (s := 1) (i := 0) hd hd
  rw [Nat.add_zero, Nat.mul_one] at this
  rw [this]
  unfold boxSigma
  simp

end Arrangement
