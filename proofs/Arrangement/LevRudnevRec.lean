import Arrangement.LevRudnevChain

/-!
# Recursion (11) for closed sizes

For closed `m = chainSize n t` (`t ≥ n`), `σ_n(m) = bsig n t`; and for `t > n` the step from
`chainSize n (t-1)` to `chainSize n t` adds a closed face of dimension `n-1`, with
`bsig n t = bsig n (t-1) + bsig (n-1) t'` (the polynomial identity behind (11)).
-/

namespace Arrangement

/-- `σ_n` of the `t`-th closed box. -/
def bsig (n t : ℕ) : ℕ := boxSigma n (t / n) (t % n)

lemma bsig_eq {n s i : ℕ} (hn : 0 < n) (hi : i < n) : bsig n (n * s + i) = boxSigma n s i := by
  unfold bsig
  have h1 : (n * s + i) / n = s := by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hi]; simp
  have h2 : (n * s + i) % n = i := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hi
  rw [h1, h2]

lemma chainSize_lt_of_lt {n a b : ℕ} (hn : 0 < n) (ha : n ≤ a) (hab : a < b) :
    chainSize n a < chainSize n b := by
  induction b, hab using Nat.le_induction with
  | base => exact chainSize_succ_lt hn ha
  | succ b hab ih => exact lt_trans ih (chainSize_succ_lt hn (by omega))

lemma chainIdx_chain {n t : ℕ} (hn : 0 < n) (ht : n ≤ t) : chainIdx n (chainSize n t) = t := by
  have hpos : 1 ≤ chainSize n t := by
    rcases ht.eq_or_lt with h | h
    · rw [← h, chainSize_n hn]
    · have := chainSize_lt_of_lt hn (le_refl n) h
      rw [chainSize_n hn] at this; omega
  obtain ⟨h1, h2, h3⟩ := chainIdx_spec hn hpos
  set u := chainIdx n (chainSize n t)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := chainSize_lt_of_lt hn h1 (show u < t by omega)  -- u < t
    have h4 : chainSize n (u + 1) ≤ chainSize n t := by
      rcases Nat.lt_or_ge (u + 1) t with h | h
      · exact (chainSize_lt_of_lt hn (by omega) h).le
      · have : u + 1 = t := by omega
        rw [this]
    omega
  · have := chainSize_lt_of_lt hn ht hgt
    omega

lemma boxSigma_clean (a b s : ℕ) :
    boxSigma (a + b + 1) s a = a * (s + 1) ^ (a - 1) * s ^ (b + 1) + (b + 1) * (s + 1) ^ a * s ^ b := by
  unfold boxSigma
  have e1 : a + b + 1 - a = b + 1 := by omega
  have e2 : a + b + 1 - a - 1 = b := by omega
  rw [e1]; simp

lemma boxSigma_zero (b s : ℕ) : boxSigma (b + 1) s 0 = (b + 1) * s ^ b := by
  have := boxSigma_clean 0 b s
  simpa using this

/-- Face identity, positive index: adding the face `i'` of the box `(s+1)^(i'+1) s^(b+1)`. -/
lemma face_identity_pos (i' b s : ℕ) :
    boxSigma (i' + 1 + b + 1) s (i' + 1) =
      boxSigma (i' + 1 + b + 1) s i' + boxSigma (i' + b + 1) s i' := by
  have h1 : boxSigma (i' + 1 + b + 1) s (i' + 1) =
      (i' + 1) * (s + 1) ^ i' * s ^ (b + 1) + (b + 1) * (s + 1) ^ (i' + 1) * s ^ b := by
    have := boxSigma_clean (i' + 1) b s
    rw [show i' + 1 + b + 1 = i' + 1 + b + 1 from rfl] at this
    simpa using this
  have h2 : boxSigma (i' + 1 + b + 1) s i' =
      i' * (s + 1) ^ (i' - 1) * s ^ (b + 2) + (b + 2) * (s + 1) ^ i' * s ^ (b + 1) := by
    have := boxSigma_clean i' (b + 1) s
    rw [show i' + (b + 1) + 1 = i' + 1 + b + 1 from by omega] at this
    exact this
  have h3 := boxSigma_clean i' b s
  rw [h1, h2, h3]
  rcases i' with _ | i''
  · simp; ring
  · simp only [Nat.add_sub_cancel]; ring

/-- Face identity at `i = 0` (`s = u+1`, previous box has `s' = u`, `i = N-1`). -/
lemma face_identity_zero (p u : ℕ) :
    boxSigma (p + 2) (u + 1) 0 =
      boxSigma (p + 2) u (p + 1) + boxSigma (p + 1) (u + 1) 0 := by
  have h1 : boxSigma (p + 2) (u + 1) 0 = (p + 2) * (u + 1) ^ (p + 1) := by
    have := boxSigma_zero (p + 1) (u + 1); simpa using this
  have h2 : boxSigma (p + 2) u (p + 1) =
      (p + 1) * (u + 1) ^ p * u ^ 1 + 1 * (u + 1) ^ (p + 1) * u ^ 0 := by
    have := boxSigma_clean (p + 1) 0 u
    simpa using this
  have h3 : boxSigma (p + 1) (u + 1) 0 = (p + 1) * (u + 1) ^ p := by
    have := boxSigma_zero p (u + 1); simpa using this
  rw [h1, h2, h3]; ring

lemma sigma_zero (n : ℕ) : sigma n 0 = 0 := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> simp [sigma]

lemma chainSize_pos {n t : ℕ} (hn : 0 < n) (ht : n ≤ t) : 1 ≤ chainSize n t := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, chainSize_n hn]
  · have := chainSize_lt_of_lt hn (le_refl n) h
    rw [chainSize_n hn] at this; omega

lemma sigma_unfold (n m : ℕ) (hm : 1 ≤ m) :
    sigma (n + 2) m = bsig (n + 2) (chainIdx (n + 2) m) +
      sigma (n + 1) (m - chainSize (n + 2) (chainIdx (n + 2) m)) := by
  simp only [sigma, ite_eq_right (show m ≠ 0 by omega)]
  rfl

/-- `σ_n` of a closed size. -/
lemma sigma_closed {n t : ℕ} (hn : 0 < n) (ht : n ≤ t) : sigma n (chainSize n t) = bsig n t := by
  have hpos := chainSize_pos hn ht
  rcases n with _ | _ | k
  · omega
  · have hpos' : 1 ≤ chainSize 1 t := hpos
    have h1 : sigma 1 (chainSize 1 t) = 1 := by
      unfold sigma; rw [ite_eq_right (by omega)]
    have h2 : bsig 1 t = 1 := by simp [bsig, boxSigma, Nat.mod_one]
    rw [h1, h2]
  · have := sigma_unfold k (chainSize (k + 2) t) hpos
    rw [chainIdx_chain hn ht, Nat.sub_self, sigma_zero, add_zero] at this
    exact this

/-- Closed step: recursion (11) for closed sizes. -/
lemma closed_step {n t : ℕ} (ht : n + 3 ≤ t) :
    ∃ t', n + 1 ≤ t' ∧
      chainSize (n + 2) t = chainSize (n + 2) (t - 1) + chainSize (n + 1) t' ∧
      bsig (n + 2) t = bsig (n + 2) (t - 1) + bsig (n + 1) t' := by
  have hN : 0 < n + 2 := by omega
  have hN1 : 0 < n + 1 := by omega
  obtain ⟨s, i, hi, rfl⟩ : ∃ s i, i < n + 2 ∧ t = (n + 2) * s + i :=
    ⟨t / (n + 2), t % (n + 2), Nat.mod_lt _ hN, (Nat.div_add_mod t (n + 2)).symm⟩
  rcases i with _ | i'
  · -- i = 0, s = u + 1
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by
      rcases s with _ | s
      · simp at ht
      · omega⟩
    have e : (n + 2) * (u + 1) + 0 - 1 = (n + 2) * u + (n + 1) := by
      rw [Nat.mul_add]; omega
    rw [e]
    refine ⟨(n + 1) * (u + 1) + 0, by nlinarith, ?_, ?_⟩
    · rw [chainSize_eq hN (by omega : 0 < n + 2), chainSize_eq hN (show n + 1 < n + 2 by omega),
        chainSize_eq hN1 (by omega : 0 < n + 1)]
      have a1 : n + 2 - 0 = n + 2 := rfl
      have a2 : n + 2 - (n + 1) = 1 := by omega
      have a3 : n + 1 - 0 = n + 1 := rfl
      rw [a1, a2, a3]; simp only [pow_zero, one_mul, pow_one]
      rw [pow_succ (u + 1) (n + 1)]; ring
    · rw [bsig_eq hN (by omega : 0 < n + 2), bsig_eq hN (show n + 1 < n + 2 by omega),
        bsig_eq hN1 (by omega : 0 < n + 1)]
      exact face_identity_zero n u
  · -- i = i' + 1
    obtain ⟨b, rfl⟩ : ∃ b, n = i' + b := ⟨n - i', by omega⟩
    have e : (i' + b + 2) * s + (i' + 1) - 1 = (i' + b + 2) * s + i' := by omega
    rw [e]
    have hlt1 : i' < i' + b + 2 := by omega
    have hlt2 : i' < i' + b + 1 := by omega
    refine ⟨(i' + b + 1) * s + i', by
      have : 1 ≤ s := by
        rcases s with _ | s
        · simp at ht; omega
        · omega
      nlinarith, ?_, ?_⟩
    · rw [chainSize_eq hN hi, chainSize_eq hN hlt1, chainSize_eq hN1 hlt2]
      have a1 : i' + b + 2 - (i' + 1) = b + 1 := by omega
      have a2 : i' + b + 2 - i' = b + 2 := by omega
      have a3 : i' + b + 1 - i' = b + 1 := by omega
      rw [a1, a2, a3]; ring
    · rw [bsig_eq hN hi, bsig_eq hN hlt1, bsig_eq hN1 hlt2]
      have := face_identity_pos i' b s
      rw [show i' + 1 + b + 1 = i' + b + 2 from by omega,
        show i' + b + 1 = i' + b + 1 from rfl] at this
      exact this

lemma chainIdx_eq {n t x : ℕ} (hn : 0 < n) (ht : n ≤ t)
    (h1 : chainSize n t ≤ x) (h2 : x < chainSize n (t + 1)) : chainIdx n x = t := by
  have hx : 1 ≤ x := le_trans (chainSize_pos hn ht) h1
  obtain ⟨u1, u2, u3⟩ := chainIdx_spec hn hx
  set u := chainIdx n x
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : chainSize n (u + 1) ≤ chainSize n t := by
      rcases Nat.lt_or_ge (u + 1) t with h | h
      · exact (chainSize_lt_of_lt hn (by omega) h).le
      · have : u + 1 = t := by omega
        rw [this]
    omega
  · have := chainSize_lt_of_lt hn ht (show t + 1 ≤ u from hgt) |>.le
    have h5 : chainSize n (t + 1) ≤ chainSize n u := by
      rcases Nat.lt_or_ge (t + 1) u with h | h
      · exact (chainSize_lt_of_lt hn (by omega) h).le
      · have : t + 1 = u := by omega
        rw [this]
    omega

/-- Shell recursion: inside the shell between consecutive closed boxes in dimension `n+2`. -/
lemma sigma_shell {n t x : ℕ} (ht : n + 2 ≤ t)
    (h1 : chainSize (n + 2) t ≤ x) (h2 : x ≤ chainSize (n + 2) (t + 1)) :
    sigma (n + 2) x = sigma (n + 2) (chainSize (n + 2) t) + sigma (n + 1) (x - chainSize (n + 2) t) := by
  have hN : 0 < n + 2 := by omega
  rcases h2.lt_or_eq with hlt | heq
  · have hx : 1 ≤ x := le_trans (chainSize_pos hN ht) h1
    rw [sigma_unfold n x hx, chainIdx_eq hN ht h1 hlt, sigma_closed hN ht]
  · obtain ⟨t', ht', hc, hb⟩ := closed_step (n := n) (t := t + 1) (by omega)
    have e : t + 1 - 1 = t := by omega
    rw [e] at hc hb
    rw [heq, sigma_closed hN (by omega : n + 2 ≤ t + 1), sigma_closed hN ht, hb, hc,
      Nat.add_sub_cancel_left, sigma_closed (by omega : 0 < n + 1) ht']

end Arrangement
