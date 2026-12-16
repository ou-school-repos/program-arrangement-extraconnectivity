import Arrangement.MaxDefectCollisions
import Arrangement.CubeClosureArithmetic
import Arrangement.EseqEqualityResearch

/-!
# Two-slice arithmetic for punctured boxes

At volume `2^(j+2) − 1` (so `K = j+2`), two positive slices `a₁ = 2^(j+1)+u`,
`a₂ = 2^(j+1)−1−u` (`u ≤ 2^j`) attain the maximum defect `E(2^(j+2)−1)` only when
`u = 0`, i.e. `(a₁,a₂) = (2^(j+1), 2^(j+1)−1)`.  Exact deficit:
`(j+1)·u − E(u) − E(u+1)`.
-/

namespace Arrangement

lemma popcount_add_one_le (u : ℕ) (h : 2 ≤ u) : popcount u + 1 ≤ u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    have hd := popcount_div_two u
    by_cases h4 : u < 4
    · interval_cases u <;> simp [popcount]
    · have := ih (u / 2) (by omega) (by omega)
      omega

/-- Strict deficit for `u ≥ 1`. -/
lemma two_slice_deficit_pos (j u : ℕ) (hj : 1 ≤ j) (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ j) :
    E_seq (2 ^ (j + 1) + u) + E_seq (2 ^ (j + 1) - 1 - u) + (2 ^ (j + 1) - 1 - u)
      < E_seq (2 ^ (j + 2) - 1) := by
  have hP : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have hP2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ]; ring
  have hpos : 0 < 2 ^ j := pow_pos (by norm_num) j
  have hu' : u ≤ 2 ^ (j + 1) := by omega
  have h1 := E_two_pow_add' (j + 1) u hu'
  have h2 := E_complement (j + 1) (u + 1) (by omega)
  have h3 : E_seq (2 ^ (j + 2)) = E_seq (2 ^ (j + 2) - 1) + (j + 2) := by
    have : 2 ^ (j + 2) = (2 ^ (j + 2) - 1) + 1 := by omega
    conv_lhs => rw [this]
    simp only [E_seq]
    rw [popcount_two_pow_sub_one]
  have h4 := E_two_pow_succ (j + 1)
  have h5 : E_seq (u + 1) = E_seq u + popcount u := by simp [E_seq]
  have h6 : 2 ^ (j + 1) - 1 - u = 2 ^ (j + 1) - (u + 1) := by omega
  rw [h6]
  have h7 := two_mul_E_seq_le_pow j u (by omega)
  have h8 : 2 * E_seq u + popcount u < (j + 1) * u := by
    by_cases hu2 : u = 1
    · subst hu2
      simp [E_seq, popcount]
      omega
    · have := popcount_add_one_le u (by omega)
      nlinarith
  have h2' : E_seq (2 ^ (j + 1) - (u + 1)) + (j + 1) * (u + 1)
      = E_seq (2 ^ (j + 1)) + E_seq (u + 1) := by exact_mod_cast h2
  have hrw : 2 ^ (j + 1 + 1) = 2 ^ (j + 2) := rfl
  rw [hrw] at h4
  have hle : u + 1 ≤ 2 ^ (j + 1) := by omega
  have hsub : 2 ^ (j + 1) - (u + 1) + (u + 1) = 2 ^ (j + 1) := by omega
  nlinarith

private lemma pba_perm_sum {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  have hf := h.foldr_eq (f := fun a b : ℕ => a + b) (b := 0)
  simpa [List.sum] using hf

private lemma pba_perm_max {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    l₁.foldr max 0 = l₂.foldr max 0 := h.foldr_eq (f := max) (b := 0)

/-- **Two slices forced.** A positive list with entries `≤ 3·2^j` (`j ≥ 1`), sum
`2^(j+2) − 1`, in equality in the multi-slice bound, is a permutation of
`[2^(j+1) − 1, 2^(j+1)]`. -/
theorem two_slice_forced {j : ℕ} (hj : 1 ≤ j) {l : List ℕ}
    (hpos : ∀ a ∈ l, 0 < a) (hbound : ∀ a ∈ l, a ≤ 3 * 2 ^ j)
    (hsum : l.sum = 2 ^ (j + 2) - 1)
    (heq : E_seq l.sum + l.foldr max 0 = (l.map E_seq).sum + l.sum) :
    l.Perm [2 ^ (j + 1) - 1, 2 ^ (j + 1)] := by
  classical
  have hP2 : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have e1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have e2 : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
  let le : ℕ → ℕ → Bool := fun a b => decide (a ≤ b)
  let m := l.mergeSort le
  have hperm : m.Perm l := List.mergeSort_perm l le
  have hpw : List.Pairwise (fun a b => le a b = true) m :=
    List.pairwise_mergeSort (le := le)
      (by intro a b c h1 h2; simp [le] at h1 h2 ⊢; omega)
      (by intro a b; simp [le]; omega) l
  have hmpos : ∀ a ∈ m, 0 < a := fun a ha => hpos a (hperm.mem_iff.mp ha)
  have hmbound : ∀ a ∈ m, a ≤ 3 * 2 ^ j := fun a ha => hbound a (hperm.mem_iff.mp ha)
  have hms : m.sum = 2 ^ (j + 2) - 1 := by rw [pba_perm_sum hperm]; exact hsum
  have heq_m : E_seq m.sum + m.foldr max 0 = (m.map E_seq).sum + m.sum := by
    rw [pba_perm_sum hperm, pba_perm_max hperm, pba_perm_sum (hperm.map E_seq)]
    exact heq
  have hmlen : m.length = l.length := hperm.length_eq
  suffices hm : m = [2 ^ (j + 1) - 1, 2 ^ (j + 1)] by
    rw [hm] at hperm; exact hperm.symm
  rcases m with _ | ⟨a, m₁⟩
  · simp at hms; omega
  rcases m₁ with _ | ⟨b, rest⟩
  · have := hmbound a (by simp)
    simp at hms; omega
  have hab : a ≤ b := by
    have := (List.pairwise_cons.mp hpw).1 b (by simp)
    simpa [le] using this
  have hpw_tail := (List.pairwise_cons.mp hpw).2
  have hbrest_all := (List.pairwise_cons.mp hpw_tail).1
  have hb_all : ∀ x ∈ rest, b ≤ x := by
    intro x hx
    have := hbrest_all x (by simp [hx])
    simpa [le] using this
  have ha_all_rest : ∀ x ∈ rest, a ≤ x := by
    intro x hx
    have := (List.pairwise_cons.mp hpw).1 x (by simp [hx])
    simpa [le] using this
  have hapos := hmpos a (by simp)
  have hbpos := hmpos b (by simp)
  have habd := hmbound a (by simp)
  have hbbd := hmbound b (by simp)
  rcases rest with _ | ⟨c, rest'⟩
  · -- two slices
    have hs : a + b = 2 ^ (j + 2) - 1 := by simpa using hms
    have hs4 : a + b = 4 * 2 ^ j - 1 := by omega
    have hbge : 2 * 2 ^ j ≤ b := by omega
    have heq2 : E_seq (a + b) + b = E_seq a + E_seq b + (a + b) := by
      have h := heq_m
      simp [List.foldr, hab] at h
      omega
    by_cases hu0 : b = 2 * 2 ^ j
    · rw [e1]
      have ha : a = 2 * 2 ^ j - 1 := by omega
      rw [ha, hu0]
    · exfalso
      have hu_le : b - 2 * 2 ^ j ≤ 2 ^ j := by omega
      have hd := two_slice_deficit_pos j (b - 2 * 2 ^ j) hj (by omega) hu_le
      have ha2 : 2 ^ (j + 1) - 1 - (b - 2 * 2 ^ j) = a := by omega
      have hb2 : 2 ^ (j + 1) + (b - 2 * 2 ^ j) = b := by omega
      rw [ha2, hb2, ← hs] at hd
      omega
  rcases rest' with _ | ⟨d, rest''⟩
  · -- three slices
    have hbc : b ≤ c := hb_all c (by simp)
    have hcbd := hmbound c (by simp)
    have hs3 : a + b + c = 2 ^ (j + 2) - 1 := by simpa [add_assoc] using hms
    have heq3 : E_seq (a + b + c) + c = E_seq a + E_seq b + E_seq c + (a + b + c) := by
      have h := heq_m
      have hc : a ≤ c := le_trans hab hbc
      simp [List.foldr, hab, hbc, hc] at h
      rw [← add_assoc] at h
      omega
    obtain ⟨jj, hjj, hy, hz⟩ := three_slice_equality_shape hapos hab hbc heq3
    exfalso
    have hbc' : b = c := by rw [hy, hz]
    rcases Nat.lt_or_ge (jj - 1) (j + 1) with h1 | h1
    · rcases Nat.lt_or_ge (jj - 1) j with h2 | h2
      · have : 2 ^ (jj - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : jj - 1 = j := by omega
        rw [this] at hy hz
        omega
    · have : 2 ^ (j + 1) ≤ 2 ^ (jj - 1) := Nat.pow_le_pow_right (by norm_num) h1
      omega
  · -- four or more
    exfalso
    have hfold4 : (a :: b :: c :: d :: rest'').foldr max 0 =
        (b :: c :: d :: rest'').foldr max 0 := by
      simp only [List.foldr]
      exact max_eq_right (le_trans hab (le_max_left _ _))
    have heq4 : E_seq (a + (b :: c :: d :: rest'').sum) +
        (b :: c :: d :: rest'').foldr max 0 =
        E_seq a + ((b :: c :: d :: rest'').map E_seq).sum +
          (a + (b :: c :: d :: rest'').sum) := by
      have h' := heq_m
      rw [hfold4] at h'
      simpa using h'
    exact no_four_slices a b (c :: d :: rest'') hapos hab hb_all (by simp) heq4

end Arrangement
