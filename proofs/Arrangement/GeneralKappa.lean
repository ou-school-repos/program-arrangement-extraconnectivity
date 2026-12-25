import Arrangement.HullK2Rect
import Arrangement.Capstone

/-!
# The general `(n, k)` Hamming-dominance question

For `d = min k (n-k)` (the largest cube that embeds with fresh symbols) and
`g + 1 ≤ 2^d`, the Hamming-dominance question asks whether `κ_g(A(n,k))` is the
least Hamming-ball boundary `hamming_profile r n k` over `g+1 ≤ r ≤ 2^d`. The
minimum over `r` matters: the profile falls when `r` completes a `k`-cube. The
universal version is refuted for every `k ≥ 6`: at `(n,g) = (2k,k²)`, the
full-star cut lies strictly below every Hamming candidate in the range. The
question remains open for `3 ≤ k ≤ 5` outside proved parameter ranges.

`A(10,5)`, `g = 25` is one instance (value `298`). The case `k = 2` is proved
here for every `n`, and `GeneralKappaUpper.lean` proves `≤` for `k ≥ 3`. Evidence for the lower bound at `k = 3, 4` is a local search
(`src/hb_conjecture_check.cpp`).
-/

namespace Arrangement

open ExtraConnectivity

/-- **Conjecture (open for `k ≥ 3`).** -/
def GeneralKappaConjectureAt (n k g : ℕ) : Prop :=
  g + 1 ≤ 2 ^ min k (n - k) →
    kappa g n k =
      ⨅ r ∈ Finset.Icc (g + 1) (2 ^ min k (n - k)), (hamming_profile r n k : ℕ∞)

def GeneralKappaConjecture : Prop :=
  ∀ n k g : ℕ, 2 ≤ k → k < n → GeneralKappaConjectureAt n k g

/-- The conjecture holds for `k = 2`, all `n`. -/
theorem generalKappaConjecture_two {n g : ℕ} (hn : 2 < n) :
    GeneralKappaConjectureAt n 2 g := by
  intro hg
  have hE : E_seq 1 = 0 ∧ E_seq 2 = 1 ∧ E_seq 3 = 2 ∧ E_seq 4 = 4 := by
    simp [E_seq, popcount]
  have hC : C_constant 1 = 0 ∧ C_constant 2 = 1 ∧ C_constant 3 = 3 ∧
      C_constant 4 = 4 := by
    simp [C_constant, E_seq, sum_bit_length, popcount, bit_length,
      show Nat.size 1 = 1 by decide, show Nat.size 2 = 2 by decide,
      show Nat.size 3 = 2 by decide]
  have s2 : sStar 1 = 2 := by
    have h1 := sStar_min (R := 1) (s := 2) (by norm_num)
    have h2 := sStar_spec 1
    have : sStar 1 ≠ 0 ∧ sStar 1 ≠ 1 := by
      constructor <;> intro h <;> rw [h] at h2 <;> omega
    omega
  have s3 : sStar 2 = 3 := by
    have h1 := sStar_min (R := 2) (s := 3) (by norm_num)
    have h2 := sStar_spec 2
    have : sStar 2 ≠ 0 ∧ sStar 2 ≠ 1 ∧ sStar 2 ≠ 2 := by
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rw [h] at h2 <;> omega
    omega
  have s4 : ∀ R, 3 ≤ R → R ≤ 4 → sStar R = 4 := by
    intro R h3 h4
    have h1 := sStar_min (R := R) (s := 4) (by omega)
    have h2 := sStar_spec R
    have : sStar R ≠ 0 ∧ sStar R ≠ 1 ∧ sStar R ≠ 2 ∧ sStar R ≠ 3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [h] at h2 <;> omega
    omega
  rcases eq_or_lt_of_le (show 3 ≤ n by omega) with h3 | h4
  · subst h3
    have hg2 : g + 1 ≤ 2 := by simpa using hg
    have hg1 : g ≤ 1 := by omega
    rw [kappa_two_formula (by omega) (by interval_cases g <;> decide)]
    have h1 : hamming_profile 1 3 2 = 2 := by simp [hamming_profile, hE, hC]
    have h2 : hamming_profile 2 3 2 = 2 := by simp [hamming_profile, hE, hC]
    rw [show min 2 (3 - 2) = 1 by decide]
    interval_cases g
    · rw [show Finset.Icc (0 + 1) (2 ^ 1) = {1, 2} by decide]
      simp only [Finset.iInf_insert, Finset.iInf_singleton, h1, h2, zero_add, s2]
      rw [min_self]; rfl
    · rw [show Finset.Icc (1 + 1) (2 ^ 1) = {2} by decide]
      simp only [Finset.iInf_singleton, h2, show 1 + 1 = 2 from rfl, s3]
      rfl
  · have hd : min 2 (n - 2) = 2 := by omega
    rw [hd] at hg ⊢
    have hg3 : g ≤ 3 := by omega
    have hG : 4 ≤ G n := by
      have : 4 * 4 ≤ n * n := Nat.mul_le_mul h4 h4
      unfold G; omega
    rw [kappa_two_formula (by omega) (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have hrect : 4 * (m + 4) - 12 ≤ rectBoundary (m + 4) (m + 4) := by
      unfold rectBoundary G
      have h1 : (m + 4) * (m + 4) / 4 * 4 ≤ (m + 4) * (m + 4) := Nat.div_mul_le_self _ _
      have h2 : (m + 4 - 1) * (m + 4) = (m + 3) * (m + 4) := by
        rw [show m + 4 - 1 = m + 3 by omega]
      have h3 : 10 * (m + 4) ≤ (m + 4) * (m + 4) + 25 := by
        rcases m with _ | m
        · norm_num
        · have e : (m + 1 + 4) * (m + 1 + 4) = m * m + 10 * m + 25 := by ring
          omega
      have h5 : (m + 3) * (m + 4) + (m + 4) = (m + 4) * (m + 4) := by ring
      omega
    have h1 : hamming_profile 1 (m + 4) 2 = 2 * (m + 2) := by
      simp [hamming_profile, hE, hC]
    have h2 : hamming_profile 2 (m + 4) 2 = 3 * (m + 2) - 1 := by
      simp [hamming_profile, hE, hC]
    have h3 : hamming_profile 3 (m + 4) 2 = 4 * (m + 2) - 3 := by
      simp [hamming_profile, hE, hC]
    have h4' : hamming_profile 4 (m + 4) 2 = 4 * (m + 2) - 4 := by
      simp [hamming_profile, hE, hC]
    have r2 : rectBoundary (m + 4) 2 = 2 * (m + 2) := by
      simp [rectBoundary, G]; omega
    have r3 : rectBoundary (m + 4) 3 = 3 * (m + 2) - 1 := by
      simp [rectBoundary, G]; omega
    have r4 : rectBoundary (m + 4) 4 = 4 * (m + 2) - 4 := by
      simp [rectBoundary, G]; omega
    have key : ∀ a b : ℕ, a = b → (a : ℕ∞) = (b : ℕ∞) := fun a b h => by rw [h]
    have hinf : ∀ a b : ℕ, (a : ℕ∞) ⊓ (b : ℕ∞) = ((min a b : ℕ) : ℕ∞) :=
      fun a b => by rcases le_total a b with h | h <;> simp [h]
    -- at `n = 4` the square cut `rectBoundary n n` is the smaller one
    have h44 : m = 0 → rectBoundary (m + 4) (m + 4) = 4 := by
      rintro rfl
      decide
    interval_cases g
    · rw [show Finset.Icc (0 + 1) (2 ^ 2) = {1, 2, 3, 4} by decide]
      simp only [Finset.iInf_insert, Finset.iInf_singleton, h1, h2, h3, h4', zero_add, s2,
        r2, hinf]
      apply key; omega
    · rw [show Finset.Icc (1 + 1) (2 ^ 2) = {2, 3, 4} by decide]
      simp only [Finset.iInf_insert, Finset.iInf_singleton, h2, h3, h4',
        show 1 + 1 = 2 from rfl, s3, r3, hinf]
      apply key; omega
    · rw [show Finset.Icc (2 + 1) (2 ^ 2) = {3, 4} by decide]
      simp only [Finset.iInf_insert, Finset.iInf_singleton, h3, h4',
        show 2 + 1 = 3 from rfl, s4 3 le_rfl (by omega), r4, hinf]
      apply key; omega
    · rw [show Finset.Icc (3 + 1) (2 ^ 2) = {4} by decide]
      simp only [Finset.iInf_singleton, h4', show 3 + 1 = 4 from rfl,
        s4 4 (by omega) le_rfl, r4]
      apply key; omega

end Arrangement
