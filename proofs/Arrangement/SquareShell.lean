import Arrangement.CubeOrderAttainment

/-!
# Square-shell order on `ℕ²` (K = 2 extremizers)

`psi j` enumerates `ℕ²` shell by shell: shell `m` is `(m,0),…,(m,m-1),(0,m),…,(m,m)`.
This file proves `psi` injective, bounds its coordinates on `j < a`, and the arithmetic
that `U₀(a) := (M+1) + (M or M+1)` lies below every `b + ⌈a/b⌉`.
-/

namespace Arrangement

open Finset

def psi (j : ℕ) : ℕ × ℕ :=
  if j - Nat.sqrt j * Nat.sqrt j < Nat.sqrt j
  then (Nat.sqrt j, j - Nat.sqrt j * Nat.sqrt j)
  else (j - Nat.sqrt j * Nat.sqrt j - Nat.sqrt j, Nat.sqrt j)

lemma sqrt_facts (j : ℕ) :
    Nat.sqrt j * Nat.sqrt j ≤ j ∧ j < (Nat.sqrt j + 1) * (Nat.sqrt j + 1) :=
  ⟨Nat.sqrt_le j, Nat.lt_succ_sqrt j⟩

lemma psi_le_sqrt (j : ℕ) : (psi j).1 ≤ Nat.sqrt j ∧ (psi j).2 ≤ Nat.sqrt j := by
  obtain ⟨h1, h2⟩ := sqrt_facts j
  have h2' : j < Nat.sqrt j * Nat.sqrt j + 2 * Nat.sqrt j + 1 := by nlinarith
  unfold psi
  split_ifs with h <;> simp <;> omega

lemma psi_inj {j j' : ℕ} (h : psi j = psi j') : j = j' := by
  obtain ⟨a1, a2⟩ := sqrt_facts j
  obtain ⟨b1, b2⟩ := sqrt_facts j'
  have a2' : j < Nat.sqrt j * Nat.sqrt j + 2 * Nat.sqrt j + 1 := by nlinarith
  have b2' : j' < Nat.sqrt j' * Nat.sqrt j' + 2 * Nat.sqrt j' + 1 := by nlinarith
  unfold psi at h
  generalize Nat.sqrt j = m at *
  generalize Nat.sqrt j' = m' at *
  split_ifs at h with c1 c2 c2 <;> simp [Prod.ext_iff] at h
  · have : m = m' := by omega
    subst this; omega
  · omega
  · omega
  · have : m = m' := by omega
    subst this; omega

/-- Upper bound on the projection sum of the first `a` cells of the square-shell order. -/
def U0 (a : ℕ) : ℕ :=
  (Nat.sqrt (a - 1) + 1) +
    (if a - 1 - Nat.sqrt (a - 1) * Nat.sqrt (a - 1) < Nat.sqrt (a - 1)
     then Nat.sqrt (a - 1) else Nat.sqrt (a - 1) + 1)

lemma U0_le {a : ℕ} (ha : 1 ≤ a) :
    ∀ b, 1 ≤ b → b ≤ a → U0 a ≤ b + (a + b - 1) / b := by
  intro b hb hba
  obtain ⟨h1, h2⟩ := sqrt_facts (a - 1)
  have h2' : a - 1 < Nat.sqrt (a - 1) * Nat.sqrt (a - 1) + 2 * Nat.sqrt (a - 1) + 1 := by nlinarith
  generalize hM : Nat.sqrt (a - 1) = M at *
  set c := (a + b - 1) / b with hc
  have hbc : a ≤ b * c := by
    have h1 : b * c + (a + b - 1) % b = a + b - 1 := Nat.div_add_mod _ _
    have h2 := Nat.mod_lt (a + b - 1) (by omega : 0 < b)
    omega
  unfold U0
  rw [hM]
  split_ifs with ht
  · by_contra hlt
    push Not at hlt
    have hsum : b + c ≤ 2 * M := by omega
    have : 4 * (b * c) ≤ (b + c) * (b + c) := by nlinarith [sq_nonneg ((b : ℤ) - c)]
    have h4 : (b + c) * (b + c) ≤ (2 * M) * (2 * M) := Nat.mul_le_mul hsum hsum
    have : b * c ≤ M * M := by nlinarith
    omega
  · by_contra hlt
    push Not at hlt
    have hsum : b + c ≤ 2 * M + 1 := by omega
    have : 4 * (b * c) ≤ (b + c) * (b + c) := by nlinarith [sq_nonneg ((b : ℤ) - c)]
    have h4 : (b + c) * (b + c) ≤ (2 * M + 1) * (2 * M + 1) := Nat.mul_le_mul hsum hsum
    have : b * c ≤ M * M + M := by nlinarith
    omega

lemma psi_bounds {a j : ℕ} (ha : 1 ≤ a) (hj : j < a) :
    (psi j).1 ≤ Nat.sqrt (a - 1) ∧
    (psi j).2 ≤ (if a - 1 - Nat.sqrt (a - 1) * Nat.sqrt (a - 1) < Nat.sqrt (a - 1)
                 then Nat.sqrt (a - 1) - 1 else Nat.sqrt (a - 1)) := by
  obtain ⟨hs1, hs2⟩ := psi_le_sqrt j
  have hmono : Nat.sqrt j ≤ Nat.sqrt (a - 1) := Nat.sqrt_le_sqrt (by omega)
  obtain ⟨f1, f2⟩ := sqrt_facts j
  obtain ⟨g1, g2⟩ := sqrt_facts (a - 1)
  have f2' : j < Nat.sqrt j * Nat.sqrt j + 2 * Nat.sqrt j + 1 := by nlinarith
  refine ⟨le_trans hs1 hmono, ?_⟩
  split_ifs with ht
  · -- last shell is only partially filled on the column side
    unfold psi
    rcases Nat.lt_or_ge (Nat.sqrt j) (Nat.sqrt (a - 1)) with hlt | hge
    · split_ifs <;> simp <;> omega
    · have heq : Nat.sqrt j = Nat.sqrt (a - 1) := le_antisymm hmono hge
      rw [heq] at f1 ⊢
      have : j ≤ a - 1 := by omega
      split_ifs <;> simp <;> omega
  · omega

end Arrangement
