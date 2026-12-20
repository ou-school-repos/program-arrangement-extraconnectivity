import Arrangement.RestrictedSharpGap

/-!
# Boundary of a large component: the linear-slack bound

With `k = j + 2` and `B = σ_k(g+1)`, at slack `m ≥ max{10, k} B` every set of at
least `g + 1` and at most half the vertices of `A(m+k, k)` has external boundary
at least `(m+1)B - (A_k/2) B²`, with no size-cap constant in the error.
-/

set_option autoImplicit false

namespace Arrangement.LinearSlack

open Arrangement Arrangement.ExtraConnectivity Finset

/-- **Linear-slack boundary bound.** No `Q_B` enters: the error is `A_k B² / 2`. -/
theorem nbr_card_ge_sigma_linear {m : ℕ} (j g : ℕ)
    (hm : 10 * sigma (j + 2) (g + 1) ≤ m)
    (hkm : (j + 2) * sigma (j + 2) (g + 1) ≤ m)
    (A : Finset (ArrVertex (m + j + 2) (j + 2)))
    (hA : g + 1 ≤ A.card)
    (hhalf : 2 * A.card ≤ Fintype.card (ArrVertex (m + j + 2) (j + 2))) :
    (m + 1) * sigma (j + 2) (g + 1) ≤
      (nbr A).card + Ak (j + 2) / 2 * sigma (j + 2) (g + 1) ^ 2 := by
  classical
  set B := sigma (j + 2) (g + 1) with hBdef
  have hkB : j + 2 ≤ B := by
    have h1 : sigma (j + 2) 1 = j + 2 := sigma_one (by omega)
    have h2 := sigma_mono (j + 2) (by omega : 1 ≤ g + 1)
    omega
  by_contra hcon
  have hlt : (nbr A).card < (m + 1) * B := by omega
  have hF : 10 * (nbr A).card < (m + 1) * m := by
    calc 10 * (nbr A).card < 10 * ((m + 1) * B) := by omega
      _ = (m + 1) * (10 * B) := by ring
      _ ≤ (m + 1) * m := Nat.mul_le_mul_left _ hm
  have hcap := size_cap (m := m) j (nbr A).card hF A hhalf le_rfl
  have h3R : 3 * A.card ^ (j + 1) ≤ 2 ^ j * B ^ (j + 2) := by
    have hpow : (nbr A).card ^ (j + 2) ≤ (m + 1) ^ (j + 2) * B ^ (j + 2) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (Nat.le_of_lt hlt) _
    have h : (m + 1) ^ (j + 2) * (3 * A.card ^ (j + 1)) ≤
        (m + 1) ^ (j + 2) * (2 ^ j * B ^ (j + 2)) := by
      calc (m + 1) ^ (j + 2) * (3 * A.card ^ (j + 1))
          = 3 * (m + 1) ^ (j + 2) * A.card ^ (j + 1) := by ring
        _ ≤ 2 ^ j * (nbr A).card ^ (j + 2) := hcap
        _ ≤ 2 ^ j * ((m + 1) ^ (j + 2) * B ^ (j + 2)) := Nat.mul_le_mul_left _ hpow
        _ = (m + 1) ^ (j + 2) * (2 ^ j * B ^ (j + 2)) := by ring
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  have hR2 : A.card < B ^ 2 := by
    have hB2 : 2 ^ j * B ^ (j + 2) ≤ (B ^ 2) ^ (j + 1) := by
      calc 2 ^ j * B ^ (j + 2) ≤ B ^ j * B ^ (j + 2) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
        _ = (B ^ 2) ^ (j + 1) := by rw [← pow_add, ← pow_mul]; ring_nf
    by_contra hge
    have hle : (B ^ 2) ^ (j + 1) ≤ A.card ^ (j + 1) :=
      Nat.pow_le_pow_left (by omega) _
    have hpos : 0 < A.card ^ (j + 1) := by
      have : 0 < A.card := by omega
      positivity
    omega
  have hcoll := two_mul_collisions_add_lt (by omega) A hlt hR2 hkm
  have heven : 2 * (Ak (j + 2) / 2) = Ak (j + 2) := by
    apply Nat.two_mul_div_two_of_even
    unfold Ak
    refine (even_two_mul _).add (Even.mul_right ?_ _)
    rw [show j + 2 - 1 = j + 1 by omega, Nat.mul_comm]
    exact Nat.even_mul_succ_self (j + 1)
  have hBU : B ≤ sum_unique_roots A :=
    le_trans (sigma_mono (j + 2) hA) (sigma_le_sum_unique_roots A)
  have hUR := sum_unique_roots_le_rk A.card A rfl
  have hid := score_identity A rfl (show j + 2 ≤ m + j + 2 by omega)
  rw [show m + j + 2 - (j + 2) = m by omega, ← card_nbr] at hid
  have hsum : (nbr A).card + cross_collisions A + (j + 2) * A.card =
      (m + 1) * sum_unique_roots A := by
    rw [Nat.mul_comm (j + 2) A.card]
    zify [hUR] at hid ⊢
    linear_combination hid
  have hbig : (m + 1) * B ≤ (m + 1) * sum_unique_roots A := Nat.mul_le_mul_left _ hBU
  have herr : cross_collisions A + (j + 2) * A.card ≤ Ak (j + 2) / 2 * B ^ 2 := by
    have h2 : 2 * (cross_collisions A + (j + 2) * A.card) <
        2 * (Ak (j + 2) / 2 * B ^ 2) := by
      calc 2 * (cross_collisions A + (j + 2) * A.card)
          = 2 * cross_collisions A + 2 * (j + 2) * A.card := by ring
        _ < Ak (j + 2) * B ^ 2 := hcoll
        _ = 2 * (Ak (j + 2) / 2 * B ^ 2) := by rw [← Nat.mul_assoc, heven]
    omega
  omega

/-- The linear-slack lower bound on `g`-extra connectivity. -/
theorem kappa_ge_sigma_linear {m : ℕ} (j g : ℕ)
    (hm : 10 * sigma (j + 2) (g + 1) ≤ m)
    (hkm : (j + 2) * sigma (j + 2) (g + 1) ≤ m) :
    (((m + 1) * sigma (j + 2) (g + 1) -
        Ak (j + 2) / 2 * sigma (j + 2) (g + 1) ^ 2 : ℕ) : ℕ∞) ≤
      ExtraConnectivity.kappa g (m + j + 2) (j + 2) := by
  classical
  unfold ExtraConnectivity.kappa
  apply le_iInf
  intro F
  apply le_iInf
  intro hF
  obtain ⟨C, hsize, hhalf, hboundary⟩ :=
    ExtraConnectivity.gExtraCut_has_small_component hF
  have hN := nbr_card_ge_sigma_linear j g hm hkm C hsize hhalf
  have hNF : (m + 1) * sigma (j + 2) (g + 1) -
      Ak (j + 2) / 2 * sigma (j + 2) (g + 1) ^ 2 ≤ F.card := by
    have hcards := Finset.card_le_card hboundary
    rw [StarCut.card_boundary] at hcards
    rw [card_nbr] at hN
    omega
  exact_mod_cast hNF

end Arrangement.LinearSlack
