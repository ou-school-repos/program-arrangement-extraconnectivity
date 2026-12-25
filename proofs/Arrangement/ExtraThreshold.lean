import Arrangement.KappaAllG
import Arrangement.LinearSlackCap

/-!
# Boundary of a large component at linear slack

With `k = j + 2`, `B = σ_k(g+1)` and `Q` any bound on the size cap, every set of
at least `g + 1` and at most half the vertices of `A(m+k, k)` has external
boundary at least `(m+1)B - QB`.  This is the lower bound of the sharper
extra-connectivity threshold; it does not by itself state `κ_g`.
-/

set_option autoImplicit false

namespace Arrangement.LinearSlack

open Arrangement Arrangement.ExtraConnectivity Finset

theorem nbr_card_ge_sigma {m : ℕ} (j g Q : ℕ)
    (hm : 10 * sigma (j + 2) (g + 1) ≤ m)
    (hQ : ∀ q : ℕ, 3 * q ^ (j + 1) ≤ 2 ^ j * sigma (j + 2) (g + 1) ^ (j + 2) → q ≤ Q)
    (hQm : Q ≤ m)
    (A : Finset (ArrVertex (m + j + 2) (j + 2)))
    (hA : g + 1 ≤ A.card)
    (hhalf : 2 * A.card ≤ Fintype.card (ArrVertex (m + j + 2) (j + 2))) :
    (m + 1) * sigma (j + 2) (g + 1) ≤ (nbr A).card + Q * sigma (j + 2) (g + 1) := by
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
  have hRQ : A.card ≤ Q := by
    apply hQ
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
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBU : B ≤ sum_unique_roots A :=
    le_trans (sigma_mono (j + 2) hA) (sigma_le_sum_unique_roots A)
  have hUR := sum_unique_roots_le_rk A.card A rfl
  have hkU : j + 2 ≤ sum_unique_roots A := le_trans hkB hBU
  have hid := score_identity A rfl (show j + 2 ≤ m + j + 2 by omega)
  rw [show m + j + 2 - (j + 2) = m by omega, ← card_nbr] at hid
  have hX := collision_volume_bound A hne
  rw [show j + 2 - 1 = j + 1 by omega] at hX
  have hRm : A.card ≤ m := le_trans hRQ hQm
  apply hcon
  zify [hUR, hkU] at hid hX hBU hkB hRQ hRm ⊢
  set R : ℤ := (A.card : ℤ) with hR
  set U : ℤ := (sum_unique_roots A : ℤ) with hU
  set E : ℤ := ((nbr A).card : ℤ) with hE
  set X : ℤ := (cross_collisions A : ℤ) with hXdef
  set b : ℤ := (B : ℤ) with hb
  have hR0 : 0 ≤ R := by positivity
  have hj0 : (0 : ℤ) ≤ (j : ℤ) := by positivity
  have hsum : E + X + ((j : ℤ) + 2) * R = ((m : ℤ) + 1) * U := by
    linear_combination hid
  have hcoef : 0 ≤ ((j : ℤ) + 2) * ((m : ℤ) + 1) - ((j : ℤ) + 1) * R := by
    nlinarith [mul_le_mul_of_nonneg_left hRm (by omega : (0 : ℤ) ≤ (j : ℤ) + 1)]
  have h1 := mul_le_mul_of_nonneg_right hBU hcoef
  have h2 := mul_le_mul_of_nonneg_left hkB hR0
  have h3 := mul_le_mul_of_nonneg_right hRQ (show (0 : ℤ) ≤ b by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℤ) ≤ (j : ℤ) + 2 by omega)
  have hfinal : ((j : ℤ) + 2) * (((m : ℤ) + 1) * b) ≤
      ((j : ℤ) + 2) * (E + (Q : ℤ) * b) := by
    have hkE : ((j : ℤ) + 2) * E =
        ((j : ℤ) + 2) * (((m : ℤ) + 1) * U) - ((j : ℤ) + 2) * X
          - ((j : ℤ) + 2) * (((j : ℤ) + 2) * R) := by
      linear_combination ((j : ℤ) + 2) * hsum
    nlinarith
  exact le_of_mul_le_mul_left hfinal (by omega)

/-- The large-component boundary estimate gives the lower half of the
extra-connectivity sandwich.  Here `Q` is any valid size-cap bound. -/
theorem kappa_ge_sigma {m : ℕ} (j g Q : ℕ)
    (hm : 10 * sigma (j + 2) (g + 1) ≤ m)
    (hQ : ∀ q : ℕ, 3 * q ^ (j + 1) ≤ 2 ^ j * sigma (j + 2) (g + 1) ^ (j + 2) → q ≤ Q)
    (hQm : Q ≤ m) :
    (((m + 1) * sigma (j + 2) (g + 1) - Q * sigma (j + 2) (g + 1) : ℕ) : ℕ∞) ≤
      ExtraConnectivity.kappa g (m + j + 2) (j + 2) := by
  classical
  unfold ExtraConnectivity.kappa
  apply le_iInf
  intro F
  apply le_iInf
  intro hF
  obtain ⟨C, hsize, hhalf, hboundary⟩ :=
    ExtraConnectivity.gExtraCut_has_small_component hF
  have hN := nbr_card_ge_sigma j g Q hm hQ hQm C hsize hhalf
  have hNF :
      (m + 1) * sigma (j + 2) (g + 1) - Q * sigma (j + 2) (g + 1) ≤ F.card := by
    have hcards := Finset.card_le_card hboundary
    rw [StarCut.card_boundary] at hcards
    rw [card_nbr] at hN
    omega
  exact_mod_cast hNF

/-- Two-sided large-slack bound on `g`-extra connectivity. -/
theorem kappa_sigma_sandwich {m : ℕ} (j g Q : ℕ)
    (hm : 10 * sigma (j + 2) (g + 1) ≤ m)
    (hQ : ∀ q : ℕ, 3 * q ^ (j + 1) ≤ 2 ^ j * sigma (j + 2) (g + 1) ^ (j + 2) → q ≤ Q)
    (hQm : Q ≤ m)
    (hupper : (g + 1) * (j + 3) ≤ m) :
    (((m + 1) * sigma (j + 2) (g + 1) - Q * sigma (j + 2) (g + 1) : ℕ) : ℕ∞) ≤
        ExtraConnectivity.kappa g (m + j + 2) (j + 2) ∧
      ExtraConnectivity.kappa g (m + j + 2) (j + 2) ≤
        (((m + 1) * sigma (j + 2) (g + 1) - (g + 1) * (j + 2) : ℕ) : ℕ∞) := by
  have hK : 2 ≤ j + 2 := by omega
  have hupper' : (g + 1) * ((j + 2) + 1) ≤ m := by
    simpa [show j + 3 = (j + 2) + 1 by omega] using hupper
  refine ⟨kappa_ge_sigma j g Q hm hQ hQm, ?_⟩
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    Arrangement.kappa_le_sigma (K := j + 2) (m := m) (g := g) hK hupper'

end Arrangement.LinearSlack
