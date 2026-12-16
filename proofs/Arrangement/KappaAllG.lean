import Arrangement.LevRudnevAttain
import Arrangement.BaseConnectivity
import Arrangement.FreshSymbolCut
import Arrangement.ProfileBridge

/-!
# Extra-connectivity for every `g`, up to an additive constant

For `K ≥ 3`, every `g`, and large `m`, in `A(K+m, K)`:

`(m+1) σ_K(g+1) - C(K,g) ≤ κ_g ≤ (m+1) σ_K(g+1) - (g+1) K`,

so `κ_g(A(n,K)) / n → σ_K(g+1)` as `n → ∞` with `K`, `g` fixed.
-/

namespace Arrangement

open Finset ExtraConnectivity Classical

/-- `σ_K` is nondecreasing in the volume. -/
theorem sigma_mono : ∀ (K : ℕ) {a b : ℕ}, a ≤ b → sigma K a ≤ sigma K b := by
  intro K
  induction K with
  | zero => intro a b _; simp [sigma]
  | succ K ih =>
    intro a b hab
    rw [alpha_sigma_kedge K a b hab, alpha_sigma_kedge K b b le_rfl]
    exact Nat.add_le_add (alpha_mono K 0 hab)
      (Finset.sum_le_sum (fun c _ => ih (alpha_mono K c hab)))

/-- **All-`g` upper bound.** -/
theorem kappa_le_sigma {K m g : ℕ} (hK : 2 ≤ K) (hm : (g + 1) * (K + 1) ≤ m) :
    kappa g (K + m) K ≤ (((m + 1) * sigma K (g + 1) - (g + 1) * K : ℕ) : ℕ∞) := by
  have hsplit : K * (g + 1) + K + g + 1 = (g + 1) * (K + 1) + K := by ring
  have hKA : K * (g + 1) ≤ K + m := by omega
  obtain ⟨Q, hc, hd, -, hbd, hco⟩ :=
    Fam_all (n := K + m) (A := g + 1) (by omega) K (by omega) hKA
  set H := Q (g + 1) with hH
  have hcard : H.card = g + 1 := hc _ le_rfl
  have hused : (usedSyms H).card ≤ K * (g + 1) := by
    have : (usedSyms H).card ≤ (Finset.range (K * (g + 1))).card := by
      apply Finset.card_le_card_of_injOn (fun s : Fin (K + m) => s.val)
      · intro s hs
        obtain ⟨v, hv, hvs⟩ := Finset.mem_biUnion.mp hs
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hvs
        exact Finset.mem_range.mpr (hbd _ le_rfl v hv i)
      · intro a _ b _ h; exact Fin.ext h
    simpa using this
  have hcut := boundary_isGExtraCut_of_connected (g := g) (H := H) hK (hco _ le_rfl) hcard (by omega)
  refine (kappa_le_of_isGExtraCut hcut).trans ?_
  rw [StarCut.card_boundary]
  have hid := score_identity H hcard (show K ≤ K + m by omega)
  rw [show K + m - K = m by omega] at hid
  have hD : (g + 1) * K - sum_unique_roots H = cube K (g + 1) := by
    have := hd _ le_rfl
    unfold Claims.PaperLevel.defect at this
    rwa [← hH, hcard] at this
  rw [hD] at hid
  have hcs := cube_add_sigma K (g + 1)
  have h1 : (m + 1) * cube K (g + 1) + (m + 1) * sigma K (g + 1) =
      (g + 1) * K * m + (g + 1) * K := by
    rw [← Nat.mul_add, hcs]; ring
  exact_mod_cast (show external_neighbors H ≤ (m + 1) * sigma K (g + 1) - (g + 1) * K by omega)

/-- The `g`-dependent additive error in the lower bound. -/
def kappaError (K g : ℕ) : ℕ :=
  (((g + 1) * K) ^ 2 / 4) * (((g + 1) * K) ^ 2 / 4 + K)

/-- **All-`g` lower bound** at large slack. -/
theorem sigma_le_kappa {n' k g : ℕ} (hk : 2 ≤ k) (hm : ((g + 1) * (k + 1)) ^ 4 ≤ n' - k) :
    (((n' - k + 1) * sigma (k + 1) (g + 1) - kappaError (k + 1) g : ℕ) : ℕ∞) ≤
      kappa g (n' + 1) (k + 1) := by
  set B0 := (g + 1) * (k + 1) with hB0
  set m := n' - k with hmdef
  set Rm := B0 ^ 2 / 4 with hRm
  have hB3 : 3 ≤ B0 := by rw [hB0]; nlinarith
  have hB2 : B0 ^ 2 ≤ B0 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hBB : B0 ≤ B0 ^ 2 := by rw [sq]; exact Nat.le_mul_self _
  have h9 : 3 * B0 ≤ B0 ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hB3
  have hE : kappaError (k + 1) g = Rm * (Rm + (k + 1)) := by rw [hRm, hB0]; rfl
  have hBE : B0 ≤ kappaError (k + 1) g := by
    rw [hE]
    have h1 : B0 ≤ Rm * 3 := by omega
    have h2 : Rm * 3 ≤ Rm * (Rm + (k + 1)) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hsig : sigma (k + 1) (g + 1) ≤ B0 := by
    have := sigma_le_mul (k + 1) (g + 1)
    rw [hB0, Nat.mul_comm]; exact this
  apply kappa_ge_of_capped_profile (n' := n') (k := k) (g := g) hk B0 (by omega)
    (by omega)
  · have h1 : (m + 1) * sigma (k + 1) (g + 1) ≤ (m + 1) * B0 := Nat.mul_le_mul_left _ hsig
    have h2 : (m + 1) * B0 = B0 * m + B0 := by ring
    rw [← hmdef]; omega
  intro r hr1 hr4
  have hrRm : r ≤ Rm := by omega
  have hrm : r ≤ m := by omega
  have hexs : ∃ V : Finset (ArrVertex (n' + 1) (k + 1)), V.card = r := by
    have hc : Fintype.card (ArrVertex (n' + 1) (k + 1)) =
        Nat.descFactorial (n' + 1) (k + 1) := card_arrVertex_eq _ _
    have hp : (n' + 1 + 1 - (k + 1)) ^ (k + 1) ≤ Nat.descFactorial (n' + 1) (k + 1) :=
      Nat.pow_sub_le_descFactorial _ _
    have h1 : n' + 1 + 1 - (k + 1) = m + 1 := by omega
    rw [h1] at hp
    have h2 : m + 1 ≤ (m + 1) ^ (k + 1) := Nat.le_self_pow (by omega) _
    have : r ≤ (Finset.univ : Finset (ArrVertex (n' + 1) (k + 1))).card := by
      rw [Finset.card_univ, hc]; omega
    obtain ⟨V, -, hV⟩ := Finset.exists_subset_card_eq this
    exact ⟨V, hV⟩
  refine le_csInf ?_ ?_
  · obtain ⟨V, hV⟩ := hexs
    exact ⟨_, V, hV, rfl⟩
  · rintro b ⟨V, hV, rfl⟩
    have hid := score_identity V hV (show k + 1 ≤ n' + 1 by omega)
    rw [show n' + 1 - (k + 1) = m by omega] at hid
    have hD := defect_le_Fk (k + 1) V
    unfold Claims.PaperLevel.defect at hD
    rw [hV, Fk_eq_cube] at hD
    have hX := cross_collision_bound_factor_one V
    rw [hV] at hX
    have hX' : cross_collisions V ≤ r * r := le_trans hX (Nat.sub_le _ _)
    have hmono := sigma_mono (k + 1) hr1
    have hcs := cube_add_sigma (k + 1) r
    have h1 : (m + 1) * (r * (k + 1) - sum_unique_roots V) + (m + 1) * sigma (k + 1) r
        ≤ (m + 1) * ((k + 1) * r) := by
      rw [← Nat.mul_add, ← hcs]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hD _)
    have h2 : (m + 1) * ((k + 1) * r) = r * (k + 1) * m + r * (k + 1) := by ring
    have h3 : (m + 1) * sigma (k + 1) (g + 1) ≤ (m + 1) * sigma (k + 1) r :=
      Nat.mul_le_mul_left _ hmono
    have h4 : r * r + r * (k + 1) ≤ kappaError (k + 1) g := by
      rw [hE, ← Nat.mul_add]
      exact Nat.mul_le_mul hrRm (Nat.add_le_add_right hrRm _)
    omega

/-- **All-`(K,g)` sandwich**: `κ_g(A(K+m,K)) = (m+1) σ_K(g+1) + O_{K,g}(1)`. -/
theorem kappa_all_g_sandwich {K m g : ℕ} (hK : 3 ≤ K) (hm : ((g + 1) * K) ^ 4 ≤ m) :
    (((m + 1) * sigma K (g + 1) - kappaError K g : ℕ) : ℕ∞) ≤ kappa g (K + m) K ∧
    kappa g (K + m) K ≤ (((m + 1) * sigma K (g + 1) - (g + 1) * K : ℕ) : ℕ∞) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have hB : 3 ≤ (g + 1) * (k + 1) := by nlinarith
  have hbig : (g + 1) * (k + 1 + 1) ≤ m := by
    have h1 : (g + 1) * (k + 1 + 1) ≤ 2 * ((g + 1) * (k + 1)) := by nlinarith
    have h2 : 2 * ((g + 1) * (k + 1)) ≤ ((g + 1) * (k + 1)) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    have h3 : ((g + 1) * (k + 1)) ^ 2 ≤ ((g + 1) * (k + 1)) ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hlow := sigma_le_kappa (n' := k + m) (k := k) (g := g) (by omega)
    (by rw [show k + m - k = m by omega]; exact hm)
  rw [show k + m - k = m by omega, show k + m + 1 = k + 1 + m by omega] at hlow
  exact ⟨hlow, kappa_le_sigma (by omega) hbig⟩

end Arrangement
