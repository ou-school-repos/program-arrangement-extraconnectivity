import Arrangement.LevRudnevAttain
import Arrangement.BaseConnectivity
import Arrangement.FreshSymbolCut
import Arrangement.ProfileBridge
import Arrangement.CollisionVolume
import Arrangement.LevRudnevDeficit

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

/-- A nonempty set has at least one root in every coordinate. -/
private theorem sum_unique_roots_ge_k_of_nonempty {n k : ℕ}
    (V : Finset (ArrVertex n k)) (hne : V.Nonempty) :
    k ≤ sum_unique_roots V := by
  classical
  rw [sum_unique_roots_eq_sum]
  calc
    k = ∑ _p : Fin k, 1 := by simp
    _ ≤ ∑ p : Fin k, unique_roots p V :=
      Finset.sum_le_sum fun p _ => by
        unfold unique_roots
        obtain ⟨v, hv⟩ := hne
        exact Finset.card_pos.mpr ⟨drop_pos v p, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩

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
  (sigma K (g + 1) ^ 2 / 4) * sigma K (g + 1)

/-- **All-`g` lower bound** at large slack. -/
theorem sigma_le_kappa {n' k g : ℕ} (hk : 2 ≤ k)
    (hm : sigma (k + 1) (g + 1) ^ 2 ≤ n' - k) :
    (((n' - k + 1) * sigma (k + 1) (g + 1) - kappaError (k + 1) g : ℕ) : ℕ∞) ≤
      kappa g (n' + 1) (k + 1) := by
  set B0 := sigma (k + 1) (g + 1) with hB0
  set m := n' - k with hmdef
  set Rm := B0 ^ 2 / 4 with hRm
  have hB3 : 3 ≤ B0 := by
    rw [hB0]
    have hone : sigma (k + 1) 1 = k + 1 := sigma_one (by omega)
    have hmono := sigma_mono (k + 1) (by omega : 1 ≤ g + 1)
    omega
  have hB2 : B0 ^ 2 ≤ m := by simpa [hmdef] using hm
  have hBB : B0 ≤ B0 ^ 2 := by rw [sq]; exact Nat.le_mul_self _
  have h9 : 3 * B0 ≤ B0 ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hB3
  have hE : kappaError (k + 1) g = Rm * sigma (k + 1) (g + 1) := by
    change B0 ^ 2 / 4 * _ = _
    rw [hRm]
  have hsig : sigma (k + 1) (g + 1) ≤ B0 := by rw [hB0]
  have hsigK : k + 1 ≤ sigma (k + 1) (g + 1) := by
    have h1 : sigma (k + 1) 1 = k + 1 := sigma_one (by omega)
    have := sigma_mono (k + 1) (by omega : 1 ≤ g + 1)
    omega
  have hRmlo : Rm * 4 ≤ B0 ^ 2 := Nat.div_mul_le_self _ _
  have hRmhi : B0 ^ 2 < 4 * (Rm + 1) := by
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4)).mp
      (Nat.lt_succ_self Rm)
    rw [hRm] at this
    omega
  have hRmB0 : B0 ≤ 2 * Rm := by nlinarith [h9, hRmlo, hRmhi]
  have hErrorB0 : B0 ≤ kappaError (k + 1) g := by
    rw [hE]
    have hfactor : 2 ≤ sigma (k + 1) (g + 1) := by omega
    calc B0 ≤ 2 * Rm := hRmB0
      _ ≤ Rm * sigma (k + 1) (g + 1) := by
        nlinarith [Nat.mul_le_mul_left Rm hfactor]
  have hLB : (m + 1) * sigma (k + 1) (g + 1) - kappaError (k + 1) g ≤
      B0 * m + 1 := by
    have h1 : (m + 1) * sigma (k + 1) (g + 1) ≤ (m + 1) * B0 :=
      Nat.mul_le_mul_left _ hsig
    have h2 : (m + 1) * B0 = B0 * m + B0 := by ring
    omega
  apply kappa_ge_of_capped_profile (n' := n') (k := k) (g := g) hk B0 (by omega)
    (by simpa [hmdef] using hB2) (by rw [← hmdef]; exact hLB)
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
    have hVpos : 0 < V.card := by rw [hV]; omega
    have hne : V.Nonempty := Finset.card_pos.mp hVpos
    have hX := collision_volume_bound V hne
    rw [hV] at hX
    have hmono := sigma_mono (k + 1) hr1
    have hcs := cube_add_sigma (k + 1) r
    have h1 : (m + 1) * (r * (k + 1) - sum_unique_roots V) + (m + 1) * sigma (k + 1) r
        ≤ (m + 1) * ((k + 1) * r) := by
      rw [← Nat.mul_add, ← hcs]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hD _)
    have h2 : (m + 1) * ((k + 1) * r) = r * (k + 1) * m + r * (k + 1) := by ring
    have h3 : (m + 1) * sigma (k + 1) (g + 1) ≤ (m + 1) * sigma (k + 1) r :=
      Nat.mul_le_mul_left _ hmono
    have hrquarter : 4 * r ≤ B0 ^ 2 := by
      have := hrRm
      rw [hRm] at this
      omega
    have hcoef : k * r ≤ (k + 1) * (m + 1) := by
      have hfour : 4 * r ≤ m := by omega
      nlinarith
    have hscore := hid
    have hU : k + 1 ≤ sum_unique_roots V := sum_unique_roots_ge_k_of_nonempty V hne
    have hUupper := sum_unique_roots_le_rk r V hV
    have hscore' : external_neighbors V + (k + 1) * r + cross_collisions V =
        (m + 1) * sum_unique_roots V := by
      have hsub : r * (k + 1) - sum_unique_roots V + sum_unique_roots V =
          r * (k + 1) := Nat.sub_add_cancel hUupper
      have hadd := congrArg (fun x => x + (m + 1) * sum_unique_roots V) hscore
      have hmul : (m + 1) * (r * (k + 1) - sum_unique_roots V) +
          (m + 1) * sum_unique_roots V = (m + 1) * (r * (k + 1)) := by
        rw [← Nat.mul_add, hsub]
      have hcomm : (m + 1) * (r * (k + 1)) =
          r * (k + 1) * m + r * (k + 1) := by ring
      have hadd' : external_neighbors V +
          ((m + 1) * (r * (k + 1) - sum_unique_roots V) +
            (m + 1) * sum_unique_roots V) + cross_collisions V =
          r * (k + 1) * m + (m + 1) * sum_unique_roots V := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hadd
      have hadd'' : r * (k + 1) * m +
          (external_neighbors V + (k + 1) * r + cross_collisions V) =
          r * (k + 1) * m + (m + 1) * sum_unique_roots V := by
        rw [hmul, hcomm] at hadd'
        calc
          _ = external_neighbors V +
              (r * (k + 1) * m + r * (k + 1)) + cross_collisions V := by ring
          _ = _ := hadd'
      exact Nat.add_left_cancel hadd''
    have hX' : (k + 1) * cross_collisions V ≤
        k * r * (sum_unique_roots V - (k + 1)) := by
      have hk : k + 1 - 1 = k := by omega
      rw [hk] at hX
      exact hX
    have hcollision' : (k + 1) * cross_collisions V +
        k * r * (k + 1) ≤ k * r * sum_unique_roots V := by
      have hsub : sum_unique_roots V - (k + 1) + (k + 1) =
          sum_unique_roots V := Nat.sub_add_cancel hU
      calc
        (k + 1) * cross_collisions V + k * r * (k + 1) ≤
            k * r * (sum_unique_roots V - (k + 1)) + k * r * (k + 1) :=
          Nat.add_le_add_right hX' _
        _ = k * r * sum_unique_roots V := by rw [← Nat.mul_add, hsub]
    have hrest : (k + 1) * (k + 1) * r + (k + 1) * cross_collisions V ≤
        (k + 1) * r + k * r * sum_unique_roots V := by
      have hidRest : (k + 1) * (k + 1) * r =
          (k + 1) * r + k * r * (k + 1) := by ring
      rw [hidRest]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        Nat.add_le_add_left hcollision' ((k + 1) * r)
    have hmulscore := congrArg (fun x => (k + 1) * x) hscore'
    have hmulscore' : (k + 1) * external_neighbors V +
        (k + 1) * (k + 1) * r + (k + 1) * cross_collisions V =
        (k + 1) * ((m + 1) * sum_unique_roots V) := by
      calc
        _ = (k + 1) * (external_neighbors V + (k + 1) * r +
            cross_collisions V) := by ring
        _ = _ := hmulscore
    have hN : (k + 1) * external_neighbors V + (k + 1) * r ≥
        ((k + 1) * (m + 1) - k * r) * sum_unique_roots V := by
      have htotal : (k + 1) * ((m + 1) * sum_unique_roots V) ≤
          (k + 1) * external_neighbors V + (k + 1) * r +
            k * r * sum_unique_roots V := by
        calc
          (k + 1) * ((m + 1) * sum_unique_roots V) =
              (k + 1) * external_neighbors V +
                (k + 1) * (k + 1) * r +
                (k + 1) * cross_collisions V := hmulscore'.symm
          _ ≤ _ := by
            simpa [Nat.add_assoc] using
              Nat.add_le_add_left hrest ((k + 1) * external_neighbors V)
      have hcoefEq : ((k + 1) * (m + 1) - k * r) + k * r =
          (k + 1) * (m + 1) := by
        apply Nat.sub_add_cancel
        omega
      have hcoefU : ((k + 1) * (m + 1) - k * r) * sum_unique_roots V +
          k * r * sum_unique_roots V =
          (k + 1) * ((m + 1) * sum_unique_roots V) := by
        calc
          _ = (((k + 1) * (m + 1) - k * r) + k * r) * sum_unique_roots V := by ring
          _ = _ := by rw [hcoefEq]; ring
      rw [← hcoefU] at htotal
      omega
    have hroot := sigma_le_sum_unique_roots V
    rw [hV] at hroot
    have hNsig : (k + 1) * external_neighbors V + (k + 1) * r ≥
        ((k + 1) * (m + 1) - k * r) * sigma (k + 1) (g + 1) := by
      apply le_trans _ hN
      exact Nat.mul_le_mul_left _ (le_trans hmono hroot)
    have hError : r * sigma (k + 1) (g + 1) ≤ kappaError (k + 1) g := by
      rw [hE]
      exact Nat.mul_le_mul_right _ hrRm
    have hDesired : (k + 1) * ((m + 1) * sigma (k + 1) (g + 1)) ≤
        (k + 1) * (external_neighbors V + kappaError (k + 1) g) := by
      have hcoefEq : ((k + 1) * (m + 1) - k * r) + k * r =
          (k + 1) * (m + 1) := Nat.sub_add_cancel hcoef
      have hlargeEq : ((k + 1) * (m + 1) - k * r) *
          sigma (k + 1) (g + 1) +
            (k + 1) * (r * sigma (k + 1) (g + 1)) =
          (k + 1) * (m + 1) * sigma (k + 1) (g + 1) +
            r * sigma (k + 1) (g + 1) := by
        calc
          _ = (((k + 1) * (m + 1) - k * r) + k * r) *
              sigma (k + 1) (g + 1) + r * sigma (k + 1) (g + 1) := by ring
          _ = _ := by rw [hcoefEq]
      have hsum := Nat.add_le_add hNsig (Nat.mul_le_mul_left (k + 1) hError)
      rw [hlargeEq] at hsum
      have hrs : (k + 1) * r ≤ r * sigma (k + 1) (g + 1) := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ hsigK
      have htargetAssoc : (k + 1) * ((m + 1) * sigma (k + 1) (g + 1)) =
          (k + 1) * (m + 1) * sigma (k + 1) (g + 1) := by ring
      have hfinal : (k + 1) * ((m + 1) * sigma (k + 1) (g + 1)) ≤
          (k + 1) * external_neighbors V +
            (k + 1) * kappaError (k + 1) g := by
        rw [htargetAssoc]
        omega
      calc
        _ ≤ _ := hfinal
        _ = _ := by ring
    have hKpos : 0 < k + 1 := by omega
    have hDesired' := Nat.le_of_mul_le_mul_left hDesired hKpos
    exact_mod_cast (show (m + 1) * sigma (k + 1) (g + 1) -
      kappaError (k + 1) g ≤ external_neighbors V by omega)

/-- **All-`(K,g)` sandwich**: `κ_g(A(K+m,K)) = (m+1) σ_K(g+1) + O_{K,g}(1)`. -/
theorem kappa_all_g_sandwich {K m g : ℕ} (hK : 3 ≤ K) (hm : ((g + 1) * K) ^ 2 ≤ m) :
    (((m + 1) * sigma K (g + 1) - kappaError K g : ℕ) : ℕ∞) ≤ kappa g (K + m) K ∧
    kappa g (K + m) K ≤ (((m + 1) * sigma K (g + 1) - (g + 1) * K : ℕ) : ℕ∞) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have hB : 3 ≤ (g + 1) * (k + 1) := by nlinarith
  have hbig : (g + 1) * (k + 1 + 1) ≤ m := by
    have h1 : (g + 1) * (k + 1 + 1) ≤ 2 * ((g + 1) * (k + 1)) := by nlinarith
    have h2 : 2 * ((g + 1) * (k + 1)) ≤ ((g + 1) * (k + 1)) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hlow := sigma_le_kappa (n' := k + m) (k := k) (g := g) (by omega)
    (by
      have hsigma : sigma (k + 1) (g + 1) ≤ (g + 1) * (k + 1) := by
        have := sigma_le_mul (k + 1) (g + 1)
        simpa [Nat.mul_comm] using this
      have hsq := (Nat.pow_le_pow_left hsigma) 2
      rw [show k + m - k = m by omega]
      exact hsq.trans hm)
  rw [show k + m - k = m by omega, show k + m + 1 = k + 1 + m by omega] at hlow
  exact ⟨hlow, kappa_le_sigma (by omega) hbig⟩

end Arrangement
