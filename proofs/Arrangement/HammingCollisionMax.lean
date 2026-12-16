import Arrangement.CollisionBoundClosed
import Arrangement.EventualProfile
import Arrangement.CrossTop

/-!
# Collision maximality of the Hamming ball

Discharges the `hcol` hypothesis of `kappa_exact_of_collisions`: among maximum-defect
`R`-sets in `A(n,K)` with `R ≤ 2^K`, the Hamming-profile sets attain the top collision
count `Xi K R = C_constant R - E_seq R`.
-/

namespace Arrangement

theorem hamming_collision_max {n K R : ℕ} (hK : 1 ≤ K) (hR2 : R ≤ 2 ^ K)
    (h_cond : can_embed_hypercube R n K) :
    ∀ V : Finset (ArrVertex n K), V.card = R →
      sum_unique_roots V = R * K - E_seq R →
      ∀ W : Finset (ArrVertex n K), W.card = R →
        external_neighbors W = hamming_profile R n K →
        sum_unique_roots W = R * K - E_seq R →
        cross_collisions V ≤ cross_collisions W := by
  intro V hV hVr W hW hWext hWr
  by_cases hR0 : R = 0
  · subst hR0
    have : V = ∅ := Finset.card_eq_zero.mp hV
    subst this
    rw [mdc_cross_collisions_empty]
    exact Nat.zero_le _
  have hRpos : 1 ≤ R := by omega
  obtain ⟨hnk, hk⟩ := h_cond
  set d := bit_length (R - 1) with hd
  have hB := hamming_ball_card (R := R) (n := n) (k := K) hk (by omega) hd
  have hBr := hb_sum_unique_roots (R := R) (n := n) (k := K) hk (by omega) hd
  have hcross := hb_cross_collisions_closed R hRpos d hd hk (by omega)
  have hBext := hamming_ball_eval hk (by omega) hd hcross
  set B := hamming_ball_subset R n K d hk (by omega) with hBdef
  have hcrossB : cross_collisions B + E_seq R = C_constant R := hcross
  -- Xi bound for V
  have hdefV : Claims.PaperLevel.defect V = E_seq R := by
    unfold Claims.PaperLevel.defect
    rw [hV, hVr]; omega
  have hXV := cross_collisions_le_Xi K hK V hV hdefV
  rw [Xi_of_le hR2] at hXV
  -- W has the same collisions as B by the score identity
  have hKn : K ≤ n := by omega
  have hidW := total_coord_edges_eq W hKn
  have hidB := total_coord_edges_eq B hKn
  have hdW := external_neighbors_decomp W (external_neighbors_le_total_coord W)
  have hdB := external_neighbors_decomp B (external_neighbors_le_total_coord B)
  have hleW := external_neighbors_le_total_coord W
  have hleB := external_neighbors_le_total_coord B
  rw [hW] at hidW
  rw [hB] at hidB
  have hUeq : sum_unique_roots B = sum_unique_roots W := by omega
  have hXeq : cross_collisions W = cross_collisions B := by
    rw [hUeq] at hidB
    have hHW : external_neighbors W = external_neighbors B := by
      rw [hWext, hBext]; rfl
    unfold cross_collisions
    omega
  omega

end Arrangement
