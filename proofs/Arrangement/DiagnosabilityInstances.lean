import Arrangement.DiagnosabilityBridge
import Arrangement.KappaRangeClosed
import Arrangement.CubeClosureArithmetic
import Arrangement.CrossCollisionsResearch
import Arrangement.Capstone
import Arrangement.A43ExtraConnectivity
import Mathlib.Tactic

/-!
# Unconditional PMC diagnosability families in the binary range

Combines the unconditional exact `κ_g` theorem on the binary range with the
Hamming-ball PMC bridge.  For `k ≥ 3`, non-plateau volumes `g + 1 ≤ 2^k`
(`g + 1 ≠ 2^k - 1`), and large slack, the exact `g`-extra conditional
diagnosability of `A(n,k)` is `κ_g(A(n,k)) + g`.  This includes arbitrarily
large `g` and the cube-completion volume `g = 2^k - 1`; at the plateau volume
`g = 2^k - 2` it jumps to `κ_g + g + 1`
(`exact_diagnosability_binary_plateau_jump`).
-/

namespace Arrangement.DiagnosabilityInstances
open Arrangement Arrangement.Diagnosability Arrangement.StarCut Arrangement.ExtraConnectivity

/-- **Unconditional binary-band PMC diagnosability.** For every non-plateau
volume `g + 1 ≤ 2^k` (`g + 1 ≠ 2^k - 1`) and slack `(2^k k)^4 ≤ n - k`, the
Hamming-ball boundary attains `κ_g`, so exact PMC `g`-extra conditional
diagnosability equals `κ_g(A(n,k)) + g` once the vertex count exceeds twice
the threshold. -/
theorem exact_diagnosability_binary_nonplateau {n k g : ℕ}
    (hk : 3 ≤ k) (hn : k + 2 ≤ n) (hn2 : 2 * k ≤ n)
    (hg : g + 1 ≤ 2 ^ k) (hne : g + 1 ≠ 2 ^ k - 1)
    (hslack : (2 ^ k * k) ^ 4 ≤ n - k)
    (hV : 2 * (hamming_profile (g + 1) n k + g) < Fintype.card (ArrVertex n k)) :
    IsExactGExtraDiagnosability (Ank n k) g (kappaG (Ank n k) g + g) := by
  have hg0 : g + 1 - 1 = g := by omega
  have hbl : bit_length g ≤ k := by
    unfold bit_length
    rw [Nat.size_le]
    omega
  have hcond : can_embed_hypercube (g + 1) n k := by
    unfold can_embed_hypercube
    rw [hg0]
    exact ⟨by omega, hbl⟩
  have hmin : ExtraConnectivity.kappa g n k =
      (hamming_profile (g + 1) n k : ℕ∞) := by
    have h := Arrangement.ExtraConnectivity.kappa_range_closed
      (n' := n - 1) (j := k - 2) (g := g) (by omega)
      (by rw [show k - 2 + 1 + 1 = k by omega]; exact hg)
      (by
        have hsub : n - 1 - (k - 2 + 1) = n - k := by omega
        rw [hsub]
        simpa [show k - 2 + 1 + 1 = k by omega] using hslack)
    have hn' : n - 1 + 1 = n := by omega
    have hk' : (k - 2 + 1) + 1 = k := by omega
    rw [hn', hk'] at h
    rw [ite_eq_right hne] at h
    exact h
  exact exact_diagnosability_hamming_ball hk hn hcond hmin hV

/-- **Plateau lower bound, abstract form.** If every `(g+1)`-set and every
`(2g+2)`-set has more than `κ_g` neighbors, then `G` is
`(κ_g + g + 1)`-diagnosable. -/
theorem tDiagnosable_kappa_add_g_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : ℕ}
    (hV : 2 * (kappaG G g + g + 1) < Fintype.card V)
    (h1 : ∀ D : Finset V, D.card = g + 1 → kappaG G g < (openNbr G D).card)
    (h2 : ∀ D : Finset V, D.card = 2 * g + 2 → kappaG G g < (openNbr G D).card) :
    IsTDiagnosable G g (kappaG G g + g + 1) := by
  classical
  intro F₁ F₂ hne hF₁ hF₂ hc₁ hc₂ hind
  have hO : ∃ o : V, o ∉ F₁ ∪ F₂ := by
    by_contra hnone
    have hcover : (Finset.univ : Finset V) ⊆ F₁ ∪ F₂ := fun x _ => by
      by_contra hx; exact hnone ⟨x, hx⟩
    have := (Finset.card_le_card hcover).trans (Finset.card_union_le F₁ F₂)
    rw [Finset.card_univ] at this
    omega
  have hI := kappaG_le (isGExtraCut_inter_of_indistinguishable hF₁ hF₂ hne hO hind)
  have hN : (openNbr G ((F₁ \ F₂) ∪ (F₂ \ F₁))).card ≤ (F₁ ∩ F₂).card := by
    refine Finset.card_le_card fun v hv => ?_
    obtain ⟨hvD, u, hu, hadj⟩ := mem_openNbr_iff.mp hv
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hvD hu
    by_contra hvI
    rw [Finset.mem_inter] at hvI
    have hvU : v ∉ F₁ ∪ F₂ := by rw [Finset.mem_union]; tauto
    exact no_edge_of_indistinguishable hind hadj.symm hvU hu
  have hs₁ := Finset.card_sdiff_add_card_inter F₁ F₂
  have hs₂ := Finset.card_sdiff_add_card_inter F₂ F₁
  rw [Finset.inter_comm] at hs₂
  have hb₁ : (F₁ \ F₂).Nonempty → g < (F₁ \ F₂).card := fun ⟨d, hd⟩ =>
    card_sdiff_gt_of_indistinguishable hF₂ hO hind (Finset.mem_sdiff.mp hd).1
      (Finset.mem_sdiff.mp hd).2
  have hb₂ : (F₂ \ F₁).Nonempty → g < (F₂ \ F₁).card := fun ⟨d, hd⟩ =>
    card_sdiff_gt_of_indistinguishable hF₁ (by rwa [Finset.union_comm]) hind.symm
      (Finset.mem_sdiff.mp hd).1 (Finset.mem_sdiff.mp hd).2
  rcases (F₁ \ F₂).eq_empty_or_nonempty with e₁ | n₁ <;>
    rcases (F₂ \ F₁).eq_empty_or_nonempty with e₂ | n₂
  · exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp e₁)
      (Finset.sdiff_eq_empty_iff_subset.mp e₂))
  · have h3 := hb₂ n₂
    have h4 := h1 (F₂ \ F₁) (by omega)
    rw [e₁, Finset.empty_union] at hN
    omega
  · have h3 := hb₁ n₁
    have h4 := h1 (F₁ \ F₂) (by omega)
    rw [e₂, Finset.union_empty] at hN
    omega
  · have h3 := hb₁ n₁
    have h4 := hb₂ n₂
    have hdisj : Disjoint (F₁ \ F₂) (F₂ \ F₁) := disjoint_sdiff_sdiff
    have h5 := h2 ((F₁ \ F₂) ∪ (F₂ \ F₁))
      (by rw [Finset.card_union_of_disjoint hdisj]; omega)
    omega

/-- **Plateau diagnosability jump.** At `g = 2^k - 2` and large slack the exact
PMC `g`-extra conditional diagnosability of `A(n,k)` is `κ_g + g + 1`, one more
than at the other binary volumes. -/
theorem exact_diagnosability_binary_plateau_jump {n k : ℕ}
    (hk : 3 ≤ k) (hslack : (2 ^ k * k) ^ 4 ≤ n - k)
    (hV : 2 * (hamming_profile (2 ^ k) n k + 2 ^ k - 1) <
      Fintype.card (ArrVertex n k)) :
    IsExactGExtraDiagnosability (Ank n k) (2 ^ k - 2)
      (kappaG (Ank n k) (2 ^ k - 2) + (2 ^ k - 2) + 1) := by
  classical
  have h8 : 8 ≤ 2 ^ k := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hkR : k < 2 ^ k := Nat.lt_two_pow_self
  have ht : 2 ^ k ≤ 2 ^ k * k := Nat.le_mul_of_pos_right _ (by omega)
  have ht4 : 2 ^ k * k ≤ (2 ^ k * k) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hm : 2 ^ k ≤ n - k := le_trans ht (le_trans ht4 hslack)
  have h2k : k + k ≤ n := by omega
  -- the two κ values
  have hmin : ExtraConnectivity.kappa (2 ^ k - 2) n k =
      (hamming_profile (2 ^ k) n k : ℕ∞) := by
    have h := (Arrangement.ExtraConnectivity.kappa_plateau_hamming (n' := n - 1) (j := k - 2)
      (by omega) (by
        rw [show k - 2 + 1 + 1 = k by omega, show n - 1 - (k - 2 + 1) = n - k by omega]
        exact hslack)).1
    rwa [show k - 2 + 1 + 1 = k by omega, show n - 1 + 1 = n by omega] at h
  have hmin' : ExtraConnectivity.kappa (2 ^ k - 1) n k =
      (hamming_profile (2 ^ k) n k : ℕ∞) := by
    have h := (Arrangement.ExtraConnectivity.kappa_plateau_hamming (n' := n - 1) (j := k - 2)
      (by omega) (by
        rw [show k - 2 + 1 + 1 = k by omega, show n - 1 - (k - 2 + 1) = n - k by omega]
        exact hslack)).2
    rwa [show k - 2 + 1 + 1 = k by omega, show n - 1 + 1 = n by omega] at h
  -- the cube witness
  have hdk : k ≤ k := le_rfl
  have hbl : bit_length (2 ^ k - 1) = k := by
    unfold bit_length
    refine le_antisymm (Nat.size_le.mpr (by omega)) ?_
    have : k - 1 < Nat.size (2 ^ k - 1) := by
      rw [Nat.lt_size]
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ', show k - 1 + 1 = k by omega]
      omega
    omega
  have hcard : (hamming_ball_subset (2 ^ k) n k k hdk h2k).card = 2 ^ k :=
    hamming_ball_card (R := 2 ^ k) hdk h2k hbl.symm
  set H := hamming_ball_subset (2 ^ k) n k k hdk h2k with hH
  have hcut : ExtraConnectivity.IsGExtraCut (boundary H) (2 ^ k - 1) :=
    Arrangement.GeneralUpper.ball_boundary_isGExtraCut (by omega) (by omega) hdk h2k
      (by omega) le_rfl (by omega)
  have hext := hamming_ball_eval (R := 2 ^ k) hdk h2k hbl.symm
    (Arrangement.hb_cross_collisions_closed (2 ^ k) (by omega) k hbl.symm hdk h2k)
  have hbcard : (boundary H).card = hamming_profile (2 ^ k) n k := by
    rw [card_boundary]; unfold hamming_profile; exact hext
  have hcutg : ExtraConnectivity.IsGExtraCut (boundary H) (2 ^ k - 2) :=
    ⟨hcut.1, fun x hx => le_trans (by omega) (hcut.2 x hx)⟩
  have hKG : kappaG (Ank n k) (2 ^ k - 2) = hamming_profile (2 ^ k) n k := by
    rw [← hbcard]
    exact kappaG_Ank_eq_of_eq_kappa hcutg (by rw [hmin, hbcard])
  have hKG' : kappaG (Ank n k) (2 ^ k - 1) = hamming_profile (2 ^ k) n k := by
    rw [← hbcard]
    exact kappaG_Ank_eq_of_eq_kappa hcut (by rw [hmin', hbcard])
  -- arithmetic of the cube
  set e := E_seq (2 ^ k) with he
  have h2e : 2 * e = k * 2 ^ k := E_seq_pow k
  have h4e : 4 * 2 ^ k ≤ 2 * (k * 2 ^ k) := by nlinarith
  have hE1 : E_seq (2 ^ k - 1) + k = e := by
    have h : E_seq (2 ^ k - 1 + 1) = E_seq (2 ^ k - 1) + popcount (2 ^ k - 1) := rfl
    rw [show 2 ^ k - 1 + 1 = 2 ^ k by omega, popcount_two_pow_sub_one] at h
    omega
  have hC : C_constant (2 ^ k) = e :=
    Arrangement.ExtraConnectivity.C_constant_pow_two (by omega)
  have hC1 : C_constant (2 ^ k - 1) + 1 = e := by
    have h : sum_bit_length (2 ^ k - 1 + 1) =
        sum_bit_length (2 ^ k - 1) + bit_length (2 ^ k - 1) := rfl
    rw [show 2 ^ k - 1 + 1 = 2 ^ k by omega, hbl] at h
    unfold C_constant at hC ⊢
    rw [← he] at hC
    omega
  have hem : e ≤ e * (n - k) := Nat.le_mul_of_pos_right _ (by omega)
  have hH0 : hamming_profile (2 ^ k) n k = e * (n - k) - e := by
    unfold hamming_profile
    rw [hC, ← he, show 2 ^ k * k - e = e by rw [Nat.mul_comm]; omega]
  have hH1 : hamming_profile (2 ^ k - 1) n k = e * (n - k) - (e - 1) := by
    unfold hamming_profile
    rw [show C_constant (2 ^ k - 1) = e - 1 by omega,
      show (2 ^ k - 1) * k - E_seq (2 ^ k - 1) = e by
        rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm (2 ^ k)]; omega]
  have he1 : 1 ≤ e := by omega
  have hN : ∀ D : Finset (ArrVertex n k),
      (openNbr (Ank n k) D).card = external_neighbors D := fun D => by
    rw [openNbr_Ank_eq_boundary, card_boundary]
  -- every `(2^k-1)`-set exceeds the plateau value
  have h1 : ∀ D : Finset (ArrVertex n k), D.card = 2 ^ k - 2 + 1 →
      kappaG (Ank n k) (2 ^ k - 2) < (openNbr (Ank n k) D).card := by
    intro D hD
    rw [hKG, hN]
    have hD' : D.card = 2 ^ k - 1 := by omega
    have hemb : can_embed_hypercube (2 ^ k - 1) n k := by
      unfold can_embed_hypercube bit_length
      have : Nat.size (2 ^ k - 1 - 1) ≤ k := Nat.size_le.mpr (by omega)
      omega
    have hlarge : (2 ^ k - 1) * (2 ^ k - 1) - (2 ^ k - 1) < n - k + 1 := by
      have hsq : 2 ^ k * 2 ^ k ≤ (2 ^ k * k) ^ 4 := by
        calc 2 ^ k * 2 ^ k ≤ (2 ^ k * k) * (2 ^ k * k) := Nat.mul_le_mul ht ht
          _ = (2 ^ k * k) ^ 2 := by ring
          _ ≤ (2 ^ k * k) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have := Nat.mul_le_mul (Nat.sub_le (2 ^ k) 1) (Nat.sub_le (2 ^ k) 1)
      omega
    have h := Arrangement.ExtraConnectivity.eventual_hamming_exact hemb hlarge
    have h' := boundary_profile_le D hD'
    rw [h, hH1] at h'
    omega
  -- every `(2^(k+1)-2)`-set exceeds it too
  have h2 : ∀ D : Finset (ArrVertex n k), D.card = 2 * (2 ^ k - 2) + 2 →
      kappaG (Ank n k) (2 ^ k - 2) < (openNbr (Ank n k) D).card := by
    intro D hD
    rw [hKG, hN, hH0]
    set r := 2 * (2 ^ k - 2) + 2 with hr
    have hE2 : E_seq (2 ^ k - 2) + (2 * k - 1) = e := by
      have h : E_seq (2 ^ k - 2 + 1) = E_seq (2 ^ k - 2) + popcount (2 ^ k - 2) := rfl
      have hp : popcount (2 ^ k - 2) = k - 1 := by
        have h2 : 2 ^ k - 2 = 2 * (2 ^ (k - 1) - 1) := by
          have : 2 ^ k = 2 * 2 ^ (k - 1) := by
            rw [← pow_succ', show k - 1 + 1 = k by omega]
          omega
        rw [h2, popcount_even, popcount_two_pow_sub_one]
      rw [show 2 ^ k - 2 + 1 = 2 ^ k - 1 by omega, hp] at h
      omega
    have hEr : E_seq r + 2 * k + 1 = 2 * e + 2 ^ k := by
      have h := E_seq_sum_decomposition (k + 1) (2 ^ k - 2) (by simp)
      rw [show k + 1 - 1 = k by omega,
        show 2 ^ k + (2 ^ k - 2) = r by omega, ← he] at h
      omega
    have hrk : r * k + 2 * k = 4 * e := by
      have : r + 2 = 2 * 2 ^ k := by omega
      have h := congrArg (· * k) this
      simp only [Nat.add_mul] at h
      have h' : 2 * 2 ^ k * k = 2 * (k * 2 ^ k) := by ring
      omega
    have hlb := external_neighbors_lower_bound_global D (by omega : k ≤ n)
    rw [hD] at hlb
    have hbig : r * k + 2 * (r * r) ≤ n - k := by
      refine le_trans ?_ hslack
      set t := 2 ^ k * k with htdef
      have hr2 : r ≤ 2 * 2 ^ k := by omega
      have h3 : 2 * 2 ^ k ≤ t := by
        rw [htdef, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      have h4 : r ≤ t := le_trans hr2 h3
      have h5 : r * k ≤ 2 * t := by
        rw [htdef, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hr2
      have h6 : r * r ≤ t * t := Nat.mul_le_mul h4 h4
      have h7 : 24 ≤ t := Nat.mul_le_mul h8 hk
      have h8' : 4 * (t * t) ≤ t ^ 4 := by
        have : 4 ≤ t * t := le_trans (by omega : 4 ≤ t) (Nat.le_mul_self t)
        calc 4 * (t * t) ≤ t * t * (t * t) := Nat.mul_le_mul_right _ this
          _ = t ^ 4 := by ring
      have h9 : t ≤ t * t := Nat.le_mul_self t
      omega
    have hcoef : e + 1 ≤ r * k - E_seq r := by omega
    have h10 := Nat.mul_le_mul_right (n - k + 1) hcoef
    have h11 : (e + 1) * (n - k + 1) = e * (n - k) + e + (n - k) + 1 := by ring
    have h12 : r * r - r ≤ r * r := Nat.sub_le _ _
    omega
  refine ⟨tDiagnosable_kappa_add_g_add_one (by rw [hKG]; omega) h1 h2, fun hdiag => ?_⟩
  -- upper bound: the cube witnesses failure already among `(g+1)`-extra sets
  have hfar := hamming_ball_closedNbr_condition (r := 2 ^ k) (by omega) (by omega) hdk h2k
    (by omega) le_rfl hcard
  have hconn : IsConnectedSet (Ank n k) H := by
    have h := hamming_ball_connected (R := 2 ^ k) hdk h2k (by omega) le_rfl
    refine ⟨Finset.card_pos.mp (by omega), fun x hx y hy => ?_⟩
    exact diagReach_of_starReach hx (h x hx y hy)
  have hopen : (openNbr (Ank n k) H).card = kappaG (Ank n k) (2 ^ k - 1) := by
    rw [openNbr_Ank_eq_boundary, hKG', hbcard]
  refine not_tDiagnosable_kappa_add_g_succ
    (G := Ank n k) (g := 2 ^ k - 1) ⟨H, hconn, by omega, hopen, hfar⟩ ?_
  intro F₁ F₂ hne hF₁ hF₂ hc₁ hc₂
  have hw : ∀ F, IsGExtraFaultSet (Ank n k) (2 ^ k - 1) F →
      IsGExtraFaultSet (Ank n k) (2 ^ k - 2) F := fun F hF =>
    ⟨hF.1, fun v hv => lt_of_le_of_lt (by omega) (hF.2 v hv)⟩
  rw [hKG'] at hc₁ hc₂
  rw [hKG] at hdiag
  exact hdiag F₁ F₂ hne (hw _ hF₁) (hw _ hF₂) (by omega) (by omega)

/-- **Instantiated exact PMC diagnosability at `A(4,3)`:** the zero-extra
conditional diagnosability is `3`, matching `κ₀(A(4,3)) = 3`. -/
theorem exact_gExtraDiagnosability_A_4_3 :
    IsExactGExtraDiagnosability (Ank 4 3) 0 3 := by
  let v : ArrVertex 4 3 := Arrangement.A43.v43 0
  have hPS : StarCut.PartialStar v ({v} : Finset (ArrVertex 4 3)) := by
    constructor
    · simp [v]
    · intro u hu
      rw [Finset.mem_singleton] at hu
      exact Or.inl hu
  have hFcard : (StarCut.boundary ({v} : Finset (ArrVertex 4 3))).card = 3 := by
    simpa [v] using Arrangement.A43.card_boundary_singleton_v43_zero
  have hF : ExtraConnectivity.IsGExtraCut
      (StarCut.boundary ({v} : Finset (ArrVertex 4 3))) 0 :=
    ExtraConnectivity.star_boundary_isGExtraCut (by decide) (by decide) hPS 0 (by simp)
  have hk : ExtraConnectivity.kappa 0 4 3 =
      ((StarCut.boundary ({v} : Finset (ArrVertex 4 3))).card : ℕ∞) := by
    rw [Arrangement.A43.kappa_zero_A43, hFcard]
    norm_num
  have hKG : Arrangement.Diagnosability.kappaG (Ank 4 3) 0 =
      (StarCut.boundary ({v} : Finset (ArrVertex 4 3))).card :=
    Arrangement.Diagnosability.kappaG_Ank_eq_of_eq_kappa hF hk
  have hopen : (Arrangement.Diagnosability.openNbr (Ank 4 3) {v}).card =
      Arrangement.Diagnosability.kappaG (Ank 4 3) 0 := by
    rw [Arrangement.Diagnosability.openNbr_Ank_eq_boundary, hKG]
  have hcardV : Fintype.card (ArrVertex 4 3) = 24 := by
    rw [card_arrVertex_eq]
    norm_num [Nat.descFactorial]
  have hV : 2 * (Arrangement.Diagnosability.kappaG (Ank 4 3) 0 + 0) <
      Fintype.card (ArrVertex 4 3) := by
    rw [hKG, hFcard, hcardV]
    norm_num
  have hExact := Arrangement.Diagnosability.exact_diagnosability_partialStar
    (by decide) (by decide) hPS (by simp) hopen hV
  simpa [hKG, hFcard] using hExact

end Arrangement.DiagnosabilityInstances
