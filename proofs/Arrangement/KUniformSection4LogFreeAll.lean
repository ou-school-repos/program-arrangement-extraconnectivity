import Arrangement.KUniformSection4Assembly
import Arrangement.KUniformTree
import Arrangement.RigidCollisionTight

/-!
# Theorem `thm:logfree-all`

For every `K ≥ 1`, every finite `S ⊆ A(n,K)` with ordinary deficit
`Δ(S) ≥ 1`, we prove
`X(S) ≤ |S| (11000 log₂ Δ(S) + 17000) + 4224 Δ(S)²`.

The proof is the ordinary-deficit tree argument: leaves are zero-deficit
sets, dominated sets, and dimensions `K ≤ 2`; inner nodes are sliced along a
coordinate with `y_q ≥ |T|/8`.  Proposition 10 supplies the boundary estimate
above `2^K`, and the scaled Proposition 5 supplies it at or below `2^K`.
-/

namespace Arrangement

open Finset Classical
open NumTree

noncomputable section

/-! ## Zero-deficit and small-dimension leaves -/

lemma deltaDef_eq_zero_of_card_le_one {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n K)) (hcard : S.card ≤ 1) :
    deltaDef S = 0 := by
  by_cases h0 : S.card = 0
  · have hS : S = ∅ := Finset.card_eq_zero.mp h0
    subst S
    have hU : sum_unique_roots (∅ : Finset (ArrVertex n K)) = 0 := by
      rw [sum_unique_roots_eq_sum]
      simp [unique_roots]
    simp [deltaDef, hU, sigma_zero K]
  · have h1 : S.card = 1 := by omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    have hU : sum_unique_roots {v} = K := by
      rw [sum_unique_roots_eq_sum]
      calc ∑ p : Fin K, unique_roots p {v} = ∑ _p : Fin K, 1 := by
            apply Finset.sum_congr rfl
            intro p _
            simp [unique_roots]
        _ = K := by simp
    have hsig : sigma K 1 = K := by
      simpa using sigma_one (show 0 < K by omega)
    simp [deltaDef, hU, hsig]

lemma sum_unique_roots_dim_one {n : ℕ} (S : Finset (ArrVertex n 1))
    (hne : S.Nonempty) : sum_unique_roots S = 1 := by
  rw [sum_unique_roots_eq_sum, Fin.sum_univ_one]
  unfold unique_roots
  have hconst : ∀ v w : ArrVertex n 1, drop_pos v 0 = drop_pos w 0 := by
    intro v w
    funext x
    have hx0 : x.1 = 0 := Fin.ext (by have := x.1.isLt; omega)
    exact absurd hx0 x.2
  obtain ⟨v, hv⟩ := hne
  have himg : S.image (fun w => drop_pos w 0) = {drop_pos v 0} := by
    apply Finset.ext
    intro r
    rw [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨w, hw, hwr⟩
      rw [← hwr, hconst w v]
    · intro hr
      subst hr
      exact ⟨v, hv, rfl⟩
  rw [himg, Finset.card_singleton]

lemma deltaDef_eq_zero_of_dim_one {n : ℕ} (S : Finset (ArrVertex n 1)) :
    deltaDef S = 0 := by
  unfold deltaDef
  by_cases hR0 : S.card = 0
  · have hS : S = ∅ := Finset.card_eq_zero.mp hR0
    subst S
    have hU : sum_unique_roots (∅ : Finset (ArrVertex n 1)) = 0 := by
      rw [sum_unique_roots_eq_sum]; simp [unique_roots]
    simp [hU, sigma_zero]
  · have hRpos : 0 < S.card := by omega
    have hne : S.Nonempty := Finset.card_pos.mp hRpos
    have hU : sum_unique_roots S = 1 := sum_unique_roots_dim_one S hne
    have hsig : sigma 1 S.card = if S.card = 0 then 0 else 1 := sigma_one_dim S.card
    rw [hU, hsig, ite_eq_right hR0]

/-- Dominated leaves with ordinary deficit: `X(S) ≤ |S| + 4224 Δ(S)²`. -/
lemma dominated_delta_leaf_bound {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n K))
    (hcard2 : 2 ≤ S.card)
    (hdom : ∀ q : Fin K, ∃ s : Fin n,
      8 * (S.filter (fun v => ¬ v.1 q = s)).card < S.card) :
    (cross_collisions S : ℝ) ≤
      (S.card : ℝ) + 4224 * (deltaDef S : ℝ) ^ 2 := by
  classical
  have hXsqN : cross_collisions S ≤ S.card ^ 2 := by
    have h := cross_collision_bound_factor_one S
    calc
      cross_collisions S ≤ S.card * S.card - S.card := h
      _ ≤ S.card * S.card := Nat.sub_le _ _
      _ = S.card ^ 2 := by ring
  have hXsq : (cross_collisions S : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    exact_mod_cast hXsqN
  have hRnonneg : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
  by_cases hRpow : 2 ^ K ≤ S.card
  · have hdel := dominated_delta_lower (n := n) (K := K) hK S hdom hRpow
    have hRleD : S.card ≤ 8 * deltaDef S := by
      have hfac : 1 ≤ K := hK
      have hRleKR : S.card ≤ K * S.card := by
        simpa using Nat.mul_le_mul_right S.card hfac
      exact hRleKR.trans hdel
    have hRleDR : (S.card : ℝ) ≤ 8 * (deltaDef S : ℝ) := by exact_mod_cast hRleD
    have hRRle : (S.card : ℝ) ^ 2 ≤ 64 * (deltaDef S : ℝ) ^ 2 := by
      have hsq := mul_le_mul hRleDR hRleDR hRnonneg (by positivity)
      nlinarith [hsq]
    have hDnonneg : (0 : ℝ) ≤ (deltaDef S : ℝ) := by positivity
    nlinarith [hXsq, hRRle, hRnonneg, hDnonneg]
  · have hRlt : S.card < 2 ^ K := by omega
    have hband : S.card ≤ 3 * 2 ^ (K - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      have hm : 0 ≤ 2 ^ m := Nat.zero_le _
      simp only [Nat.add_sub_cancel]
      omega
    have hEq := delta_eq_starDefect_of_ternary hK S (by omega : 1 ≤ S.card) hband
    have hstar := dominated_starDefect_lower S hcard2 hdom
    have hDge : (29 : ℝ) / 100 * (S.card : ℝ) ≤
        (deltaDef S : ℝ) := by
      dsimp [deltaDef]
      rw [hEq]
      exact hstar
    have hDnonneg : (0 : ℝ) ≤ (deltaDef S : ℝ) := by positivity
    have hsq := mul_le_mul hDge hDge (by positivity : (0 : ℝ) ≤ (29 : ℝ) / 100 * (S.card : ℝ))
      hDnonneg
    have h12 : (cross_collisions S : ℝ) ≤ 12 * (deltaDef S : ℝ) ^ 2 := by
      nlinarith [hXsq, hsq, hRnonneg]
    nlinarith [h12, hDnonneg]

/-- Small dimensions `K ≤ 2` with `Δ ≥ 1`: `X(S) ≤ |S| + 2 Δ(S)²`. -/
lemma deltaDef_small_dim_bound {n K : ℕ} (hK : 1 ≤ K) (hK2 : K ≤ 2)
    (S : Finset (ArrVertex n K)) (hΔ : 1 ≤ deltaDef S) :
    cross_collisions S ≤ S.card + 2 * (deltaDef S) ^ 2 := by
  have hcases : K = 1 ∨ K = 2 := by omega
  rcases hcases with rfl | rfl
  · have h0 := deltaDef_eq_zero_of_dim_one S
    omega
  · classical
    set R := S.card with hRdef
    set σ := sigma 2 R with hσdef
    set D := deltaDef S with hDdef
    have hR1 : 1 ≤ R := by
      by_contra h
      have h0 : R = 0 := by omega
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (by simpa [R] using h0)
      have hD0 : D = 0 := by
        dsimp [D, deltaDef]
        rw [hS0]
        simp [sum_unique_roots_eq_sum, unique_roots, sigma_zero]
      omega
    have hsig_le : σ ≤ sum_unique_roots S := by
      dsimp [σ, R]
      exact sigma_le_sum_unique_roots S
    have hUeq : sum_unique_roots S = σ + D := by
      dsimp [σ, R, D, deltaDef] at hsig_le ⊢
      omega
    have hXenv := four_mul_collisions_add_card_le_sq_roots_k2 S
    have hUle : sum_unique_roots S ≤ R * 2 := by
      simpa [R] using sum_unique_roots_le_card_mul S
    have hsig_bound : (σ : ℝ) ≤ 2 * Real.sqrt (R : ℝ) + 1 := by
      have hRreal : (0 : ℝ) ≤ (R : ℝ) := by positivity
      by_cases h0 : σ = 0
      · rw [h0]
        have hsqrt0 : (0 : ℝ) ≤ Real.sqrt (R : ℝ) := Real.sqrt_nonneg _
        norm_num
        linarith
      · have hσpos : 1 ≤ σ := by omega
        have hlt := sigma2_prev_sq_lt R hR1
        have hltR : (((σ - 1) * (σ - 1) : ℕ) : ℝ) < 4 * (R : ℝ) := by
          exact_mod_cast hlt
        have hsubcast : ((σ - 1 : ℕ) : ℝ) = (σ : ℝ) - 1 := by
          rw [Nat.cast_sub hσpos, Nat.cast_one]
        have hlt' : ((σ - 1 : ℕ) : ℝ) * ((σ - 1 : ℕ) : ℝ) < 4 * (R : ℝ) := by
          have h := hltR
          push_cast at h
          exact h
        rw [hsubcast] at hlt'
        have hsqσ : ((σ : ℝ) - 1) ^ 2 < 4 * (R : ℝ) := by
          nlinarith [hlt']
        have hs : (2 * Real.sqrt (R : ℝ)) ^ 2 = 4 * (R : ℝ) := by
          rw [mul_pow, Real.sq_sqrt hRreal]
          norm_num
        have hx0 : (0 : ℝ) ≤ (σ : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσpos
          linarith
        have hylt : (σ : ℝ) - 1 < 2 * Real.sqrt (R : ℝ) := by
          by_contra hle
          have hxy : 2 * Real.sqrt (R : ℝ) ≤ (σ : ℝ) - 1 := le_of_not_gt hle
          have hy0 : (0 : ℝ) ≤ 2 * Real.sqrt (R : ℝ) := by positivity
          have hdiff : 0 ≤ ((σ : ℝ) - 1) - 2 * Real.sqrt (R : ℝ) := by linarith
          have hsum : 0 ≤ ((σ : ℝ) - 1) + 2 * Real.sqrt (R : ℝ) := by linarith
          have hsq_le : (2 * Real.sqrt (R : ℝ)) ^ 2 ≤ ((σ : ℝ) - 1) ^ 2 := by
            nlinarith [mul_nonneg hdiff hsum]
          linarith [hsqσ, hs, hsq_le]
        linarith [hylt]
    have hXenvR : 4 * (cross_collisions S : ℝ) + 4 * (R : ℝ) ≤
        (sum_unique_roots S : ℝ) * (sum_unique_roots S : ℝ) := by
      have hcast : ((4 * cross_collisions S + 4 * S.card : ℕ) : ℝ) ≤
          ((sum_unique_roots S * sum_unique_roots S : ℕ) : ℝ) := by
        exact_mod_cast hXenv
      push_cast at hcast
      simpa [R] using hcast
    have hUreal : (sum_unique_roots S : ℝ) = (σ : ℝ) + (D : ℝ) := by
      exact_mod_cast hUeq
    have hDposR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hΔ
    have hxnonneg : (0 : ℝ) ≤ Real.sqrt (R : ℝ) := Real.sqrt_nonneg _
    have hx2 : (Real.sqrt (R : ℝ)) ^ 2 = (R : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hU_sq_le : (sum_unique_roots S : ℝ) * (sum_unique_roots S : ℝ) ≤
        8 * (R : ℝ) + 8 * (D : ℝ) ^ 2 := by
      have hU_bound : (sum_unique_roots S : ℝ) ≤
          2 * Real.sqrt (R : ℝ) + 2 * (D : ℝ) := by
        linarith [hUreal, hsig_bound, hDposR]
      have hU_nonneg : (0 : ℝ) ≤ (sum_unique_roots S : ℝ) := by positivity
      have hrhs_nonneg : (0 : ℝ) ≤ 2 * Real.sqrt (R : ℝ) + 2 * (D : ℝ) := by positivity
      have hsqle := mul_le_mul hU_bound hU_bound hU_nonneg hrhs_nonneg
      have hsqdiff : (0 : ℝ) ≤ (Real.sqrt (R : ℝ) - (D : ℝ)) ^ 2 := sq_nonneg _
      nlinarith [hsqle, hsqdiff, hx2]
    have hXreal : (cross_collisions S : ℝ) ≤ (R : ℝ) + 2 * (D : ℝ) ^ 2 := by
      nlinarith [hXenvR, hU_sq_le]
    rw [hRdef, hDdef] at hXreal
    have hgoal : (cross_collisions S : ℝ) ≤
        ((S.card + 2 * (deltaDef S) ^ 2 : ℕ) : ℝ) := by
      push_cast
      exact hXreal
    exact_mod_cast hgoal

/-! ## Local boundary estimate for tree nodes -/

lemma sliceBoundary_local_bound {n K : ℕ} (hK : 2 ≤ K)
    (S : Finset (ArrVertex n (K + 1))) (hS : 1 ≤ S.card)
    (_hDelta : 1 ≤ deltaDef S)
    (hy : S.card ≤ 8 * (S.card - maxSliceSize S)) :
    ((∑ s : Fin n,
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card : ℕ) : ℝ) ≤
      2115 * (S.card : ℝ) +
        4224 * ((deltaDef S : ℝ) ^ 2 -
          ∑ s : Fin n, (deltaDef (sliceAt S s) : ℝ) ^ 2) := by
  classical
  by_cases hhigh : 2 ^ (K + 1) < S.card
  · exact large_slice_bound hK S hhigh hy
  · have hlow : S.card ≤ 2 ^ (K + 1) := by omega
    have hband : S.card ≤ 3 * 2 ^ ((K + 1) - 1) := by
      have hsub : (K + 1) - 1 = K := by omega
      rw [hsub]
      have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
      have hKpow : 0 ≤ 2 ^ K := Nat.zero_le _
      omega
    have hEq := delta_eq_starDefect_of_ternary (by omega : 1 ≤ K + 1) S hS hband
    have hDeltaStar : deltaDef S = starDefect S := by
      unfold deltaDef
      exact hEq
    have h5 := sliceBoundary_sum_le_scaled S hS
    have hLscaled : ((∑ s : Fin n,
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card : ℕ) : ℝ) ≤
        (23 / 5 : ℝ) * (S.card : ℝ) +
          9 * (starDeltaLast S : ℝ) * (starDefect S : ℝ) := by
      have hcast : (5 : ℝ) * ((∑ s : Fin n,
          (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card : ℕ) : ℝ) ≤
          (23 : ℝ) * (S.card : ℝ) +
            45 * (starDeltaLast S : ℝ) * (starDefect S : ℝ) := by
        exact_mod_cast h5
      linarith
    have hdecNat : starDefect S =
        starDeltaLast S + ∑ s : Fin n, starDefect (sliceAt S s) :=
      starDefect_last_decomposition S
    have hdecR : (starDefect S : ℝ) =
        (starDeltaLast S : ℝ) +
          ∑ s : Fin n, (starDefect (sliceAt S s) : ℝ) := by
      have h := congrArg (fun z : ℕ => (z : ℝ)) hdecNat
      push_cast at h
      exact h
    have hDeltaSliceLe : ∀ s : Fin n,
        (deltaDef (sliceAt S s) : ℝ) ≤
          (starDefect (sliceAt S s) : ℝ) := by
      intro s
      have h := delta_le_starDefect (sliceAt S s)
      exact_mod_cast h
    have hStarSliceLe : ∀ s : Fin n,
        (starDefect (sliceAt S s) : ℝ) ≤ (starDefect S : ℝ) := by
      intro s
      have h := starDefect_slice_le S s
      exact_mod_cast h
    have hterm_sq : ∀ s : Fin n,
        (deltaDef (sliceAt S s) : ℝ) ^ 2 ≤
          (starDefect S : ℝ) * (starDefect (sliceAt S s) : ℝ) := by
      intro s
      have ha_le_s := hDeltaSliceLe s
      have hs_le_E := hStarSliceLe s
      have ha_le_E : (deltaDef (sliceAt S s) : ℝ) ≤ (starDefect S : ℝ) :=
        ha_le_s.trans hs_le_E
      have ha_nonneg : (0 : ℝ) ≤ (deltaDef (sliceAt S s) : ℝ) := by positivity
      have hE_nonneg : (0 : ℝ) ≤ (starDefect S : ℝ) := by positivity
      calc (deltaDef (sliceAt S s) : ℝ) ^ 2
          = (deltaDef (sliceAt S s) : ℝ) * (deltaDef (sliceAt S s) : ℝ) := by ring
        _ ≤ (starDefect S : ℝ) * (deltaDef (sliceAt S s) : ℝ) :=
            mul_le_mul_of_nonneg_right ha_le_E ha_nonneg
        _ ≤ (starDefect S : ℝ) * (starDefect (sliceAt S s) : ℝ) :=
            mul_le_mul_of_nonneg_left ha_le_s hE_nonneg
    have hsumSq_le_prod :
        (∑ s : Fin n, (deltaDef (sliceAt S s) : ℝ) ^ 2) ≤
          (starDefect S : ℝ) ^ 2 -
            (starDefect S : ℝ) * (starDeltaLast S : ℝ) := by
      have hsum : (∑ s : Fin n, (deltaDef (sliceAt S s) : ℝ) ^ 2) ≤
          ∑ s : Fin n, (starDefect S : ℝ) * (starDefect (sliceAt S s) : ℝ) :=
        Finset.sum_le_sum (fun s _ => hterm_sq s)
      have hrhs : (∑ s : Fin n,
            (starDefect S : ℝ) * (starDefect (sliceAt S s) : ℝ)) =
          (starDefect S : ℝ) *
            (∑ s : Fin n, (starDefect (sliceAt S s) : ℝ)) := by
        rw [Finset.mul_sum]
      have hsumE : (∑ s : Fin n, (starDefect (sliceAt S s) : ℝ)) =
          (starDefect S : ℝ) - (starDeltaLast S : ℝ) := by
        linarith [hdecR]
      have hE_nonneg : (0 : ℝ) ≤ (starDefect S : ℝ) := by positivity
      have hmul : (starDefect S : ℝ) *
          (∑ s : Fin n, (starDefect (sliceAt S s) : ℝ)) =
          (starDefect S : ℝ) * (starDefect S : ℝ) -
            (starDefect S : ℝ) * (starDeltaLast S : ℝ) := by
        rw [hsumE]; ring
      calc
        (∑ s : Fin n, (deltaDef (sliceAt S s) : ℝ) ^ 2)
            ≤ ∑ s : Fin n, (starDefect S : ℝ) *
                (starDefect (sliceAt S s) : ℝ) := hsum
        _ = (starDefect S : ℝ) *
              (∑ s : Fin n, (starDefect (sliceAt S s) : ℝ)) := hrhs
        _ = (starDefect S : ℝ) ^ 2 -
              (starDefect S : ℝ) * (starDeltaLast S : ℝ) := by
                convert hmul using 1; ring
    have hprod : (starDeltaLast S : ℝ) * (starDefect S : ℝ) ≤
        (deltaDef S : ℝ) ^ 2 -
          ∑ s : Fin n, (deltaDef (sliceAt S s) : ℝ) ^ 2 := by
      have hEeq : (deltaDef S : ℝ) = (starDefect S : ℝ) := by
        exact_mod_cast hDeltaStar
      have hsqE : (deltaDef S : ℝ) ^ 2 = (starDefect S : ℝ) ^ 2 := by
        rw [hEeq]
      have hcomm : (starDeltaLast S : ℝ) * (starDefect S : ℝ) =
          (starDefect S : ℝ) * (starDeltaLast S : ℝ) := by ring
      rw [hsqE]
      nlinarith [hsumSq_le_prod, hcomm]
    have hLbound : ((∑ s : Fin n,
        (sliceBoundary s (sliceAt S s) ∩ projectionPool S).card : ℕ) : ℝ) ≤
        2115 * (S.card : ℝ) +
          4224 * ((deltaDef S : ℝ) ^ 2 -
            ∑ s : Fin n, (deltaDef (sliceAt S s) : ℝ) ^ 2) := by
      have hRnonneg : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
      have hprod_nonneg : (0 : ℝ) ≤
          (deltaDef S : ℝ) ^ 2 -
            ∑ s : Fin n, (deltaDef (sliceAt S s) : ℝ) ^ 2 := by
        have hnonneg : (0 : ℝ) ≤ (starDeltaLast S : ℝ) := by positivity
        have hE_nonneg : (0 : ℝ) ≤ (starDefect S : ℝ) := by positivity
        have h := mul_nonneg hnonneg hE_nonneg
        linarith [hprod, h]
      have h9 : 9 * (starDeltaLast S : ℝ) * (starDefect S : ℝ) ≤
          4224 * ((deltaDef S : ℝ) ^ 2 -
            ∑ s : Fin n, (deltaDef (sliceAt S s) : ℝ) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 9)
        nlinarith [hmul, hprod_nonneg]
      have h23 : (23 / 5 : ℝ) * (S.card : ℝ) ≤ 2115 * (S.card : ℝ) := by
        nlinarith [hRnonneg]
      linarith [hLscaled, h9, h23]
    exact hLbound

/-! ## Tree cost with the log-free-all constants -/

def logLinCost : NumTree → ℝ
| leafZero s => (s : ℝ)
| leafPos s _ => (s : ℝ)
| node s _ _ ch => (2115 : ℝ) * (s : ℝ) + (ch.map logLinCost).sum
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have hmem := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  omega

def logLeafSize : NumTree → ℕ
| leafZero s => s
| leafPos s _ => s
| node _ _ _ ch => (ch.map logLeafSize).sum
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have hmem := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  omega

lemma logLeafSize_le_size : (t : NumTree) → t.Good → logLeafSize t ≤ t.size
| leafZero sz, _ => by simp [logLeafSize, size]
| leafPos sz e, _ => by simp [logLeafSize, size]
| node sz e delta ch, hgood => by
    simp only [Good] at hgood
    obtain ⟨he, hsz, hdelta, hgoodch, hratio⟩ := hgood
    have hchildren : (ch.map logLeafSize).sum ≤ (ch.map size).sum := by
      apply list_sum_le_sum_map_nat
      intro t ht
      exact logLeafSize_le_size t (hgoodch t ht)
    simp only [logLeafSize, size]
    omega
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have hmem := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  omega

lemma logLinCost_eq : (t : NumTree) →
    logLinCost t = (2115 : ℝ) * (innerSize t : ℝ) + (logLeafSize t : ℝ)
| leafZero sz => by simp [logLinCost, innerSize, logLeafSize]
| leafPos sz e => by simp [logLinCost, innerSize, logLeafSize]
| node sz e delta ch => by
    have hpoint : ∀ t ∈ ch,
        logLinCost t = (2115 : ℝ) * (innerSize t : ℝ) +
          (logLeafSize t : ℝ) := by
      intro t ht
      exact logLinCost_eq t
    have hlist : ∀ l : List NumTree,
        (∀ t ∈ l, logLinCost t = (2115 : ℝ) * (innerSize t : ℝ) +
          (logLeafSize t : ℝ)) →
        (l.map logLinCost).sum =
          (2115 : ℝ) * ((l.map innerSize).sum : ℝ) +
            ((l.map logLeafSize).sum : ℝ) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ihl =>
          have ha := hl a (by simp)
          have ht : ∀ x ∈ t, logLinCost x = (2115 : ℝ) * (innerSize x : ℝ) +
              (logLeafSize x : ℝ) := fun x hx => hl x (by simp [hx])
          have ihlist := ihl ht
          simp only [List.map_cons, List.sum_cons, ha, ihlist]
          push_cast
          ring
    have hchildren := hlist ch hpoint
    simp only [logLinCost, innerSize, logLeafSize] at *
    rw [hchildren]
    push_cast
    ring
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have hmem := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  omega

lemma logLinCost_le {t : NumTree} (hgood : t.Good) (hE : 1 ≤ t.E) :
    logLinCost t ≤
      (t.size : ℝ) * (11000 * Real.logb 2 ((t.E : ℝ)) + 17000) := by
  have hlin := logLinCost_eq t
  have hinner := innerSize_le_size_mul_log hgood hE
  have hleaf := logLeafSize_le_size t hgood
  have hsize0 : (0 : ℝ) ≤ (t.size : ℝ) := by positivity
  have hE1R : (1 : ℝ) ≤ (t.E : ℝ) := by exact_mod_cast hE
  have hlog0 : 0 ≤ Real.logb 2 ((t.E : ℝ)) :=
    Real.logb_nonneg (by norm_num) hE1R
  have hleafR : (logLeafSize t : ℝ) ≤ (t.size : ℝ) := by exact_mod_cast hleaf
  have hmulInner : (2115 : ℝ) * (innerSize t : ℝ) ≤
      (2115 : ℝ) * ((t.size : ℝ) *
        ((26 / 5 : ℝ) * Real.logb 2 ((t.E : ℝ)) + 8)) := by
    apply mul_le_mul_of_nonneg_left hinner
    norm_num
  have hcomb : logLinCost t ≤
      (2115 : ℝ) * ((t.size : ℝ) *
        ((26 / 5 : ℝ) * Real.logb 2 ((t.E : ℝ)) + 8)) + (t.size : ℝ) := by
    rw [hlin]
    linarith
  have hcoef : (2115 : ℝ) * ((26 / 5 : ℝ) * Real.logb 2 ((t.E : ℝ)) + 8) + 1 ≤
      11000 * Real.logb 2 ((t.E : ℝ)) + 17000 := by
    nlinarith [hlog0]
  calc logLinCost t
      ≤ (2115 : ℝ) * ((t.size : ℝ) *
          ((26 / 5 : ℝ) * Real.logb 2 ((t.E : ℝ)) + 8)) + (t.size : ℝ) := hcomb
    _ = (t.size : ℝ) * ((2115 : ℝ) *
          ((26 / 5 : ℝ) * Real.logb 2 ((t.E : ℝ)) + 8) + 1) := by ring
    _ ≤ (t.size : ℝ) * (11000 * Real.logb 2 ((t.E : ℝ)) + 17000) :=
        mul_le_mul_of_nonneg_left hcoef hsize0

lemma deltaDef_zero_cross_collisions_le_card {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n K)) (hΔ0 : deltaDef S = 0) :
    cross_collisions S ≤ S.card := by
  by_cases hR : S.card ≤ 1
  · have hX0 := cross_collisions_eq_zero_of_card_le_one hR
    rw [hX0]
    exact Nat.zero_le _
  · have hR1 : 1 ≤ S.card := by omega
    have hU : sum_unique_roots S = sigma K S.card := by
      unfold deltaDef at hΔ0
      have hle := sigma_le_sum_unique_roots S
      omega
    have htau := rigid_cross_collisions_le_tau K hK S hU
    have hlt : tau K S.card < S.card := tau_lt K S.card hR1
    exact le_of_lt (lt_of_le_of_lt htau hlt)

lemma deltaDef_restrictFinset {m k : ℕ} (s : Fin (m + 1))
    (Q : Finset (ArrVertex (m + 1) k)) (hQ : ∀ q ∈ Q, Avoids s q) :
    deltaDef (restrictFinset s Q hQ) = deltaDef Q := by
  unfold deltaDef
  rw [card_restrictFinset, mdc_sum_unique_roots_restrictFinset]

/-- Ordinary-deficit tree existence with the `logfree-all` cost. -/
theorem exists_deltaTree_aux :
    ∀ (R : ℕ), ∀ {n K : ℕ} (S : Finset (ArrVertex n K)),
      1 ≤ K → S.card = R →
      ∃ t : NumTree, t.Good ∧ t.size = S.card ∧ t.E = deltaDef S ∧
        (cross_collisions S : ℝ) ≤
          logLinCost t + 4224 * (deltaDef S : ℝ) ^ 2 := by
  intro R
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    intro n K S hK hScard
    by_cases hΔ0 : deltaDef S = 0
    · refine ⟨NumTree.leafZero S.card, by simp [NumTree.Good], rfl, ?_, ?_⟩
      · simp [NumTree.E, hΔ0]
      · have hX := deltaDef_zero_cross_collisions_le_card hK S hΔ0
        have hXr : (cross_collisions S : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast hX
        simpa [logLinCost, hΔ0] using hXr
    · have hΔpos : 1 ≤ deltaDef S := by omega
      have hcard2 : 2 ≤ S.card := by
        by_contra hlt
        have hle : S.card ≤ 1 := by omega
        exact hΔ0 (deltaDef_eq_zero_of_card_le_one hK S hle)
      by_cases hK2 : K ≤ 2
      · refine ⟨NumTree.leafPos S.card (deltaDef S),
          by simp [NumTree.Good], rfl, rfl, ?_⟩
        have hsmall := deltaDef_small_dim_bound hK hK2 S hΔpos
        have hsmallR : (cross_collisions S : ℝ) ≤
            (S.card : ℝ) + 2 * (deltaDef S : ℝ) ^ 2 := by
          have hcast : (cross_collisions S : ℝ) ≤
              ((S.card + 2 * (deltaDef S) ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast hsmall
          push_cast at hcast
          exact hcast
        simp only [logLinCost]
        have hDnonneg : (0 : ℝ) ≤ (deltaDef S : ℝ) := by positivity
        nlinarith [hsmallR, sq_nonneg (deltaDef S : ℝ), hDnonneg]
      · by_cases hdom : ∀ q : Fin K, ∃ s : Fin n,
            8 * (S.filter (fun v => ¬ v.1 q = s)).card < S.card
        · refine ⟨NumTree.leafPos S.card (deltaDef S),
            by simp [NumTree.Good], rfl, rfl, ?_⟩
          have hleaf := dominated_delta_leaf_bound hK S hcard2 hdom
          simp only [logLinCost]
          have hDnonneg : (0 : ℝ) ≤ (deltaDef S : ℝ) := by positivity
          nlinarith [hleaf, sq_nonneg (deltaDef S : ℝ), hDnonneg]
        · push Not at hdom
          obtain ⟨q, hq⟩ := hdom
          have hq' : ∀ s : Fin n, S.card ≤
              8 * (S.filter (fun v => ¬ v.1 q = s)).card := by
            intro s
            have hs := hq s
            simpa [Ne] using hs
          obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
          subst K
          have hK'2 : 2 ≤ K' := by omega
          let S' : Finset (ArrVertex n (K' + 1)) := rotToLast q S
          have hS'_card : S'.card = S.card := by
            dsimp [S']
            simp [rotToLast]
          have hDeltaS' : deltaDef S' = deltaDef S := by
            dsimp [S']
            exact deltaDef_rotToLast q S
          have hXrot : cross_collisions S' = cross_collisions S := by
            dsimp [S']
            exact cross_collisions_rotToLast q S
          have hn_pos : 0 < n := by
            by_contra hn
            have hn0 : n = 0 := by omega
            subst n
            have hSempty : S = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro v hv
              exact Fin.elim0 (v.1 (Fin.last K'))
            have : S.card = 0 := by rw [hSempty]; simp
            omega
          have hMrot : 8 * maxSliceSize S' ≤ 7 * S.card := by
            dsimp [S']
            exact maxSliceSize_rotToLast_of_not_dominated S q hn_pos hq'
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have hR2 : 2 ≤ R := by omega
          have hS'_cardm : S'.card = R := by rw [hS'_card, hScard]
          have hMrot' : 8 * maxSliceSize S' ≤ 7 * S'.card := by
            rw [hS'_card]
            exact hMrot
          have hS'pos : 1 ≤ S'.card := by rw [hS'_cardm]; omega
          have hneS' : S'.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨v0, hv0⟩ := hneS'
          have hKm : K' ≤ m := by
            have hc := Fintype.card_le_of_injective v0.1 v0.2
            simpa using hc
          let Q : Fin (m + 1) → Finset (ArrVertex m K') := fun s =>
            restrictFinset s (sliceAt S' s) (fun _ hx => sliceAt_avoids S' s hx)
          have hQcard : ∀ s : Fin (m + 1),
              (Q s).card = (sliceAt S' s).card := fun s =>
            card_restrictFinset s (sliceAt S' s)
              (fun _ hx => sliceAt_avoids S' s hx)
          have hQdelta : ∀ s : Fin (m + 1),
              deltaDef (Q s) = deltaDef (sliceAt S' s) := fun s =>
            deltaDef_restrictFinset s (sliceAt S' s)
              (fun _ hx => sliceAt_avoids S' s hx)
          have hQcross : ∀ s : Fin (m + 1),
              cross_collisions (Q s) = cross_collisions (sliceAt S' s) := fun s =>
            cross_collisions_restrictFinset s (sliceAt S' s)
              (fun _ hx => sliceAt_avoids S' s hx) hKm
          have hslice_lt : ∀ s : Fin (m + 1),
              (sliceAt S' s).card < R := by
            intro s
            have hle := slice_card_le_max S' s
            have h8 : 8 * (sliceAt S' s).card ≤ 7 * R := by
              calc 8 * (sliceAt S' s).card
                  ≤ 8 * maxSliceSize S' := Nat.mul_le_mul_left 8 hle
                _ ≤ 7 * S'.card := hMrot'
                _ = 7 * R := by rw [hS'_cardm]
            omega
          have hQlt : ∀ s : Fin (m + 1), (Q s).card < R := by
            intro s
            rw [hQcard s]
            exact hslice_lt s
          have hchildEx : ∀ s : Fin (m + 1), ∃ t : NumTree,
              t.Good ∧ t.size = (Q s).card ∧
                t.E = deltaDef (Q s) ∧
                (cross_collisions (Q s) : ℝ) ≤
                  logLinCost t + 4224 * (deltaDef (Q s) : ℝ) ^ 2 := by
            intro s
            exact ih (Q s).card (hQlt s) (Q s) (by omega : 1 ≤ K') rfl
          let childFn : Fin (m + 1) → NumTree := fun s =>
            Classical.choose (hchildEx s)
          have hchildSpec : ∀ s : Fin (m + 1),
              (childFn s).Good ∧ (childFn s).size = (Q s).card ∧
                (childFn s).E = deltaDef (Q s) ∧
                (cross_collisions (Q s) : ℝ) ≤
                  logLinCost (childFn s) +
                    4224 * (deltaDef (Q s) : ℝ) ^ 2 := fun s =>
            Classical.choose_spec (hchildEx s)
          let children : List NumTree := List.ofFn childFn
          let delta : ℕ := deltaLast S'
          let root : NumTree := NumTree.node S.card (deltaDef S) delta children
          have hchildren_good : ∀ t ∈ children, t.Good := by
            intro t ht
            obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ht
            exact (hchildSpec s).1
          have hchildren_size_sum : (children.map NumTree.size).sum = S.card := by
            dsimp [children]
            rw [list_sum_map_ofFn]
            calc ∑ s : Fin (m + 1), NumTree.size (childFn s)
                = ∑ s : Fin (m + 1), (Q s).card := by
                    apply Finset.sum_congr rfl
                    intro s _
                    exact (hchildSpec s).2.1
              _ = ∑ s : Fin (m + 1), (sliceAt S' s).card := by
                    apply Finset.sum_congr rfl
                    intro s _
                    exact hQcard s
              _ = S'.card := sum_card_sliceAt S'
              _ = S.card := hS'_card
          have hchildren_E_sum : (children.map NumTree.E).sum =
              ∑ s : Fin (m + 1), deltaDef (Q s) := by
            dsimp [children]
            rw [list_sum_map_ofFn]
            apply Finset.sum_congr rfl
            intro s _
            exact (hchildSpec s).2.2.1
          have hchildren_ratio : ∀ t ∈ children, 8 * t.size ≤ 7 * S.card := by
            intro t ht
            obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ht
            have hs := (hchildSpec s).2.1
            have hle := slice_card_le_max S' s
            have h1 : 8 * (childFn s).size ≤ 7 * R := by
              rw [hs, hQcard s]
              calc 8 * (sliceAt S' s).card
                  ≤ 8 * maxSliceSize S' := Nat.mul_le_mul_left 8 hle
                _ ≤ 7 * S'.card := hMrot'
                _ = 7 * R := by rw [hS'_cardm]
            rw [hScard]
            exact h1
          have hroot_good : root.Good := by
            dsimp [root]
            simp only [NumTree.Good]
            refine ⟨hΔpos, ?_, ?_, hchildren_good, hchildren_ratio⟩
            · rw [hchildren_size_sum]
            · rw [hchildren_E_sum]
              have hsumQ : (∑ s : Fin (m + 1), deltaDef (Q s)) =
                  ∑ s : Fin (m + 1), deltaDef (sliceAt S' s) := by
                apply Finset.sum_congr rfl
                intro s _
                exact hQdelta s
              rw [hsumQ, ← hDeltaS']
              exact (deltaDef_last_decomposition S').symm
          have hroot_size : root.size = S.card := by simp [root, NumTree.size]
          have hroot_E : root.E = deltaDef S := by simp [root, NumTree.E]
          have hsumChild : ∑ s : Fin (m + 1),
                (cross_collisions (Q s) : ℝ) ≤
              ∑ s : Fin (m + 1),
                (logLinCost (childFn s) +
                  4224 * (deltaDef (Q s) : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro s _
            exact (hchildSpec s).2.2.2
          have hyS' : S'.card ≤ 8 * (S'.card - maxSliceSize S') := by
            have hMle : maxSliceSize S' ≤ S'.card :=
              (maxSliceSize_le_pool S').trans (card_pool_le S')
            omega
          have hDeltaS'pos : 1 ≤ deltaDef S' := by
            rw [hDeltaS']
            exact hΔpos
          have hLbound := sliceBoundary_local_bound (n := m + 1) (K := K')
            hK'2 S' hS'pos hDeltaS'pos hyS'
          have hLchildren : ((∑ s : Fin (m + 1),
                (sliceBoundary s (sliceAt S' s) ∩ projectionPool S').card : ℕ) : ℝ) ≤
              2115 * (S.card : ℝ) +
                4224 * ((deltaDef S : ℝ) ^ 2 -
                  ∑ s : Fin (m + 1), (deltaDef (Q s) : ℝ) ^ 2) := by
            have h := hLbound
            rw [hS'_card, hDeltaS'] at h
            have hsum_eq : (∑ s : Fin (m + 1),
                (deltaDef (sliceAt S' s) : ℝ) ^ 2) =
                ∑ s : Fin (m + 1), (deltaDef (Q s) : ℝ) ^ 2 := by
              apply Finset.sum_congr rfl
              intro s _
              rw [← hQdelta s]
            rw [hsum_eq] at h
            exact h
          have hrec := cross_collisions_slice_recurrence S'
          have hXreal : (cross_collisions S : ℝ) =
              (∑ s : Fin (m + 1), (cross_collisions (Q s) : ℝ)) +
                ((∑ s : Fin (m + 1),
                  (sliceBoundary s (sliceAt S' s) ∩ projectionPool S').card : ℕ) : ℝ) := by
            rw [← hXrot, hrec]
            dsimp [Q]
            push_cast
            ring
          have hroot_cost : logLinCost root =
              2115 * (S.card : ℝ) +
                ∑ s : Fin (m + 1), logLinCost (childFn s) := by
            dsimp [root, children]
            simp only [logLinCost]
            rw [list_sum_map_ofFn childFn logLinCost]
          have hcost : (cross_collisions S : ℝ) ≤
              logLinCost root + 4224 * (deltaDef S : ℝ) ^ 2 := by
            calc (cross_collisions S : ℝ)
                = (∑ s : Fin (m + 1), (cross_collisions (Q s) : ℝ)) +
                    ((∑ s : Fin (m + 1),
                      (sliceBoundary s (sliceAt S' s) ∩ projectionPool S').card : ℕ) : ℝ) := hXreal
              _ ≤ (∑ s : Fin (m + 1),
                    (logLinCost (childFn s) +
                      4224 * (deltaDef (Q s) : ℝ) ^ 2)) +
                    (2115 * (S.card : ℝ) +
                      4224 * ((deltaDef S : ℝ) ^ 2 -
                        ∑ s : Fin (m + 1), (deltaDef (Q s) : ℝ) ^ 2)) :=
                  add_le_add hsumChild hLchildren
              _ = ((∑ s : Fin (m + 1), logLinCost (childFn s)) +
                    2115 * (S.card : ℝ)) +
                    4224 * (deltaDef S : ℝ) ^ 2 := by
                  rw [Finset.sum_add_distrib]
                  have hq : (∑ s : Fin (m + 1),
                        (4224 : ℝ) * (deltaDef (Q s) : ℝ) ^ 2) =
                      4224 * (∑ s : Fin (m + 1),
                        (deltaDef (Q s) : ℝ) ^ 2) := by
                    rw [Finset.mul_sum]
                  rw [hq]
                  ring
              _ = logLinCost root + 4224 * (deltaDef S : ℝ) ^ 2 := by
                  rw [show (∑ s : Fin (m + 1), logLinCost (childFn s)) +
                      2115 * (S.card : ℝ) = logLinCost root from by
                    rw [hroot_cost]
                    ring]
          exact ⟨root, hroot_good, hroot_size, hroot_E, hcost⟩

/-- **No logarithm at any volume (`thm:logfree-all`).** -/
theorem logfree_all {n K : ℕ} (hK : 1 ≤ K)
    (S : Finset (ArrVertex n K))
    (hDelta : 1 ≤ deltaDef S) :
    (cross_collisions S : ℝ) ≤
      (S.card : ℝ) * (11000 * Real.logb 2 (deltaDef S : ℝ) + 17000) +
        4224 * (deltaDef S : ℝ) ^ 2 := by
  obtain ⟨t, hgood, hsize, hE, hX⟩ :=
    exists_deltaTree_aux S.card S hK rfl
  have hE1 : 1 ≤ t.E := by
    rw [hE]
    exact hDelta
  have hlin := logLinCost_le hgood hE1
  rw [hsize, hE] at hlin
  linarith [hX, hlin]

/-- Elementary bound `11000 log₂ x + 17000 ≤ 17000 x` for `x ≥ 1`. -/
lemma logb_two_scale_le_pred {x : ℝ} (hx : 1 ≤ x) :
    11000 * Real.logb 2 x + 17000 ≤ 17000 * x := by
  have hxpos : 0 < x := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2ge : (11 : ℝ) ≤ 17 * Real.log 2 := by
    have := Real.log_two_gt_d9
    nlinarith
  have hlog := Real.log_le_sub_one_of_pos hxpos
  have hxm1 : (0 : ℝ) ≤ x - 1 := by linarith
  have hmul1 : (1 : ℝ) ≤ (17 / 11 : ℝ) * Real.log 2 := by
    have h : (11 : ℝ) / 11 ≤ (17 * Real.log 2) / 11 := by
      exact div_le_div_of_nonneg_right hlog2ge (by norm_num)
    nlinarith [h]
  have hln : Real.log x ≤ (17 / 11 : ℝ) * (x - 1) * Real.log 2 := by
    have hle1 : x - 1 ≤ (17 / 11 : ℝ) * (x - 1) * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left hmul1 hxm1
      have h2 : (17 / 11 : ℝ) * (x - 1) * Real.log 2 =
          ((17 / 11 : ℝ) * Real.log 2) * (x - 1) := by ring
      rw [h2]
      nlinarith [this]
    exact hlog.trans hle1
  have hlogb : Real.logb 2 x ≤ (17 / 11 : ℝ) * (x - 1) := by
    unfold Real.logb
    rw [div_le_iff₀ hlog2pos]
    exact hln
  nlinarith [hlogb]

/-- **Corollary 3(b) / the final slope bound:** `μ*(K,R) ≤ 21300 R` for all
`K,R ≥ 1`. -/
theorem slopeThreshold_le_21300 {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    slopeThreshold K R ≤ 21300 * R := by
  apply slopeThreshold_min
  intro d hfeas hlt
  obtain ⟨W, hWcard, hWdef, hWX⟩ := feasibleDefect_of_mem_collisionMax hfeas
  let D : ℕ := maxRealizedDefect K R - d
  have hDpos : 1 ≤ D := by dsimp [D]; omega
  have hDeltaEq : D = sum_unique_roots W - sigma K R := by
    have hUleW := sum_unique_roots_le_card_mul W
    have hUle : sum_unique_roots W ≤ R * K := by
      rwa [hWcard] at hUleW
    have hsigW := sigma_le_sum_unique_roots W
    have hsig : sigma K R ≤ sum_unique_roots W := by
      rwa [hWcard] at hsigW
    have hcomm : R * K = K * R := Nat.mul_comm R K
    dsimp [D]
    rw [maxRealizedDefect_eq_cube hK hR]
    unfold cube
    unfold DefectVal at hWdef
    omega
  have hDeltaW : 1 ≤ deltaDef W := by
    unfold deltaDef
    rw [hWcard]
    rw [← hDeltaEq]
    exact hDpos
  have hbound := logfree_all (n := K * R) hK W hDeltaW
  have hbound' : (cross_collisions W : ℝ) ≤
      (R : ℝ) * (11000 * Real.logb 2 (D : ℝ) + 17000) +
        4224 * (D : ℝ) ^ 2 := by
    have h := hbound
    rw [hWcard] at h
    unfold deltaDef at h
    have hsub : sum_unique_roots W - sigma K W.card = D := by
      rw [hWcard]
      exact hDeltaEq.symm
    rw [hsub] at h
    exact h
  have hNat : cross_collisions W ≤ 21300 * R * D := by
    by_cases hle : D ≤ R
    · have hDreal : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDpos
      have hlogscale := logb_two_scale_le_pred hDreal
      have hRreal : (0 : ℝ) ≤ (R : ℝ) := by positivity
      have hleR : (D : ℝ) ≤ (R : ℝ) := by exact_mod_cast hle
      have hreal : (cross_collisions W : ℝ) ≤
          21300 * (R : ℝ) * (D : ℝ) := by
        nlinarith [hbound', hlogscale, hRreal, hleR, hDreal]
      have hreal' : (cross_collisions W : ℝ) ≤
          ((21300 * R * D : ℕ) : ℝ) := by
        push_cast
        exact hreal
      exact_mod_cast hreal'
    · have hRleD : R ≤ D := by omega
      have hXle := cross_collision_bound_factor_one W
      have hXsq : cross_collisions W ≤ R * R := by
        have h := hXle
        rw [hWcard] at h
        exact le_trans h (Nat.sub_le _ _)
      have hRR : R * R ≤ R * D := Nat.mul_le_mul_left R hRleD
      have hDelta_le : R * D ≤ 21300 * R * D := by
        have h := Nat.mul_le_mul_right (R * D) (by norm_num : 1 ≤ 21300)
        simpa [Nat.mul_assoc] using h
      exact (hXsq.trans hRR).trans hDelta_le
  have hcoll : collisionMax K R d ≤ 21300 * R * D := by
    rw [← hWX]
    exact hNat
  have hcoll2 : collisionMax K R d ≤
      21300 * R * (maxRealizedDefect K R - d) := by
    simpa [D] using hcoll
  exact hcoll2.trans (Nat.le_add_left _ _)

end

end Arrangement
