import Arrangement.DefectCollisionHull
import Arrangement.PenaltyExact
import Arrangement.AlphabetFreeze
import Arrangement.Capstone

/-!
# Profile bridges shared by the `k = 2` and general profile modules

These are the score identity, alphabet-localization wrapper, frozen-score
interfaces, and small-alphabet witness bridge.  They live below `Claims` so
that `HullK2Profile`/`HullK2Pool` can use them before `Claims` imports the
finished `k = 2` closed forms.
-/

namespace Arrangement

open Finset

/-- **Exact defect–collision score identity.** With defect
`D(V) = R·k − Σ_p |π_p(V)|`, every `R`-set satisfies
`|∂V| + (n−k+1)·D(V) + X(V) = R·k·(n−k)`. -/
theorem score_identity {n k R : ℕ} (V : Finset (ArrVertex n k))
    (hV : V.card = R) (hnk : k ≤ n) :
    external_neighbors V + (n - k + 1) * (R * k - sum_unique_roots V) +
        cross_collisions V = R * k * (n - k) := by
  have hid := boundary_identity V hnk
  have hU := sum_unique_roots_le_rk R V hV
  rw [hV] at hid
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hU
  rw [hD, Nat.add_sub_cancel_left]
  rw [hD] at hid
  nlinarith [hid]

/-- **Certified-bound interface.** Any upper bound `B` on the defect–collision
score of all `R`-sets gives the profile lower bound `R·k·m ≤ Φ + B`. -/
theorem profile_lower_of_score_bound {n k R B : ℕ} (hnk : k ≤ n)
    (hex : ∃ V : Finset (ArrVertex n k), V.card = R)
    (hB : ∀ V : Finset (ArrVertex n k), V.card = R →
      (n - k + 1) * (R * k - sum_unique_roots V) + cross_collisions V ≤ B) :
    R * k * (n - k) ≤ boundary_profile R n k + B := by
  obtain ⟨V, hV, hprof⟩ := boundary_profile_attained hex
  have h := score_identity V hV hnk
  have hb := hB V hV
  rw [← hprof]
  omega

/-- **Alphabet localization wrapper.** -/
theorem alphabet_localization {n n' k : ℕ} (h : n ≤ n')
    (V : Finset (ArrVertex n k)) :
    sum_unique_roots (V.image (embedVertex h)) = sum_unique_roots V ∧
    cross_collisions (V.image (embedVertex h)) = cross_collisions V :=
  ⟨sum_unique_roots_embed h V, cross_collisions_embed h V⟩

/-- **Alphabet freezing.** -/
theorem alphabet_freezing {n k R : ℕ} (hk : 0 < k)
    (V : Finset (ArrVertex n k)) (hcard : V.card = R) :
    ∃ W : Finset (ArrVertex (k * R) k), W.card = R ∧
      sum_unique_roots W = sum_unique_roots V ∧
      cross_collisions W = cross_collisions V :=
  exists_relabel_to_kR hk V hcard

/-- **Frozen-hull profile bound.** -/
theorem profile_lower_of_frozen_bound {n k R B : ℕ} (hk : 0 < k) (hnk : k ≤ n)
    (hex : ∃ V : Finset (ArrVertex n k), V.card = R)
    (hB : ∀ W : Finset (ArrVertex (k * R) k), W.card = R →
      (n - k + 1) * (R * k - sum_unique_roots W) + cross_collisions W ≤ B) :
    R * k * (n - k) ≤ boundary_profile R n k + B := by
  refine profile_lower_of_score_bound hnk hex ?_
  intro V hV
  obtain ⟨W, hW, hroots, hX⟩ := alphabet_freezing hk V hV
  rw [← hroots, ← hX]
  exact hB W hW

/-- **Conditional witness-and-slope exactness for small alphabets.** -/
theorem exact_profile_of_frozen_slope {n k R μ : ℕ} (hk : 0 < k) (hnk : k ≤ n)
    (V₀ : Finset (ArrVertex n k)) (hV₀ : V₀.card = R)
    (hroots : ∀ W : Finset (ArrVertex (k * R) k), W.card = R →
      sum_unique_roots V₀ ≤ sum_unique_roots W)
    (hslope : ∀ W : Finset (ArrVertex (k * R) k), W.card = R →
      cross_collisions W ≤
        cross_collisions V₀ + μ * (sum_unique_roots W - sum_unique_roots V₀))
    (hμ : μ ≤ n - k + 1) :
    boundary_profile R n k = external_neighbors V₀ := by
  apply le_antisymm (boundary_profile_le V₀ hV₀)
  have hV₀id := score_identity V₀ hV₀ hnk
  have hlow := profile_lower_of_frozen_bound hk hnk ⟨V₀, hV₀⟩
    (B := (n - k + 1) * (R * k - sum_unique_roots V₀) + cross_collisions V₀) ?_
  · omega
  · intro W hW
    have hUW := sum_unique_roots_le_rk R W hW
    have hr := hroots W hW
    have hs := hslope W hW
    have hmul : μ * (sum_unique_roots W - sum_unique_roots V₀) ≤
        (n - k + 1) * (sum_unique_roots W - sum_unique_roots V₀) :=
      Nat.mul_le_mul_right _ hμ
    have hsplit : (n - k + 1) * (R * k - sum_unique_roots W) +
        (n - k + 1) * (sum_unique_roots W - sum_unique_roots V₀) =
        (n - k + 1) * (R * k - sum_unique_roots V₀) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    omega

/-- **Small-alphabet hull-threshold bridge (`n < k·R` allowed).** -/
theorem exact_profile_at_slopeThreshold_of_witness {n k R : ℕ}
    (hk : 0 < k) (hnk : k ≤ n)
    (V₀ : Finset (ArrVertex n k)) (hV₀ : V₀.card = R)
    (hdef : DefectVal R V₀ = maxRealizedDefect k R)
    (hcoll : cross_collisions V₀ = collisionMax k R (maxRealizedDefect k R))
    (hμ : slopeThreshold k R ≤ n - k + 1) :
    boundary_profile R n k = external_neighbors V₀ := by
  classical
  refine exact_profile_of_frozen_slope hk hnk V₀ hV₀ ?_ ?_ hμ
  · intro W hW
    have hWle := maxRealizedDefect_upper W hW
    have hUV₀ := sum_unique_roots_le_rk R V₀ hV₀
    have hUW := sum_unique_roots_le_rk R W hW
    unfold DefectVal at hdef hWle
    omega
  · intro W hW
    have hWle := maxRealizedDefect_upper W hW
    have hUV₀ := sum_unique_roots_le_rk R V₀ hV₀
    have hUW := sum_unique_roots_le_rk R W hW
    have hWcol : cross_collisions W ≤ collisionMax k R (DefectVal R W) := by
      unfold collisionMax
      exact Finset.le_sup (f := cross_collisions) (by simp [hW])
    by_cases hlt : DefectVal R W < maxRealizedDefect k R
    · have hspec := slopeThreshold_spec k R (DefectVal R W) ⟨W, hW, rfl⟩ hlt
      have hdiff : maxRealizedDefect k R - DefectVal R W =
          sum_unique_roots W - sum_unique_roots V₀ := by
        unfold DefectVal at hdef hWle ⊢
        omega
      rw [hdiff, ← hcoll] at hspec
      exact le_trans hWcol hspec
    · have heq : DefectVal R W = maxRealizedDefect k R := by omega
      rw [heq, ← hcoll] at hWcol
      exact le_trans hWcol (Nat.le_add_right _ _)

end Arrangement
