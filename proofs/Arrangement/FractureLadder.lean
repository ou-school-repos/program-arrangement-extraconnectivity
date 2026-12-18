import Arrangement.FractureDefs
import Arrangement.FractureGap
import Arrangement.ProfileBridge
import Arrangement.Capstone

/-!
# The power-of-two ladder, unconditionally

`power_of_two_fracture_gap` discharges the fracture-gap hypothesis of the
power-of-two ladder, so the ladder holds with no assumption.
-/

namespace Arrangement.Claims

open PaperLevel

/-- **Power-of-two ladder (conditional on the fracture gap).** Assuming
`PowerOfTwoFractureGap`, if `B` is a `d`-box with `2^d` vertices and the
alphabet slack satisfies `R² − R < max(1, d−1)·(n−k+1)` for `R = 2^d`, then
`B` minimizes the boundary over all `2^d`-sets and
`Φ + (n−k+1)·E(2^d) = R·k·(n−k)`. -/
theorem power_of_two_ladder (hgap : PowerOfTwoFractureGap)
    {n k d : ℕ} (hnk : k ≤ n) {B : Finset (ArrVertex n k)}
    (hB : IsBox d B) (hcard : B.card = 2 ^ d)
    (hslack : 2 ^ d * 2 ^ d - 2 ^ d < max 1 (d - 1) * (n - k + 1)) :
    (∀ S : Finset (ArrVertex n k), S.card = 2 ^ d →
        external_neighbors B ≤ external_neighbors S) ∧
      boundary_profile (2 ^ d) n k = external_neighbors B ∧
      boundary_profile (2 ^ d) n k + (n - k + 1) * E_seq (2 ^ d) =
        2 ^ d * k * (n - k) := by
  have hBdef : defect B = E_seq (2 ^ d) := ((hgap n k d B hcard).1).2 hB
  have hBid := _root_.Arrangement.score_identity B hcard hnk
  have hX0 := Conditional.IsBox.cross_collisions_eq_zero hB
  have hBdef' : 2 ^ d * k - sum_unique_roots B = E_seq (2 ^ d) := by
    unfold defect at hBdef
    rwa [hcard] at hBdef
  have hmin : ∀ S : Finset (ArrVertex n k), S.card = 2 ^ d →
      external_neighbors B ≤ external_neighbors S := by
    intro S hS
    have hSid := _root_.Arrangement.score_identity S hS hnk
    have hXS := cross_collision_bound_factor_one S
    rw [hS] at hXS
    by_cases hbox : IsBox d S
    · have hSdef : defect S = E_seq (2 ^ d) := ((hgap n k d S hS).1).2 hbox
      have hSX0 := Conditional.IsBox.cross_collisions_eq_zero hbox
      have hSdef' : 2 ^ d * k - sum_unique_roots S = E_seq (2 ^ d) := by
        unfold defect at hSdef
        rwa [hS] at hSdef
      rw [hSdef', hSX0] at hSid
      rw [hBdef', hX0] at hBid
      omega
    · have hgp := (hgap n k d S hS).2 hbox
      have hne : 2 ^ d * k - sum_unique_roots S ≠ E_seq (2 ^ d) := by
        intro h
        apply hbox
        refine ((hgap n k d S hS).1).1 ?_
        unfold defect
        rwa [hS]
      have hlow := _root_.sum_unique_roots_lower_bound (2 ^ d) S hS
      have hgp' : (2 ^ d * k - sum_unique_roots S) + max 1 (d - 1) ≤
          E_seq (2 ^ d) := by
        unfold defect at hgp
        rw [hS] at hgp
        omega
      rw [hBdef', hX0] at hBid
      have hmul : (n - k + 1) * ((2 ^ d * k - sum_unique_roots S) + max 1 (d - 1)) ≤
          (n - k + 1) * E_seq (2 ^ d) := Nat.mul_le_mul_left _ hgp'
      have hexp : (n - k + 1) * ((2 ^ d * k - sum_unique_roots S) + max 1 (d - 1)) =
          (n - k + 1) * (2 ^ d * k - sum_unique_roots S) +
            (n - k + 1) * max 1 (d - 1) := by ring
      have hcomm : (n - k + 1) * max 1 (d - 1) = max 1 (d - 1) * (n - k + 1) := by
        ring
      omega
  have hex : ∃ V : Finset (ArrVertex n k), V.card = 2 ^ d := ⟨B, hcard⟩
  have hprof : boundary_profile (2 ^ d) n k = external_neighbors B := by
    apply le_antisymm (_root_.Arrangement.boundary_profile_le B hcard)
    obtain ⟨S, hS, hSeq⟩ := _root_.Arrangement.boundary_profile_attained hex
    rw [← hSeq]
    exact hmin S hS
  refine ⟨hmin, hprof, ?_⟩
  rw [hprof]
  rw [hBdef', hX0] at hBid
  omega


end Arrangement.Claims

namespace Arrangement

open Arrangement.Claims.PaperLevel

/-- **Power-of-two ladder, unconditionally.** The fracture gap is discharged
by `Arrangement.power_of_two_fracture_gap`, so the ladder holds with no
assumption beyond the slack inequality. -/
theorem power_of_two_ladder_unconditional
    {n k d : ℕ} (hnk : k ≤ n) {B : Finset (ArrVertex n k)}
    (hB : Claims.PaperLevel.IsBox d B) (hcard : B.card = 2 ^ d)
    (hslack : 2 ^ d * 2 ^ d - 2 ^ d < max 1 (d - 1) * (n - k + 1)) :
    (∀ S : Finset (ArrVertex n k), S.card = 2 ^ d →
        external_neighbors B ≤ external_neighbors S) ∧
      boundary_profile (2 ^ d) n k = external_neighbors B ∧
      boundary_profile (2 ^ d) n k + (n - k + 1) * E_seq (2 ^ d) =
        2 ^ d * k * (n - k) :=
  Arrangement.Claims.power_of_two_ladder Arrangement.power_of_two_fracture_gap
    hnk hB hcard hslack

end Arrangement
