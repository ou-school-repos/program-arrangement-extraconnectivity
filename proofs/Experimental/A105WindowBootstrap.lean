import Arrangement.A94StateUniquenessResearch
import Mathlib.Tactic

/-!
# Pool-size reduction for the A(10,5) plain slice bound

For ten slices, the plain recursion's dependence on the projection pool size
collapses to the maximum of a piecewise-linear term and the sum of slice
profile bounds. This isolates the finite pool candidates needed in later
A(10,5) window certificates.
-/

namespace Arrangement

private theorem sum_pos_neg_parts (l : List ℕ) (P : ℕ) (φ : ℕ → ℕ) :
    (l.map (fun a => max 0 ((if a = 0 then 0 else φ a) + a - P))).sum +
        l.length * P =
      (l.map (fun a => max 0 (P - (if a = 0 then 0 else φ a) - a))).sum +
        (l.map (fun a => if a = 0 then 0 else φ a)).sum + l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
    have hp : max 0 ((if a = 0 then 0 else φ a) + a - P) + P =
        max 0 (P - (if a = 0 then 0 else φ a) - a) +
          ((if a = 0 then 0 else φ a) + a) := by omega
    omega

/-- Exact two-branch form of the ten-slice plain recursion bound. The
hypotheses are the projection-pool constraints arising from an actual slice. -/
theorem plainBoundListFull_eq_two_branch {R P : ℕ} {l : List ℕ} (φ : ℕ → ℕ)
    (hlen : l.length = 10) (hsum : l.sum = R)
    (hpool : ∀ a ∈ l, a ≤ P) (hRP : R ≤ 6 * P) :
    plainBoundListFull 9 4 R P l φ =
      max (6 * P - R +
        (l.map (fun a => max 0 ((if a = 0 then 0 else φ a) + a - P))).sum)
        ((l.map fun a => if a = 0 then 0 else φ a).sum) := by
  unfold plainBoundListFull
  dsimp only
  have hbase (a : ℕ) (ha : a ≤ P) :
      slice_residual_base (if a = 0 then 0 else φ a) P a P =
        max 0 ((if a = 0 then 0 else φ a) + a - P) := by
    unfold slice_residual_base
    omega
  have hu (a : ℕ) (ha : a ≤ P) :
      slice_residual_useful (if a = 0 then 0 else φ a) P a
          (slice_residual_base (if a = 0 then 0 else φ a) P a P) =
        max 0 (P - (if a = 0 then 0 else φ a) - a) := by
    rw [hbase a ha]
    unfold slice_residual_useful
    omega
  have hbases : (l.map fun a =>
      slice_residual_base (if a = 0 then 0 else φ a) P a P).sum =
      (l.map fun a => max 0 ((if a = 0 then 0 else φ a) + a - P)).sum := by
    apply congrArg List.sum
    exact List.map_congr_left (fun a ha => hbase a (hpool a ha))
  have huseful : (l.map fun a =>
      slice_residual_useful (if a = 0 then 0 else φ a) P a
        (slice_residual_base (if a = 0 then 0 else φ a) P a P)).sum =
      (l.map fun a => max 0 (P - (if a = 0 then 0 else φ a) - a)).sum := by
    apply congrArg List.sum
    exact List.map_congr_left (fun a ha => hu a (hpool a ha))
  rw [hbases, huseful]
  have hparts := sum_pos_neg_parts l P φ
  rw [hlen, hsum] at hparts
  let B := (l.map fun a => max 0 ((if a = 0 then 0 else φ a) + a - P)).sum
  let U := (l.map fun a => max 0 (P - (if a = 0 then 0 else φ a) - a)).sum
  let T := (l.map fun a => if a = 0 then 0 else φ a).sum
  have hparts' : B + 10 * P = U + T + R := by
    dsimp [B, U, T]
    exact hparts
  change 6 * P - R + B + max 0 (4 * P - U) = max (6 * P - R + B) T
  by_cases hu4 : U ≤ 4 * P
  · have hbranch : 6 * P - R + B + (4 * P - U) = T := by omega
    have hmax : max 0 (4 * P - U) = 4 * P - U := max_eq_right (by omega)
    rw [hmax, hbranch]
    have ht : 6 * P - R + B ≤ T := by omega
    exact (max_eq_right ht).symm
  · have hbranch : 6 * P - R + B = T + (U - 4 * P) := by omega
    have hzero : max 0 (4 * P - U) = 0 := max_eq_left (by omega)
    rw [hzero, hbranch]
    simp

end Arrangement
