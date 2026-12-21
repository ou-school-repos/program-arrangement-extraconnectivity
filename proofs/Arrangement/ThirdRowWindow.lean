import Arrangement.ThirdRowProfile

/-!
# Third-row window: targets and the `k = 2` size-`2m+2+t` bound

`W_s(k) = (2m+2+s) k m - (2m² + 4m + s² + 3s)` is the claimed value of
`λ_(2m+1+s)(A(k+m,k))`.  Here: the target, its increment `m (2m+2+s)`, and the boundary bound
`|∂S| ≥ W_t(k)` for `|S| = 2m+2+t` in `A(m+k, k)` obtained from `inner2_le_GZ`.
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowWindow

open Finset Arrangement Arrangement.EdgeSmall Arrangement.EdgeConnectivity
  Arrangement.ThirdRowProfile Arrangement.ThirdRowArith
open scoped Classical

/-- The target `W_s(k)` as an integer. -/
def W (m s k : ℕ) : ℤ := (2 * m + 2 + s) * k * m - (2 * m ^ 2 + 4 * m + s ^ 2 + 3 * s)

lemma W_succ (m s k : ℕ) : W m s (k + 1) = W m s k + m * (2 * m + 2 + s) := by
  unfold W; push_cast; ring

/-- Boundary of a set of `2m+2+t` words, `1 ≤ t ≤ m-3`, in `A(m+(k+2), k+2)`. -/
theorem bdry_ge_W (m k t : ℕ) (hm : 4 ≤ m) (ht : 1 ≤ t) (htm : t + 3 ≤ m)
    (S : Finset (ArrVertex (m + (k + 2)) (k + 2))) (hS : S.card = 2 * m + 2 + t) :
    W m t (k + 2) ≤ ((edgeBdry S).card : ℤ) := by
  have h1 := card_edgeBdry_add_inner S
  rw [Nat.add_sub_cancel] at h1
  have h1n : (edgeBdry S).card + inner2 S = S.card * ((k + 2) * m) := h1
  have h2 := inner2_le_GZ m k hm (2 * m + 2 + t) (by omega) S hS
  have hG : GZ m ((2 * m + 2 + t : ℕ) : ℤ) = 2 * m ^ 2 + 4 * m + t ^ 2 + 3 * t := by
    unfold GZ
    split_ifs <;> first | (exfalso; push_cast at *; omega) | (push_cast; ring)
  rw [hG] at h2
  have h1' : ((edgeBdry S).card : ℤ) + inner2 S = ((2 * m + 2 + t : ℕ) : ℤ) * ((k + 2) * m) := by
    rw [← hS]; exact_mod_cast h1n
  unfold W
  push_cast at h1' ⊢
  nlinarith

end Arrangement.ThirdRowWindow
