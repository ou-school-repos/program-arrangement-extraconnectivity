import Arrangement.K3HolderCore
import Arrangement.LevRudnevThm24
import Arrangement.ArrangementExtraconnectivity

/-!
# Theorem H for `K = 3` on arrangement vertices

For `S ⊆ A(n, 3)` with `R = |S|`, the slice sizes `a_x^(c) = #{v ∈ S : v c = x}` satisfy

`Σ_c Σ_x σ₂(a_x^(c)) ≥ 6 R^(2/3)`,

which, since `U(S) = Σ_c |π_c S|`, is the deficit form of Theorem H
(`docs/k3-case-a-lemma.md`): `Σ_c δ^(c) ≥ E − g₃(R)` with
`δ^(c) = |π_c S| + Σ_x σ₂(a_x^(c)) − σ₃(R)`, `E = U − σ₃(R)`,
`g₃(R) = 2 (σ₃(R) − 3 R^(2/3))`.
-/

open Finset Real

namespace Arrangement.K3TheoremH

open Arrangement.K3HolderCore

/-- `σ₂(R)² ≥ 4R` (the lower half of `σ₂(R) = ⌈2√R⌉`). -/
theorem sigma2_sq_ge (R : ℕ) : 4 * R ≤ sigma 2 R * sigma 2 R := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  obtain ⟨s, i, hi, hs, ht, hex, hB, hB2⟩ := shell_data 0 R hR
  simp only [Nat.zero_add] at hi ht hB hB2
  have hnt : 2 ≤ 2 * s + i := by nlinarith
  have hsucc := chainSize_succ_eq (N := 2) (t := 2 * s + i) (by omega)
  have hsh := sigma_shell (n := 0) (t := 2 * s + i) hnt hB (by rw [hsucc]; omega)
  have hbox := sigma_closed_box (d := 2) (s := s) (j := i) (by omega) hi hs
  have hc := chainSize_eq (n := 2) (s := s) (i := i) (by omega) hi
  have hf := fsz_eq (N := 2) (s := s) (i := i) (by omega) hi
  rw [hsh, hbox]
  interval_cases i
  · simp [boxSigma] at hbox hc hf hB hB2 ⊢
    rw [hc] at hB hB2 ⊢
    rw [hf] at hB2
    rw [sigma_one_dim]
    split_ifs with h0
    · have : R = s ^ 2 := by omega
      subst this; nlinarith
    · nlinarith
  · simp [boxSigma] at hbox hc hf hB hB2 ⊢
    rw [hc] at hB hB2 ⊢
    rw [hf] at hB2
    rw [sigma_one_dim]
    split_ifs with h0
    · have : R = (s + 1) * s := by omega
      subst this; nlinarith
    · nlinarith

/-- `σ₂(a) ≥ 2 √a` over the reals. -/
theorem two_sqrt_le_sigma2 (a : ℕ) : 2 * Real.sqrt (a : ℝ) ≤ (sigma 2 a : ℝ) := by
  have h := sigma2_sq_ge a
  have h' : (4 * a : ℝ) ≤ (sigma 2 a : ℝ) * (sigma 2 a : ℝ) := by exact_mod_cast h
  have hs : 0 ≤ (sigma 2 a : ℝ) := Nat.cast_nonneg _
  have e : 2 * Real.sqrt (a : ℝ) = Real.sqrt (4 * a) := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [e]
  calc Real.sqrt (4 * a) ≤ Real.sqrt ((sigma 2 a : ℝ) * (sigma 2 a : ℝ)) :=
        Real.sqrt_le_sqrt h'
    _ = (sigma 2 a : ℝ) := Real.sqrt_mul_self hs

variable {n : ℕ}

/-- The coordinate triple of a vertex of `A(n, 3)`. -/
def trip (v : ArrVertex n 3) : Fin n × Fin n × Fin n := (v.1 0, v.1 1, v.1 2)

theorem trip_injective : Function.Injective (trip (n := n)) := by
  intro u v h
  simp only [trip, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2⟩ := h
  apply Subtype.ext
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Size of the `c`-slice of `S` at symbol `x`. -/
def sliceCard (S : Finset (ArrVertex n 3)) (c : Fin 3) (x : Fin n) : ℕ :=
  (S.filter fun v => v.1 c = x).card

/-- Transport of one coordinate's slice sum to the product model. -/
theorem slice_sum_eq (S : Finset (ArrVertex n 3)) (c : Fin 3)
    (g : Fin n × Fin n × Fin n → Fin n) (hg : ∀ v, g (trip v) = v.1 c) :
    (∑ x ∈ (S.image trip).image g, Real.sqrt (cnt (S.image trip) g x)) =
      ∑ x ∈ S.image (fun v => v.1 c), Real.sqrt (sliceCard S c x : ℝ) := by
  have himg : (S.image trip).image g = S.image (fun v => v.1 c) := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun v _ => hg v)
  rw [himg]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold cnt sliceCard
  congr 2
  rw [Finset.filter_image, Finset.card_image_of_injective _ trip_injective]
  congr 1
  ext v
  simp [hg v]

/-- **Theorem H, slice form.** `Σ_c Σ_x σ₂(a_x^(c)) ≥ 6 R^(2/3)`. -/
theorem slice_sigma2_sum_ge (S : Finset (ArrVertex n 3)) :
    6 * (S.card : ℝ) ^ (2 / 3 : ℝ) ≤
      ∑ c : Fin 3, ∑ x ∈ S.image (fun v => v.1 c), (sigma 2 (sliceCard S c x) : ℝ) := by
  set T := S.image trip with hT
  have hTc : T.card = S.card := Finset.card_image_of_injective _ trip_injective
  have hP := slice_sqrt_product T
  rw [hTc] at hP
  rw [slice_sum_eq S 0 (fun p => p.1) (fun _ => rfl),
    slice_sum_eq S 1 (fun p => p.2.1) (fun _ => rfl),
    slice_sum_eq S 2 (fun p => p.2.2) (fun _ => rfl)] at hP
  set X := ∑ x ∈ S.image (fun v => v.1 0), Real.sqrt (sliceCard S 0 x : ℝ)
  set Y := ∑ x ∈ S.image (fun v => v.1 1), Real.sqrt (sliceCard S 1 x : ℝ)
  set Z := ∑ x ∈ S.image (fun v => v.1 2), Real.sqrt (sliceCard S 2 x : ℝ)
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have h3 := sum_ge_three_rpow hX hY hZ (Nat.cast_nonneg _) hP
  have hc : ∀ c : Fin 3,
      2 * (∑ x ∈ S.image (fun v => v.1 c), Real.sqrt (sliceCard S c x : ℝ)) ≤
        ∑ x ∈ S.image (fun v => v.1 c), (sigma 2 (sliceCard S c x) : ℝ) := by
    intro c
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => two_sqrt_le_sigma2 _
  rw [Fin.sum_univ_three]
  have := hc 0
  have := hc 1
  have := hc 2
  linarith

/-- `U(S) = Σ_c |π_c S|` for `K = 3`. -/
theorem sum_unique_roots_three (S : Finset (ArrVertex n 3)) :
    sum_unique_roots S = ∑ c : Fin 3, unique_roots c S := rfl

/-- **Theorem H, deficit form.** With `δ^(c) = |π_c S| + Σ_x σ₂(a_x^(c)) − σ₃(R)`:
`Σ_c δ^(c) ≥ (U − σ₃(R)) − 2 (σ₃(R) − 3 R^(2/3))`. -/
theorem theorem_H (S : Finset (ArrVertex n 3)) :
    ((sum_unique_roots S : ℝ) - sigma 3 S.card) -
        2 * ((sigma 3 S.card : ℝ) - 3 * (S.card : ℝ) ^ (2 / 3 : ℝ)) ≤
      ∑ c : Fin 3, ((unique_roots c S : ℝ) +
        (∑ x ∈ S.image (fun v => v.1 c), (sigma 2 (sliceCard S c x) : ℝ)) -
          sigma 3 S.card) := by
  have h := slice_sigma2_sum_ge S
  have hU : (sum_unique_roots S : ℝ) = ∑ c : Fin 3, (unique_roots c S : ℝ) := by
    rw [sum_unique_roots_three]; push_cast; rfl
  rw [Fin.sum_univ_three] at h ⊢
  rw [hU, Fin.sum_univ_three]
  linarith

end Arrangement.K3TheoremH
