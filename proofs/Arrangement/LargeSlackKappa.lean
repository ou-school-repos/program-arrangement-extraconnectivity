import Arrangement.BaseConnectivity
import Arrangement.EdgeCollision
import Arrangement.BoxKappaUpper
import Arrangement.FractureLadder
import Arrangement.Claims
import Arrangement.CubeClosureArithmetic

/-!
# Exact `κ_{2^d−1}(A(n,K))` at large slack, for all `K ≥ 3` and `1 ≤ d`

Given a `d`-box `B`, for slack `m = n − K` large enough (`m ≥ (2^d·K)^4`):
`κ_{2^d−1}(A(n,K)) = 2^d·K·m − (m+1)·E(2^d) = |∂B|`.

Upper bound: `kappa_le_box`.  Lower bound: `kappa_ge_of_capped_profile` with the profile bound
`|∂V| ≥ |∂B|` for every `V` with `2^d ≤ |V| ≤ B₀²/4`, from the score identity, the defect bound
`D ≤ E` on a `(2^d+1)`-subset (`E(2^d+1) = E(2^d)+1`), subset monotonicity of the root count,
the quadratic budget `X + 2D ≤ R²−R`, and the box ladder at `|V| = 2^d`.
-/

namespace Arrangement.ExtraConnectivity

open Arrangement Arrangement.StarCut Finset

/-- Root counts are monotone under taking subsets. -/
lemma sum_unique_roots_mono {n k : ℕ} {S V : Finset (ArrVertex n k)} (h : S ⊆ V) :
    sum_unique_roots S ≤ sum_unique_roots V := by
  unfold sum_unique_roots unique_roots
  change (∑ p : Fin k, (S.image fun v => drop_pos v p).card) ≤
    ∑ p : Fin k, (V.image fun v => drop_pos v p).card
  exact Finset.sum_le_sum (fun p _ => Finset.card_le_card (Finset.image_subset_image h))

/-- Pure arithmetic of the large-slack step. -/
lemma pow_two_arith (a E K m t X U eB eV : ℕ) (hK : 3 ≤ K)
    (hscV : eV + (m + 1) * ((a + t) * K - U) + X = (a + t) * K * m)
    (hUle : U ≤ (a + t) * K) (hlow : (a + 1) * K ≤ U + E + 1)
    (hX : X ≤ (a + t) * (a + t))
    (hscB : eB + (m + 1) * E = a * K * m)
    (hbig : t * K + (a + t) * (a + t) ≤ 2 * (m + 1)) : eB ≤ eV := by
  obtain ⟨D, hD⟩ : ∃ D, D = (a + t) * K - U := ⟨_, rfl⟩
  rw [← hD] at hscV
  have hDU : U + D = (a + t) * K := by omega
  have hD2 : D + 2 ≤ t * K + E := by nlinarith
  have h1 := Nat.mul_le_mul_left (m + 1) hD2
  nlinarith

/-- Per-set bound: any `V` with `2^d < |V|` and enough slack has boundary at least `|∂B|`. -/
lemma set_bound {n K d : ℕ} (hK : 3 ≤ K) {B : Finset (ArrVertex n K)}
    (hB : Claims.PaperLevel.IsBox d B) (hcard : B.card = 2 ^ d) (hnK : K ≤ n)
    (V : Finset (ArrVertex n K)) (r : ℕ) (hV : V.card = r) (hr1 : 2 ^ d + 1 ≤ r)
    (hbig : (r - 2 ^ d) * K + r * r ≤ 2 * (n - K + 1)) :
    external_neighbors B ≤ external_neighbors V := by
  obtain ⟨t, rfl⟩ : ∃ t, r = 2 ^ d + t := ⟨r - 2 ^ d, by omega⟩
  have hbig' : t * K + (2 ^ d + t) * (2 ^ d + t) ≤ 2 * (n - K + 1) := by
    simpa using hbig
  have hscV := score_identity V hV hnK
  have hscB := box_external_neighbors hB hcard hnK
  obtain ⟨S0, hS0sub, hS0card⟩ := Finset.exists_subset_card_eq
    (show 2 ^ d + 1 ≤ V.card by omega)
  have hlow := sum_unique_roots_lower_bound (2 ^ d + 1) S0 hS0card
  have hE : E_seq (2 ^ d + 1) = E_seq (2 ^ d) + 1 := by
    have := E_two_pow_add' d 1 Nat.one_le_two_pow
    have h1 : E_seq 1 = 0 := by simp [E_seq, popcount]
    omega
  have hmono := sum_unique_roots_mono hS0sub
  have hUle := sum_unique_roots_le_rk (2 ^ d + t) V hV
  have hXb := cross_collisions_add_two_mul_defect_le V (2 ^ d + t) hV
  have hXb' : cross_collisions V ≤ (2 ^ d + t) * (2 ^ d + t) := by
    have : cross_collisions V ≤ (2 ^ d + t) * (2 ^ d + t) - (2 ^ d + t) := by omega
    omega
  have hEle : E_seq (2 ^ d) ≤ 2 ^ d * K := by
    by_contra hcon
    push Not at hcon
    have hm : n - K + 1 > n - K := by omega
    nlinarith
  refine pow_two_arith (2 ^ d) (E_seq (2 ^ d)) K (n - K) t (cross_collisions V)
    (sum_unique_roots V) (external_neighbors B) (external_neighbors V) hK hscV hUle ?_ hXb'
    hscB hbig'
  have h1 : (2 ^ d + 1) * K ≤ sum_unique_roots S0 + E_seq (2 ^ d + 1) := by
    omega
  rw [hE] at h1
  omega

/-- Profile lower bound for all volumes `r ≥ 2^d` (large slack). -/
lemma box_profile_ge {n' k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    {B : Finset (ArrVertex (n' + 1) (k + 1))} (hB : Claims.PaperLevel.IsBox d B)
    (hcard : B.card = 2 ^ d) (hm : (2 ^ d * (k + 1)) ^ 4 ≤ n' - k) :
    ∀ r : ℕ, 2 ^ d ≤ r → 4 * r ≤ (2 ^ d * (k + 1)) ^ 2 →
      external_neighbors B ≤ boundary_profile r (n' + 1) (k + 1) := by
  classical
  set B0 := 2 ^ d * (k + 1) with hB0
  set m := n' - k with hmdef
  clear_value B0 m
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hB6 : 6 ≤ B0 := by rw [hB0]; nlinarith
  have hdlt : d < 2 ^ d := Nat.lt_two_pow_self
  have hK : k + 1 ≤ B0 := by rw [hB0]; nlinarith
  have h2dB : 2 ^ d ≤ B0 := by rw [hB0]; nlinarith
  have hB2 : B0 ≤ B0 ^ 2 := by nlinarith
  have hB3 : B0 ^ 2 ≤ B0 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hB4 : B0 ^ 3 ≤ B0 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h6 : 6 * B0 ^ 3 ≤ B0 ^ 4 := by
    have : B0 ^ 4 = B0 * B0 ^ 3 := by ring
    rw [this]; exact Nat.mul_le_mul_right _ hB6
  have hmk : k ≤ n' := by omega
  have hnK : k + 1 ≤ n' + 1 := by omega
  have hsc := box_external_neighbors hB hcard hnK
  have hnm : n' + 1 - (k + 1) = m := by omega
  rw [hnm] at hsc
  intro r hr2d hr4
  have hrm : r ≤ m := by omega
  have hexs : ∃ V : Finset (ArrVertex (n' + 1) (k + 1)), V.card = r := by
    have hc : Fintype.card (ArrVertex (n' + 1) (k + 1)) =
        Nat.descFactorial (n' + 1) (k + 1) := card_arrVertex_eq _ _
    have hp : (n' + 1 + 1 - (k + 1)) ^ (k + 1) ≤ Nat.descFactorial (n' + 1) (k + 1) :=
      Nat.pow_sub_le_descFactorial _ _
    have hp1 : m + 1 ≤ (n' + 1 + 1 - (k + 1)) ^ (k + 1) := by
      have : n' + 1 + 1 - (k + 1) = m + 1 := by omega
      rw [this]
      calc m + 1 = (m + 1) ^ 1 := by simp
        _ ≤ (m + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
      (show r ≤ (Finset.univ : Finset (ArrVertex (n' + 1) (k + 1))).card by
        rw [Finset.card_univ, hc]; omega)
    exact ⟨S, hS⟩
  obtain ⟨V, hVr, hVe⟩ := boundary_profile_attained hexs
  rw [← hVe]
  by_cases hreq : r = 2 ^ d
  · have hslack : 2 ^ d * 2 ^ d - 2 ^ d < max 1 (d - 1) * (n' + 1 - (k + 1) + 1) := by
      rw [hnm]
      have : 1 ≤ max 1 (d - 1) := le_max_left _ _
      have h22 : 2 ^ d * 2 ^ d ≤ B0 ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul h2dB h2dB
      have h23 : 2 ^ d * 2 ^ d - 2 ^ d ≤ m := by omega
      have h24 : m + 1 ≤ max 1 (d - 1) * (m + 1) := by
        calc m + 1 = 1 * (m + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ this
      omega
    exact ((Claims.power_of_two_ladder_unconditional hnK hB hcard hslack).1 V (by omega))
  · refine set_bound (by omega) hB hcard hnK V r hVr (by omega) ?_
    rw [hnm]
    have h16 : 16 * (r * r) ≤ B0 ^ 4 := by
      have := Nat.mul_le_mul hr4 hr4
      calc 16 * (r * r) = 4 * r * (4 * r) := by ring
        _ ≤ B0 ^ 2 * B0 ^ 2 := this
        _ = B0 ^ 4 := by ring
    have hrK : 4 * (r * (k + 1)) ≤ B0 ^ 3 := by
      have := Nat.mul_le_mul hr4 hK
      calc 4 * (r * (k + 1)) = 4 * r * (k + 1) := by ring
        _ ≤ B0 ^ 2 * B0 := this
        _ = B0 ^ 3 := by ring
    have h5 : (r - 2 ^ d) * (k + 1) ≤ r * (k + 1) := Nat.mul_le_mul_right _ (by omega)
    generalize r * r = a at *
    generalize r * (k + 1) = b at *
    generalize (r - 2 ^ d) * (k + 1) = c at *
    omega


/-- **Exact `κ_{2^d−1}` at large slack.** In `A(n'+1, k+1)` with `k ≥ 2` and `m = n'−k ≥ (2^d(k+1))^4`,
the minimum `(2^d−1)`-extra cut is the boundary of a `d`-box. -/
theorem kappa_pow_two_exact {n' k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    {B : Finset (ArrVertex (n' + 1) (k + 1))} (hB : Claims.PaperLevel.IsBox d B)
    (hcard : B.card = 2 ^ d) (hm : (2 ^ d * (k + 1)) ^ 4 ≤ n' - k) :
    kappa (2 ^ d - 1) (n' + 1) (k + 1) = (external_neighbors B : ℕ∞) := by
  classical
  set B0 := 2 ^ d * (k + 1) with hB0
  set m := n' - k with hmdef
  clear_value B0 m
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hB6 : 6 ≤ B0 := by rw [hB0]; nlinarith
  have hdlt : d < 2 ^ d := Nat.lt_two_pow_self
  have hK : k + 1 ≤ B0 := by rw [hB0]; nlinarith
  have h2dB : 2 ^ d ≤ B0 := by rw [hB0]; nlinarith
  have hB2 : B0 ≤ B0 ^ 2 := by nlinarith
  have hB3 : B0 ^ 2 ≤ B0 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hB4 : B0 ^ 3 ≤ B0 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h6 : 6 * B0 ^ 3 ≤ B0 ^ 4 := by
    have : B0 ^ 4 = B0 * B0 ^ 3 := by ring
    rw [this]; exact Nat.mul_le_mul_right _ hB6
  have hmk : k ≤ n' := by omega
  have hnK : k + 1 ≤ n' + 1 := by omega
  have hsc := box_external_neighbors hB hcard hnK
  have hnm : n' + 1 - (k + 1) = m := by omega
  rw [hnm] at hsc
  have hextB : external_neighbors B ≤ B0 * m := by
    have h1 := Nat.le_add_right (external_neighbors B) ((m + 1) * E_seq (2 ^ d))
    rw [hsc] at h1
    have : B0 * m = 2 ^ d * (k + 1) * m := by rw [hB0]
    omega
  have hsum : k + 1 + d + 2 ^ d ≤ m := by omega
  apply le_antisymm
  · apply kappa_le_box (by omega) hB hcard
    omega
  · have := kappa_ge_of_capped_profile (n' := n') (k := k) (g := 2 ^ d - 1)
      (LB := external_neighbors B) hk B0
      (by omega) (by omega) (by rw [← hmdef]; omega) ?_
    · exact this
    intro r hr1 hr4
    have hr2d : 2 ^ d ≤ r := by omega
    have hrm : r ≤ m := by omega
    have hexs : ∃ V : Finset (ArrVertex (n' + 1) (k + 1)), V.card = r := by
      have hc : Fintype.card (ArrVertex (n' + 1) (k + 1)) =
          Nat.descFactorial (n' + 1) (k + 1) := card_arrVertex_eq _ _
      have hp : (n' + 1 + 1 - (k + 1)) ^ (k + 1) ≤ Nat.descFactorial (n' + 1) (k + 1) :=
        Nat.pow_sub_le_descFactorial _ _
      have hp1 : m + 1 ≤ (n' + 1 + 1 - (k + 1)) ^ (k + 1) := by
        have : n' + 1 + 1 - (k + 1) = m + 1 := by omega
        rw [this]
        calc m + 1 = (m + 1) ^ 1 := by simp
          _ ≤ (m + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
        (show r ≤ (Finset.univ : Finset (ArrVertex (n' + 1) (k + 1))).card by
          rw [Finset.card_univ, hc]; omega)
      exact ⟨S, hS⟩
    obtain ⟨V, hVr, hVe⟩ := boundary_profile_attained hexs
    rw [← hVe]
    by_cases hreq : r = 2 ^ d
    · have hslack : 2 ^ d * 2 ^ d - 2 ^ d < max 1 (d - 1) * (n' + 1 - (k + 1) + 1) := by
        rw [hnm]
        have : 1 ≤ max 1 (d - 1) := le_max_left _ _
        have h22 : 2 ^ d * 2 ^ d ≤ B0 ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul h2dB h2dB
        have h23 : 2 ^ d * 2 ^ d - 2 ^ d ≤ m := by omega
        have h24 : m + 1 ≤ max 1 (d - 1) * (m + 1) := by
          calc m + 1 = 1 * (m + 1) := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ this
        omega
      exact ((Claims.power_of_two_ladder_unconditional hnK hB hcard hslack).1 V (by omega))
    · refine set_bound (by omega) hB hcard hnK V r hVr (by omega) ?_
      rw [hnm]
      have h16 : 16 * (r * r) ≤ B0 ^ 4 := by
        have := Nat.mul_le_mul hr4 hr4
        calc 16 * (r * r) = 4 * r * (4 * r) := by ring
          _ ≤ B0 ^ 2 * B0 ^ 2 := this
          _ = B0 ^ 4 := by ring
      have hrK : 4 * (r * (k + 1)) ≤ B0 ^ 3 := by
        have := Nat.mul_le_mul hr4 hK
        calc 4 * (r * (k + 1)) = 4 * r * (k + 1) := by ring
          _ ≤ B0 ^ 2 * B0 := this
          _ = B0 ^ 3 := by ring
      have h5 : (r - 2 ^ d) * (k + 1) ≤ r * (k + 1) := Nat.mul_le_mul_right _ (by omega)
      generalize r * r = a at *
      generalize r * (k + 1) = b at *
      generalize (r - 2 ^ d) * (k + 1) = c at *
      omega

/-- `κ_g` is monotone in `g`. -/
lemma kappa_mono {n k g g' : ℕ} (h : g ≤ g') : kappa g n k ≤ kappa g' n k := by
  unfold kappa
  apply le_iInf
  intro F
  apply le_iInf
  intro hF
  have hF' : IsGExtraCut F g := ⟨hF.1, fun x hx => le_trans (by omega) (hF.2 x hx)⟩
  exact (iInf_le _ F).trans (iInf_le _ hF')

/-- Arithmetic of the plateau volume `r = 2^d − 1`. -/
lemma plateau_arith (r E' K m D X eV eB : ℕ)
    (hscV : eV + (m + 1) * D + X = r * K * m)
    (hscB : eB + (m + 1) * (E' + K) = (r + 1) * K * m)
    (hD : D ≤ E') (hXm : X ≤ m) (hXD : D = E' → X + 1 ≤ K) : eB ≤ eV := by
  rcases Nat.eq_or_lt_of_le hD with h | h
  · have := hXD h
    subst h
    nlinarith
  · have h1 : (m + 1) * (D + 1) ≤ (m + 1) * E' := Nat.mul_le_mul_left _ h
    nlinarith

end Arrangement.ExtraConnectivity
