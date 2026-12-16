import Arrangement.LargeSlackKappa
import Arrangement.CrossCollisionsResearch
import Arrangement.Capstone

namespace Arrangement.ExtraConnectivity

open Arrangement Arrangement.StarCut Finset

/-- Arithmetic core of the Hamming-ball comparison. -/
lemma ham_arith (R0 E p K m t X U eV : ℕ)
    (hscV : eV + (m + 1) * ((R0 + 1 + t) * K - U) + X = (R0 + 1 + t) * K * m)
    (hUle : U ≤ (R0 + 1 + t) * K) (hlow : (R0 + 1) * K ≤ U + E + p)
    (hp : p + 1 ≤ K) (hE : E ≤ R0 * K) (hX : X ≤ (R0 + 1 + t) * (R0 + 1 + t))
    (hbig : p + t * K + E + (R0 + 1 + t) * (R0 + 1 + t) ≤ m) :
    (R0 * K - E) * m ≤ eV := by
  obtain ⟨D, hD⟩ : ∃ D, D = (R0 + 1 + t) * K - U := ⟨_, rfl⟩
  rw [← hD] at hscV
  have hDU : U + D = (R0 + 1 + t) * K := by omega
  have hD2 : D ≤ t * K + E + p := by nlinarith
  obtain ⟨F, hF⟩ : ∃ F, R0 * K = E + F := ⟨R0 * K - E, by omega⟩
  have hF' : R0 * K - E = F := by omega
  rw [hF']
  have h1 := Nat.mul_le_mul_left (m + 1) hD2
  nlinarith

/-- `popcount x ≤ K` for `x < 2^K`, with a gap of one unless `x = 2^K − 1`. -/
lemma popcount_lt_pow (K : ℕ) : ∀ x, x < 2 ^ K →
    popcount x + (if x = 2 ^ K - 1 then 0 else 1) ≤ K := by
  induction K with
  | zero =>
    intro x hx
    have : x = 0 := by simpa using hx
    subst this; simp [popcount]
  | succ K ih =>
    intro x hx
    by_cases hlow : x < 2 ^ K
    · have := ih x hlow
      have hne : x ≠ 2 ^ (K + 1) - 1 := by
        have : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
        have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
        omega
      simp only [hne, ite_false]
      split_ifs at this <;> omega
    · push Not at hlow
      obtain ⟨y, rfl⟩ : ∃ y, x = 2 ^ K + y := ⟨x - 2 ^ K, by omega⟩
      have hy : y < 2 ^ K := by
        have : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
        omega
      rw [popcount_two_pow_add hy]
      have := ih y hy
      have hiff : (2 ^ K + y = 2 ^ (K + 1) - 1) ↔ (y = 2 ^ K - 1) := by
        have : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
        have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
        omega
      by_cases h : y = 2 ^ K - 1
      · rw [if_pos h] at this
        rw [if_pos (hiff.mpr h)]
        omega
      · rw [if_neg h] at this
        rw [if_neg (hiff.not.mpr h)]
        omega

lemma E_seq_le_mul (K : ℕ) : ∀ R, R ≤ 2 ^ K → E_seq R ≤ R * K := by
  intro R
  induction R with
  | zero => intro _; simp [E_seq]
  | succ R ih =>
    intro hR
    have h1 := ih (by omega)
    have h2 := popcount_lt_pow K R (by omega)
    simp only [E_seq]
    split_ifs at h2 <;> nlinarith

/-- Per-set bound: any `V` larger than `R0` has boundary at least the Hamming value at `R0`. -/
lemma ham_set_bound {n K R0 : ℕ} (hK : 3 ≤ K) (hR0 : R0 ≤ 2 ^ K)
    (hp : popcount R0 + 1 ≤ K) (hnK : K ≤ n) (V : Finset (ArrVertex n K)) (r : ℕ)
    (hV : V.card = r) (hr : R0 + 1 ≤ r)
    (hbig : popcount R0 + (r - R0 - 1) * K + E_seq R0 + r * r ≤ n - K) :
    hamming_profile R0 n K ≤ external_neighbors V := by
  obtain ⟨t, rfl⟩ : ∃ t, r = R0 + 1 + t := ⟨r - R0 - 1, by omega⟩
  have hbig' : popcount R0 + t * K + E_seq R0 + (R0 + 1 + t) * (R0 + 1 + t) ≤ n - K := by
    have : R0 + 1 + t - R0 - 1 = t := by omega
    rwa [this] at hbig
  have hscV := score_identity V hV hnK
  obtain ⟨S0, hS0sub, hS0card⟩ := Finset.exists_subset_card_eq
    (show R0 + 1 ≤ V.card by omega)
  have hlow := sum_unique_roots_lower_bound (R0 + 1) S0 hS0card
  have hmono := sum_unique_roots_mono hS0sub
  have hUle := sum_unique_roots_le_rk (R0 + 1 + t) V hV
  have hXb := Claims.collisions_add_two_defect_le V hV
  have hXb' : cross_collisions V ≤ (R0 + 1 + t) * (R0 + 1 + t) := by
    have : cross_collisions V ≤ (R0 + 1 + t) * (R0 + 1 + t) - (R0 + 1 + t) := by omega
    omega
  have hE : E_seq R0 ≤ R0 * K := E_seq_le_mul K R0 hR0
  have hES : E_seq (R0 + 1) = E_seq R0 + popcount R0 := rfl
  have h1 : (R0 + 1) * K ≤ sum_unique_roots V + E_seq R0 + popcount R0 := by
    have : (R0 + 1) * K ≤ sum_unique_roots S0 + E_seq (R0 + 1) := by omega
    omega
  have key := ham_arith R0 (E_seq R0) (popcount R0) K (n - K) t (cross_collisions V)
    (sum_unique_roots V) (external_neighbors V) hscV hUle h1 hp hE hXb' hbig'
  unfold hamming_profile
  omega

lemma exists_card_le_slack {n' k r : ℕ} (hkn : k ≤ n') (hr : r ≤ n' - k) :
    ∃ V : Finset (ArrVertex (n' + 1) (k + 1)), V.card = r := by
  classical
  have hc : Fintype.card (ArrVertex (n' + 1) (k + 1)) =
      Nat.descFactorial (n' + 1) (k + 1) := card_arrVertex_eq _ _
  have hp : (n' + 1 + 1 - (k + 1)) ^ (k + 1) ≤ Nat.descFactorial (n' + 1) (k + 1) :=
    Nat.pow_sub_le_descFactorial _ _
  have hp1 : n' - k + 1 ≤ (n' + 1 + 1 - (k + 1)) ^ (k + 1) := by
    have : n' + 1 + 1 - (k + 1) = (n' - k) + 1 := by omega
    rw [this]
    calc n' - k + 1 = (n' - k + 1) ^ 1 := by simp
      _ ≤ (n' - k + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (show r ≤ (Finset.univ : Finset (ArrVertex (n' + 1) (k + 1))).card by
      rw [Finset.card_univ, hc]; omega)
  exact ⟨S, hS⟩

lemma popcount_pow_two (K : ℕ) : popcount (2 ^ K) = 1 := by
  have h := popcount_two_pow_add (j := K) (m := 0) (by positivity)
  have h0 : popcount 0 = 0 := by unfold popcount; simp
  rw [add_zero, h0] at h
  simpa using h

/-- **Lower half of the large-slack sandwich.** For `g+1 ≤ 2^K`, `g+1 ≠ 2^K − 1`, the
`g`-extra connectivity is at least the minimum boundary of a `(g+1)`-set. -/
theorem kappa_ge_boundary_profile {n' k g : ℕ} (hk : 2 ≤ k) (hg : g + 1 ≤ 2 ^ (k + 1))
    (hne : g + 1 ≠ 2 ^ (k + 1) - 1) (hm : ((g + 1) * (k + 1)) ^ 4 ≤ n' - k) :
    (boundary_profile (g + 1) (n' + 1) (k + 1) : ℕ∞) ≤ kappa g (n' + 1) (k + 1) := by
  classical
  set B0 := (g + 1) * (k + 1) with hB0
  set m := n' - k with hmdef
  clear_value B0 m
  have hK3 : 3 ≤ k + 1 := by omega
  have hB3 : 3 ≤ B0 := by rw [hB0]; nlinarith
  have hKB : k + 1 ≤ B0 := by rw [hB0]; nlinarith
  have hRB : g + 1 ≤ B0 := by rw [hB0]; nlinarith
  have hB2 : B0 ≤ B0 ^ 2 := by nlinarith
  have hB2' : 3 * B0 ≤ B0 ^ 2 := by nlinarith
  have hB23 : B0 ^ 2 ≤ B0 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 3 * B0 ^ 3 ≤ B0 ^ 4 := by
    have : B0 ^ 4 = B0 * B0 ^ 3 := by ring
    rw [this]; exact Nat.mul_le_mul_right _ hB3
  have hnK : k + 1 ≤ n' + 1 := by omega
  have hcond : can_embed_hypercube (g + 1) (n' + 1) (k + 1) := by
    have hbl : bit_length (g + 1 - 1) ≤ k + 1 := by
      unfold bit_length
      rw [Nat.size_le]
      omega
    refine ⟨?_, hbl⟩
    omega
  have hsand := arrangement_boundary_sandwich (g + 1) (n' + 1) (k + 1) hcond
  have hpop : popcount (g + 1) + 1 ≤ k + 1 := by
    by_cases hlt : g + 1 < 2 ^ (k + 1)
    · have := popcount_lt_pow (k + 1) (g + 1) hlt
      rw [if_neg hne] at this
      exact this
    · have : g + 1 = 2 ^ (k + 1) := by omega
      rw [this, popcount_pow_two]; omega
  have hham_le : hamming_profile (g + 1) (n' + 1) (k + 1) ≤ B0 * m := by
    unfold hamming_profile
    have : n' + 1 - (k + 1) = m := by omega
    rw [this, hB0]
    calc _ ≤ ((g + 1) * (k + 1) - E_seq (g + 1)) * m := Nat.sub_le _ _
      _ ≤ (g + 1) * (k + 1) * m := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hnm : n' + 1 - (k + 1) = m := by omega
  refine kappa_ge_of_capped_profile (n' := n') (k := k) (g := g) (LB := boundary_profile (g + 1) (n' + 1) (k + 1))
    hk B0 (by omega) (by omega) (by rw [← hmdef]; omega) ?_
  intro r hr1 hr4
  by_cases hreq : r = g + 1
  · rw [hreq]
  · have hrm : r ≤ m := by omega
    obtain ⟨V, hVr, hVe⟩ := boundary_profile_attained (exists_card_le_slack (r := r) (n' := n') (k := k) (by omega) (by omega))
    rw [← hVe]
    refine hsand.1.trans (Nat.le_trans ?_ (ham_set_bound (by omega) hg hpop hnK V r hVr (by omega) ?_))
    · exact le_refl _
    · rw [hnm]
      have h16 : 16 * (r * r) ≤ B0 ^ 4 := by
        have := Nat.mul_le_mul hr4 hr4
        calc 16 * (r * r) = 4 * r * (4 * r) := by ring
          _ ≤ B0 ^ 2 * B0 ^ 2 := this
          _ = B0 ^ 4 := by ring
      have hrK : 4 * (r * (k + 1)) ≤ B0 ^ 3 := by
        have := Nat.mul_le_mul hr4 hKB
        calc 4 * (r * (k + 1)) = 4 * r * (k + 1) := by ring
          _ ≤ B0 ^ 2 * B0 := this
          _ = B0 ^ 3 := by ring
      have h5 : (r - (g + 1) - 1) * (k + 1) ≤ r * (k + 1) := Nat.mul_le_mul_right _ (by omega)
      have hE : E_seq (g + 1) ≤ B0 := by
        have := E_seq_le_mul (k + 1) (g + 1) hg
        rw [hB0]; exact this
      generalize r * r = a at *
      generalize r * (k + 1) = b at *
      generalize (r - (g + 1) - 1) * (k + 1) = c at *
      omega

end Arrangement.ExtraConnectivity
