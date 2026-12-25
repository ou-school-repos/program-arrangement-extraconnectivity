import Arrangement.LargeSlackKappa
import Arrangement.CrossCollisionsResearch
import Arrangement.Capstone
import Arrangement.EseqAttainmentResearch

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
      · rw [ite_eq_left h] at this
        rw [ite_eq_left (hiff.mpr h)]
        omega
      · rw [ite_eq_right h] at this
        rw [ite_eq_right (hiff.not.mpr h)]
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
lemma ham_set_bound {n K R0 : ℕ} (_hK : 3 ≤ K) (hR0 : R0 ≤ 2 ^ K)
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
  have hXb := cross_collisions_add_two_mul_defect_le V (R0 + 1 + t) hV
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
      rw [ite_eq_right hne] at this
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

lemma xor_pow_lt (j p : ℕ) (h : j.testBit p = true) : j ^^^ 2 ^ p < j := by
  apply Nat.lt_of_testBit p _ h
  · intro q hq
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    have : ¬ p = q := by omega
    simp [this]
  · rw [Nat.testBit_xor, Nat.testBit_two_pow_self, h]; rfl

/-- Flipping bit `p` of a vertex index moves to an adjacent embedded vertex. -/
lemma embed_adj {n k d : ℕ} (hk : d ≤ k) (hnk : k + d ≤ n) (hk0 : 0 < k) (a p : ℕ)
    (hp : p < d) (ha : a.testBit p = true) :
    arr_adjacent (embed_vertex n k d (nat_to_cube d (a ^^^ 2 ^ p)) hk hnk)
      (embed_vertex n k d (nat_to_cube d a) hk hnk) := by
  have hpk : p < k := by omega
  have hb : (a ^^^ 2 ^ p).testBit p = false := by
    rw [Nat.testBit_xor, Nat.testBit_two_pow_self, ha]; rfl
  have hne : embed_vertex n k d (nat_to_cube d (a ^^^ 2 ^ p)) hk hnk ≠
      embed_vertex n k d (nat_to_cube d a) hk hnk := by
    intro h
    have := congrFun (congrArg Subtype.val h) ⟨p, hpk⟩
    simp only [embed_vertex, embed_cube, nat_to_cube, hp, dite_true, hb, ha] at this
    simp at this
    omega
  apply adjacent_of_agree_off (⟨p, hpk⟩ : Fin k) hne
  intro r hr
  simp only [embed_vertex, embed_cube, nat_to_cube]
  by_cases hrd : r.val < d
  · have hpr : ¬ p = r.val := fun h => hr (Fin.ext h.symm)
    have heq : (a ^^^ 2 ^ p).testBit r.val = a.testBit r.val := by
      rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp [hpr]
    simp only [hrd, dite_true]
    by_cases hh : a.testBit r.val = true <;> simp [hh, heq]
  · simp [hrd]

lemma hamming_ball_reach {n k d R : ℕ} (hk : d ≤ k) (hnk : k + d ≤ n) (hk0 : 0 < k)
    (hR : R ≤ 2 ^ d) :
    ∀ j, j < R → ReachIn (hamming_ball_subset R n k d hk hnk)
      (embed_vertex n k d (nat_to_cube d 0) hk hnk)
      (embed_vertex n k d (nat_to_cube d j) hk hnk) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_cases hj0 : j = 0
    · subst hj0; exact Relation.ReflTransGen.refl
    · have hlog := Nat.testBit_log2 hj0
      have hpd : j.log2 < d := (Nat.log2_lt hj0).mpr (by omega)
      have hlt := xor_pow_lt j _ hlog
      have h1 := ih _ hlt (by omega)
      have hmemB : ∀ i, i < R →
          embed_vertex n k d (nat_to_cube d i) hk hnk ∈ hamming_ball_subset R n k d hk hnk :=
        fun i hi => Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
      exact h1.tail ⟨hmemB _ (by omega), hmemB _ hj, embed_adj hk hnk hk0 j _ hpd hlog⟩

lemma hamming_ball_connected {n k d R : ℕ} (hk : d ≤ k) (hnk : k + d ≤ n) (hk0 : 0 < k)
    (hR : R ≤ 2 ^ d) :
    ∀ x ∈ hamming_ball_subset R n k d hk hnk, ∀ y ∈ hamming_ball_subset R n k d hk hnk,
      ReachIn (hamming_ball_subset R n k d hk hnk) x y := by
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  exact (ReachIn.symm (hamming_ball_reach hk hnk hk0 hR i hi')).trans
    (hamming_ball_reach hk hnk hk0 hR j hj')

lemma hamming_ball_usedSyms_card {n k d R : ℕ} (hk : d ≤ k) (hnk : k + d ≤ n) :
    (usedSyms (hamming_ball_subset R n k d hk hnk)).card ≤ k + d := by
  classical
  have hsub : ∀ s ∈ usedSyms (hamming_ball_subset R n k d hk hnk), s.val < k + d := by
    intro s hs
    obtain ⟨v, hv, hvs⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hvs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    simp only [embed_vertex, embed_cube]
    split_ifs <;> simp <;> omega
  calc _ ≤ (Finset.range (k + d)).card := by
        apply Finset.card_le_card_of_injOn (fun s : Fin n => s.val)
        · intro s hs; exact Finset.mem_range.mpr (hsub s hs)
        · intro a _ b _ h; exact Fin.ext h
    _ = k + d := Finset.card_range _

/-- **Upper half of the large-slack sandwich.** -/
theorem kappa_le_hamming_profile {n k g : ℕ} (hk : 2 ≤ k)
    (hcond : can_embed_hypercube (g + 1) n k)
    (hn : k + bit_length g + k + g + 1 ≤ n) :
    kappa g n k ≤ (hamming_profile (g + 1) n k : ℕ∞) := by
  classical
  obtain ⟨h1, h2⟩ := hcond
  set d := bit_length (g + 1 - 1) with hd
  have hgd : bit_length (g + 1 - 1) = bit_length g := by simp
  have hk' : d ≤ k := h2
  have hnk : k + d ≤ n := by omega
  have hR : g + 1 ≤ 2 ^ d := by
    have h := Nat.lt_size_self g
    have : bit_length g = Nat.size g := rfl
    simp only [hd, hgd, this]
    omega
  have hcard := hamming_ball_card (R := g + 1) hk' hnk rfl
  have hconn := hamming_ball_connected (R := g + 1) hk' hnk (by omega) hR
  have hu := hamming_ball_usedSyms_card (R := g + 1) hk' hnk
  have hcut := boundary_isGExtraCut_of_connected (g := g) hk hconn hcard (by omega)
  have hext := hamming_ball_eval (R := g + 1) hk' hnk rfl
    (hb_cross_collisions_closed (g + 1) (by omega) d rfl hk' hnk)
  have := kappa_le_of_isGExtraCut hcut
  rw [card_boundary] at this
  unfold hamming_profile
  rw [hext] at this
  exact this

/-- **Large-slack sandwich (paper Pillar 1, Theorem 2).** For `g + 1 ≤ 2^K`, `g + 1 ≠ 2^K − 1`
(`K = k+1`, `k ≥ 2`) and slack `m ≥ ((g+1)K)^4`:
`Φ(g+1) ≤ κ_g ≤ H(g+1) ≤ Φ(g+1) + E(g+1) + (g+1)g`, where `H` is the Hamming-ball value. -/
theorem kappa_sandwich_large_slack {n' k g : ℕ} (hk : 2 ≤ k) (hg : g + 1 ≤ 2 ^ (k + 1))
    (hne : g + 1 ≠ 2 ^ (k + 1) - 1) (hm : ((g + 1) * (k + 1)) ^ 4 ≤ n' - k) :
    (boundary_profile (g + 1) (n' + 1) (k + 1) : ℕ∞) ≤ kappa g (n' + 1) (k + 1) ∧
    kappa g (n' + 1) (k + 1) ≤ (hamming_profile (g + 1) (n' + 1) (k + 1) : ℕ∞) ∧
    hamming_profile (g + 1) (n' + 1) (k + 1) ≤
      boundary_profile (g + 1) (n' + 1) (k + 1) + sandwich_error (g + 1) := by
  have hlow := kappa_ge_boundary_profile hk hg hne hm
  have hbl : bit_length g ≤ k + 1 := by
    unfold bit_length
    rw [Nat.size_le]
    omega
  have hB : (g + 1) * (k + 1) ≤ ((g + 1) * (k + 1)) ^ 4 := by
    have : 1 ≤ (g + 1) * (k + 1) := by nlinarith
    exact Nat.le_self_pow (by norm_num) _
  have hRK : g + 1 ≤ (g + 1) * (k + 1) := by nlinarith
  have hKR : k + 1 ≤ (g + 1) * (k + 1) := by nlinarith
  have hb3 : 3 * ((g + 1) * (k + 1)) ≤ ((g + 1) * (k + 1)) ^ 4 := by
    have h3 : 3 ≤ (g + 1) * (k + 1) := by nlinarith
    have : 1 ≤ ((g + 1) * (k + 1)) ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc 3 * ((g + 1) * (k + 1)) ≤ ((g + 1) * (k + 1)) * ((g + 1) * (k + 1)) := by nlinarith
      _ ≤ ((g + 1) * (k + 1)) ^ 4 := by
        calc _ ≤ ((g + 1) * (k + 1)) * ((g + 1) * (k + 1)) ^ 3 := by nlinarith
          _ = _ := by ring
  have hcond : can_embed_hypercube (g + 1) (n' + 1) (k + 1) := by
    have hbl' : bit_length (g + 1 - 1) ≤ k + 1 := by simpa using hbl
    exact ⟨by omega, hbl'⟩
  have hup := kappa_le_hamming_profile (n := n' + 1) (k := k + 1) (g := g) (by omega) hcond
    (by omega)
  have hsand := arrangement_boundary_sandwich (g + 1) (n' + 1) (k + 1) hcond
  exact ⟨hlow, hup, hsand.2.1⟩

/-- **Cube-closure plateau.** `κ_{2^K−2} = κ_{2^K−1} = |∂Q_K|` at large slack, given that
maximum-defect `(2^K−1)`-sets have at most `K−1` cross-collisions. -/
theorem kappa_plateau {n' k : ℕ} (hk : 2 ≤ k)
    {B : Finset (ArrVertex (n' + 1) (k + 1))} (hB : Claims.PaperLevel.IsBox (k + 1) B)
    (hcard : B.card = 2 ^ (k + 1)) (hm : (2 ^ (k + 1) * (k + 1)) ^ 4 ≤ n' - k)
    (hX : ∀ W : Finset (ArrVertex (n' + 1) (k + 1)), W.card = 2 ^ (k + 1) - 1 →
      DefectVal (2 ^ (k + 1) - 1) W = E_seq (2 ^ (k + 1) - 1) → cross_collisions W ≤ k) :
    kappa (2 ^ (k + 1) - 2) (n' + 1) (k + 1) = (external_neighbors B : ℕ∞) := by
  classical
  have hex := kappa_pow_two_exact hk (by omega : 1 ≤ k + 1) hB hcard hm
  apply le_antisymm
  · exact (kappa_mono (by omega : 2 ^ (k + 1) - 2 ≤ 2 ^ (k + 1) - 1)).trans hex.le
  · have hprofB := box_profile_ge hk (by omega : 1 ≤ k + 1) hB hcard hm
    set B0 := 2 ^ (k + 1) * (k + 1) with hB0
    set m := n' - k with hmdef
    clear_value B0 m
    have h2d : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hB6 : 6 ≤ B0 := by rw [hB0]; nlinarith
    have hB2 : B0 ≤ B0 ^ 2 := by nlinarith
    have hB23 : B0 ^ 2 ≤ B0 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have hB34 : B0 ^ 3 ≤ B0 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have hext : external_neighbors B ≤ B0 * m := by
      have hnK : k + 1 ≤ n' + 1 := by omega
      have hsc := box_external_neighbors hB hcard hnK
      have hnm : n' + 1 - (k + 1) = m := by omega
      rw [hnm] at hsc
      have h1 := Nat.le_add_right (external_neighbors B) ((m + 1) * E_seq (2 ^ (k + 1)))
      rw [hsc] at h1
      have : B0 * m = 2 ^ (k + 1) * (k + 1) * m := by rw [hB0]
      omega
    have h2K : 2 ^ (k + 1) ≤ B0 := by rw [hB0]; nlinarith
    refine (kappa_ge_of_capped_profile (n' := n') (k := k) (g := 2 ^ (k + 1) - 2)
      (LB := external_neighbors B) hk B0 (by omega) (by omega)
      (by rw [← hmdef]; omega) ?_)
    intro r hr1 hr4
    by_cases hr : 2 ^ (k + 1) ≤ r
    · exact hprofB r hr hr4
    · have hreq : r = 2 ^ (k + 1) - 1 := by omega
      subst hreq
      obtain ⟨V, hVr, hVe⟩ := boundary_profile_attained
        (exists_card_le_slack (r := 2 ^ (k + 1) - 1) (n' := n') (k := k) (by omega) (by omega))
      rw [← hVe]
      have hnK : k + 1 ≤ n' + 1 := by omega
      have hscV := score_identity V hVr hnK
      have hscB := box_external_neighbors hB hcard hnK
      have hnm : n' + 1 - (k + 1) = m := by omega
      rw [hnm] at hscV hscB
      have hXq := cross_collisions_add_two_mul_defect_le V (2 ^ (k + 1) - 1) hVr
      have hDle : DefectVal (2 ^ (k + 1) - 1) V ≤ E_seq (2 ^ (k + 1) - 1) := by
        have := defect_le_E V
        unfold Claims.PaperLevel.defect at this
        unfold DefectVal
        rw [hVr] at this
        exact this
      have hE : E_seq (2 ^ (k + 1)) = E_seq (2 ^ (k + 1) - 1) + (k + 1) := by
        have h1 : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by omega
        conv_lhs => rw [h1]
        simp only [E_seq]
        rw [popcount_two_pow_sub_one]
      rw [hE] at hscB
      have hr2 : (2 ^ (k + 1) - 1) * (2 ^ (k + 1) - 1) ≤ m := by
        have : 2 ^ (k + 1) - 1 ≤ B0 := by omega
        have h4 : B0 * B0 ≤ B0 ^ 4 := by nlinarith
        nlinarith
      have hXr : cross_collisions V ≤ (2 ^ (k + 1) - 1) * (2 ^ (k + 1) - 1) := by omega
      have := plateau_arith (2 ^ (k + 1) - 1) (E_seq (2 ^ (k + 1) - 1)) (k + 1) m (DefectVal (2 ^ (k + 1) - 1) V)
        (cross_collisions V) (external_neighbors V) (external_neighbors B) ?_ ?_ ?_ ?_ ?_
      · exact this
      · unfold DefectVal at *; exact hscV
      · have : 2 ^ (k + 1) - 1 + 1 = 2 ^ (k + 1) := by omega
        rw [this]; exact hscB
      · exact hDle
      · omega
      · intro hD
        have := hX V hVr hD
        omega


/-- A `d`-box exists in `A(n,K)` whenever `d ≤ K` and `K + d ≤ n`: the Hamming ball `HB_{2^d}`. -/
lemma exists_box {n K d : ℕ} (hdK : d ≤ K) (hnK : K + d ≤ n) :
    ∃ B : Finset (ArrVertex n K), Claims.PaperLevel.IsBox d B ∧ B.card = 2 ^ d := by
  have hcard := hamming_ball_card_fixed_d (R := 2 ^ d) le_rfl hdK hnK
  have hroots := hb_sum_unique_roots_fixed_d (n := n) (k := K) (d := d) (2 ^ d) le_rfl hdK hnK
  refine ⟨_, ?_, hcard⟩
  refine ((Arrangement.power_of_two_fracture_gap n K d _ hcard).1).mp ?_
  unfold Claims.PaperLevel.defect
  rw [hcard]
  omega

/-- **Witness-free exact `κ_{2^d−1}`.** For `1 ≤ d ≤ K = k+1` and `m ≥ (2^d K)^4`,
`κ_{2^d−1}(A(n'+1,K)) = 2^d·K·m − (m+1)·E(2^d)`. -/
theorem kappa_pow_two_closed {n' k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (hdK : d ≤ k + 1)
    (hm : (2 ^ d * (k + 1)) ^ 4 ≤ n' - k) :
    kappa (2 ^ d - 1) (n' + 1) (k + 1) =
      ((2 ^ d * (k + 1) * (n' - k) - (n' - k + 1) * E_seq (2 ^ d) : ℕ) : ℕ∞) := by
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hdlt : d < 2 ^ d := Nat.lt_two_pow_self
  have hB6 : 6 ≤ 2 ^ d * (k + 1) := by nlinarith
  have hbig : 3 * (2 ^ d * (k + 1)) ≤ (2 ^ d * (k + 1)) ^ 4 := by
    have h1 : 2 ^ d * (k + 1) ≤ (2 ^ d * (k + 1)) ^ 2 := by nlinarith
    have h2 : (2 ^ d * (k + 1)) ^ 2 ≤ (2 ^ d * (k + 1)) ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h2B : 2 ^ d ≤ 2 ^ d * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hKd : k + 1 + d ≤ n' + 1 := by omega
  obtain ⟨B, hB, hcard⟩ := exists_box (n := n' + 1) (K := k + 1) hdK hKd
  rw [kappa_pow_two_exact hk hd hB hcard hm]
  have hsc := box_external_neighbors hB hcard (by omega : k + 1 ≤ n' + 1)
  have hnm : n' + 1 - (k + 1) = n' - k := by omega
  rw [hnm] at hsc
  congr 1
  omega

end Arrangement.ExtraConnectivity
