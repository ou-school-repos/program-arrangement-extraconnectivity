import Arrangement.EdgeThirdWindow
import Arrangement.EdgeProfile2m3

/-!
# The fourth window: `λ_(m+4)(A(n,k))`

`λ_(m+4)(A(k+m, k)) = (m+1)(k-1)m + 4km - 20` for all `k ≥ 2` and `m ≥ 4`.
The extremal set is a full line together with four words of a second line.
The proof follows the third window; the new input is the exact edge bound at
`2m+3` words.
-/

set_option autoImplicit false

namespace Arrangement.EdgeConnectivity

open Finset Relation

/-- A set of at most `m + 4` words of `A(n,k)` keeps `(k-1)m` outside edges per word. -/
lemma fourth_light {m k n : ℕ} (hm : 4 ≤ m) (hn : n = m + k) (hk : 1 ≤ k)
    (U : Finset (ArrVertex n k)) (hU : U.card ≤ m + 4) :
    U.card * ((k - 1) * m) ≤ (edgeBdry U).card := by
  subst hn
  have h := Arrangement.EdgeSmall.card_edgeBdry_add_profile (m := m) U (by omega)
  have hp : Arrangement.EdgeSmall.profile m U.card ≤ U.card * m := by
    unfold Arrangement.EdgeSmall.profile
    split
    · rcases Nat.eq_zero_or_pos U.card with h0 | h0
      · simp [h0]
      · exact Nat.mul_le_mul_left _ (by omega)
    · have : U.card = m + 2 ∨ U.card = m + 3 ∨ U.card = m + 4 := by omega
      rcases this with e | e | e
      · rw [e, show m + 2 - m = 2 by omega]
        norm_num
        nlinarith
      · rw [e, show m + 3 - m = 3 by omega]
        norm_num
        nlinarith
      · rw [e, show m + 4 - m = 4 by omega]
        norm_num
        nlinarith
  have e : U.card * (k * m) = U.card * ((k - 1) * m) + U.card * m := by
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  omega

lemma fourth_window_two (m : ℕ) (hm : 4 ≤ m) (S : Finset (ArrVertex (2 + m) 2))
    (hlo : m + 5 ≤ S.card) (hhalf : 2 * S.card ≤ (2 + m) * (m + 1)) :
    (m + 1) * m + 8 * m - 20 ≤ (edgeBdry S).card := by
  have hlt : S.card < (2 + m) * (2 + m - 1) := by
    rw [show 2 + m - 1 = m + 1 by omega]
    have : 0 < (2 + m) * (m + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have h := (Arrangement.A2Profile.edge_profile (n := 2 + m) (by omega) S.card hlt).2
    ⟨S, rfl, rfl⟩
  set R := S.card with hR
  set q := R / (m + 1) with hq
  set t := R % (m + 1) with ht
  have hdm : (m + 1) * q + t = R := Nat.div_add_mod R (m + 1)
  have htlt : t < m + 1 := Nat.mod_lt _ (by omega)
  have hprof : Arrangement.A2Profile.profile (2 + m) R =
      Arrangement.A2Profile.gq ((m : ℤ) + 2) q t := by
    rw [Arrangement.A2Profile.profile_eq (2 + m) R (by omega) q t (by positivity)
      (by positivity) (by push_cast; omega) (by
        push_cast
        have : ((m : ℤ) + 1) * q + t = R := by exact_mod_cast hdm
        linear_combination this)]
    congr 1
    push_cast
    ring
  rw [hprof] at h
  have hq1 : 1 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le (by omega)]
    omega
  have hq2 : 2 * q ≤ m + 2 := by
    by_contra hc
    have : (m + 3) * (m + 1) ≤ 2 * q * (m + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hR' : (R : ℤ) = ((m : ℤ) + 1) * q + t := by exact_mod_cast hdm.symm
  have key : ((m : ℤ) + 1) * m + 8 * m - 20 ≤
      2 * (((2 + m : ℕ) : ℤ) - 1) * R - Arrangement.A2Profile.gq ((m : ℤ) + 2) q t := by
    have hid : 2 * (((2 + m : ℕ) : ℤ) - 1) * R - Arrangement.A2Profile.gq ((m : ℤ) + 2) q t =
        (q : ℤ) * m * (m + 2 - q) + t * (2 * m + 3 - 2 * q - t) - 2 * min (t : ℤ) (m + 1 - q) := by
      unfold Arrangement.A2Profile.gq
      rw [hR', show (m : ℤ) + 2 - 1 - q = m + 1 - q by ring]
      push_cast
      ring
    rw [hid]
    have a1 : (1 : ℤ) ≤ q := by exact_mod_cast hq1
    have a2 : 2 * (q : ℤ) ≤ m + 2 := by exact_mod_cast hq2
    have a3 : (t : ℤ) ≤ m := by exact_mod_cast (show t ≤ m by omega)
    have a4 : (0 : ℤ) ≤ t := by positivity
    have a5 : (4 : ℤ) ≤ m := by exact_mod_cast hm
    rcases eq_or_lt_of_le a1 with hq' | hq'
    · have ht4 : (4 : ℤ) ≤ t := by
        have e : q = 1 := by exact_mod_cast hq'.symm
        rw [e] at hdm
        exact_mod_cast (show 4 ≤ t by omega)
      rw [← hq', min_eq_left (by omega)]
      rcases eq_or_lt_of_le ht4 with h2 | h2
      · rw [← h2]; nlinarith
      · nlinarith [mul_nonneg (show (0 : ℤ) ≤ t - 4 by omega)
          (show (0 : ℤ) ≤ 2 * m - 5 - t by omega)]
    · have hqm : (q : ℤ) ≤ m := by omega
      -- The second factor is at least `2`, else `S` would exceed half of the graph.
      have hf : (2 : ℤ) ≤ 2 * m + 3 - 2 * q - t := by
        by_contra hc
        have e1 : (t : ℤ) = m := by omega
        have e2 : 2 * (q : ℤ) = m + 2 := by omega
        have e1' : t = m := by exact_mod_cast e1
        have e2' : 2 * q = m + 2 := by exact_mod_cast e2
        have : 2 * R = (2 + m) * (m + 1) + 2 * m := by
          rw [← hdm, e1', show 2 * ((m + 1) * q + m) = (m + 1) * (2 * q) + 2 * m by ring, e2']
          ring
        omega
      have c1 : 2 * (t : ℤ) ≤ t * (2 * m + 3 - 2 * q - t) := by
        have := mul_le_mul_of_nonneg_left hf a4
        linarith
      have c2 : min (t : ℤ) (m + 1 - q) ≤ t := min_le_left _ _
      have c3 : 2 * (m : ℤ) * m ≤ q * m * (m + 2 - q) := by
        nlinarith [mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ q - 2 by omega)
          (show (0 : ℤ) ≤ m - q by omega)) (show (0 : ℤ) ≤ m by omega)]
      have c4 : (0 : ℤ) ≤ ((m : ℤ) - 4) * (m - 5) := by
        rcases eq_or_lt_of_le a5 with h2 | h2
        · rw [← h2]; norm_num
        · exact mul_nonneg (by omega) (by omega)
      nlinarith
  have : (((m + 1) * m + 8 * m - 20 : ℕ) : ℤ) ≤ (edgeBdry S).card := by
    rw [Nat.cast_sub (by nlinarith)]
    push_cast
    push_cast at key h
    omega
  exact_mod_cast this

/-! ## Inductive step -/

private lemma desc_three' (a k : ℕ) (hk : 3 ≤ k) :
    (a + 2) * (a + 1) * a ≤ (a + k - 1).descFactorial k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show a + 3 - 1 = a + 2 by omega]
    simp [Nat.descFactorial_succ]
    nlinarith
  | succ k hk ih =>
    refine ih.trans ?_
    rw [show a + (k + 1) - 1 = (a + k - 1) + 1 by omega, Nat.succ_descFactorial_succ]
    exact Nat.le_mul_of_pos_left _ (by omega)

set_option maxHeartbeats 1000000 in
-- One induction step with all heavy/middle/light cases; the context is large.
/-- The induction step when some first-coordinate slice has at least `m + 5` words. -/
lemma fourth_window_step (m k' : ℕ) (hm : 4 ≤ m) (hk' : 2 ≤ k')
    (ih : ∀ T : Finset (ArrVertex (k' + m) k'), m + 5 ≤ T.card →
      2 * T.card ≤ (k' + m).descFactorial k' →
      (m + 1) * ((k' - 1) * m) + 4 * (k' * m) - 20 ≤ (edgeBdry T).card)
    (S : Finset (ArrVertex (k' + m + 1) (k' + 1)))
    (hhalf : 2 * S.card ≤ (k' + m + 1) * (k' + m).descFactorial k')
    (hbig : ∃ s, m + 5 ≤ (sliceAt0 S s).card) :
    (m + 1) * (k' * m) + 4 * ((k' + 1) * m) - 20 ≤ (edgeBdry S).card := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k' = j + 2 := ⟨k' - 2, by omega⟩
  generalize hn' : j + 2 + m = n' at S ih hhalf hbig
  set N := Fintype.card (ArrVertex n' (j + 2)) with hN
  have hNd : N = n'.descFactorial (j + 2) := card_arrVertex _ _
  rw [← hNd] at hhalf ih
  have hNbig : n' * (n' - 1) ≤ N := by
    rw [hNd]
    exact descFactorial_ge_top_two n' (j + 2) (by omega) (by omega)
  have hNpair : (j + 2 + m) * (j + 1 + m) ≤ N := by
    rw [show j + 2 + m = n' by omega, show j + 1 + m = n' - 1 by omega]
    exact hNbig
  have hN2 : 2 * m + 9 ≤ N :=
    le_trans (by nlinarith) (le_trans (Nat.mul_le_mul (show m + 2 ≤ j + 2 + m by omega)
      (show m + 1 ≤ j + 1 + m by omega)) hNpair)
  set q : Fin (n' + 1) → ℕ := fun s => (sliceAt0 S s).card with hq
  have hsumq : ∑ s, q s = S.card := card_sliceAt0_sum S
  have hqN : ∀ s, q s ≤ N := fun s => card_le_univ _
  -- The target, split as one smaller instance plus `m (m + 5)`.
  set T1 := (m + 1) * ((j + 1) * m) + 4 * ((j + 2) * m) - 20 with hT1
  have h6 : 20 ≤ 4 * ((j + 2) * m) := by
    have : 2 * 4 ≤ (j + 2) * m := Nat.mul_le_mul (by omega) hm
    omega
  have hgoal : (m + 1) * ((j + 2) * m) + 4 * ((j + 2 + 1) * m) - 20 = T1 + m * (m + 5) := by
    have e : (m + 1) * ((j + 2) * m) + 4 * ((j + 2 + 1) * m) =
        (m + 1) * ((j + 1) * m) + 4 * ((j + 2) * m) + m * (m + 5) := by ring
    omega
  rw [hgoal]
  set H := univ.filter fun s => N ≤ q s + (m + 4) with hHdef
  set L := univ.filter fun s => q s ≤ m + 4 with hLdef
  set M := univ.filter fun s => m + 5 ≤ q s ∧ q s + (m + 5) ≤ N with hMdef
  have memH : ∀ s, s ∈ H ↔ N ≤ q s + (m + 4) := fun s => by simp [hHdef]
  have memL : ∀ s, s ∈ L ↔ q s ≤ m + 4 := fun s => by simp [hLdef]
  have memM : ∀ s, s ∈ M ↔ m + 5 ≤ q s ∧ q s + (m + 5) ≤ N := fun s => by simp [hMdef]
  have dHL : Disjoint H L := disjoint_left.mpr fun s h1 h2 => by
    rw [memH] at h1; rw [memL] at h2; omega
  have dML : Disjoint M L := disjoint_left.mpr fun s h1 h2 => by
    rw [memM] at h1; rw [memL] at h2; omega
  have dMH : Disjoint M H := disjoint_left.mpr fun s h1 h2 => by
    rw [memM] at h1; rw [memH] at h2; omega
  have hcount : M.card + H.card + L.card = n' + 1 := by
    have hu : M ∪ H ∪ L = univ := by
      ext s
      simp only [mem_union, memH, memL, memM, mem_univ, iff_true]
      omega
    rw [← card_union_of_disjoint dMH,
      ← card_union_of_disjoint (disjoint_union_left.mpr ⟨dML, dHL⟩), hu, card_univ,
      Fintype.card_fin]
  have hMH : 1 ≤ M.card + H.card := by
    obtain ⟨s, hs⟩ := hbig
    have : s ∈ M ∨ s ∈ H := by
      rw [memM, memH]; change m + 5 ≤ q s at hs; omega
    rcases this with h | h
    · have := card_pos.mpr ⟨s, h⟩; omega
    · have := card_pos.mpr ⟨s, h⟩; omega
  -- In-slice bounds.
  have hc1 : (j + 1) * m ≥ 1 := Nat.mul_pos (by omega) (by omega)
  have light : ∀ T : Finset (ArrVertex n' (j + 2)), T.card ≤ m + 4 →
      T.card * ((j + 1) * m) ≤ (edgeBdry T).card := fun T hT =>
    fourth_light (k := j + 2) hm (by omega) (by omega) T hT
  have inL : ∀ s ∈ L, q s * ((j + 1) * m) ≤ (edgeBdry (sliceAt0 S s)).card :=
    fun s hs => light _ ((memL s).mp hs)
  have inH : ∀ s ∈ H, (N - q s) * ((j + 1) * m) ≤ (edgeBdry (sliceAt0 S s)).card := by
    intro s hs
    have hc : (univ \ sliceAt0 S s).card = N - q s := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
    rw [← card_edgeBdry_compl, ← hc]
    exact light _ (by rw [hc]; have := (memH s).mp hs; omega)
  have inM : ∀ s ∈ M, T1 ≤ (edgeBdry (sliceAt0 S s)).card := by
    intro s hs
    obtain ⟨h1, h2⟩ := (memM s).mp hs
    have e : j + 2 - 1 = j + 1 := rfl
    rw [e] at ih
    by_cases h : 2 * q s ≤ N
    · exact ih _ h1 h
    · have hc : (univ \ sliceAt0 S s).card = N - q s := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ]
      rw [← card_edgeBdry_compl]
      change q s + (m + 5) ≤ N at h2
      exact ih _ (by rw [hc]; omega) (by rw [hc]; omega)
  have hsplit := card_edgeBdry_eq_in_add_cross S
  have hin := card_edgeBdry_in S
  have one_le : ∀ x : ℕ, x ≤ x * ((j + 1) * m) := fun x => Nat.le_mul_of_pos_right _ hc1
  have hHle : H.card ≤ n' - 1 := by
    by_contra hcon
    have hHn : n' ≤ H.card := by omega
    have h1 : n' * (N - (m + 4)) ≤ S.card := by
      rw [← hsumq]
      calc n' * (N - (m + 4)) ≤ H.card * (N - (m + 4)) := Nat.mul_le_mul_right _ hHn
        _ = ∑ _s ∈ H, (N - (m + 4)) := by simp
        _ ≤ ∑ s ∈ H, q s := sum_le_sum fun s hs => by have := (memH s).mp hs; omega
        _ ≤ ∑ s, q s := sum_le_sum_of_subset (subset_univ _)
    have h2 : 2 * (m + 4) * n' < (n' - 1) * N := by
      have h3 : 2 * (m + 4) < (n' - 1) * (n' - 1) := by
        have : m + 1 ≤ n' - 1 := by omega
        exact lt_of_lt_of_le (by nlinarith) (Nat.mul_le_mul this this)
      calc 2 * (m + 4) * n' < (n' - 1) * (n' - 1) * n' :=
            Nat.mul_lt_mul_of_pos_right h3 (by omega)
        _ = (n' - 1) * (n' * (n' - 1)) := by ring
        _ ≤ (n' - 1) * N := Nat.mul_le_mul_left _ hNbig
    have h4 : 2 * (n' * (N - (m + 4))) ≤ (n' + 1) * N := by
      have : 2 * S.card ≤ (n' + 1) * N := hhalf
      omega
    have hmN : m + 4 ≤ N := by omega
    zify [hmN, (by omega : 1 ≤ n')] at h2 h4
    nlinarith
  have hcross := distinguished_slice_cross (show j + 2 ≤ n' by omega) S
  rw [show n' - (j + 2) = m by omega] at hcross
  have pairs := fun (A : Finset (Fin (n' + 1))) (P : Finset (Fin (n' + 1) × Fin (n' + 1)))
      (hP : P ⊆ H ×ˢ L) (hA : Disjoint A (H ∪ L)) (c : ℕ) (hc : c ≤ (j + 1) * m)
      (hH : ∀ s ∈ H, (P.filter fun x => x.1 = s).card ≤ c)
      (hL : ∀ s ∈ L, (P.filter fun x => x.2 = s).card ≤ c) =>
    card_edgeBdry_ge_pairs (show 1 ≤ n' by omega) S A H L P hP dHL hA c hH hL
      (fun s hs => le_trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hc) (inH s hs))
      (fun s hs => le_trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hc) (inL s hs))
  set F := (n' - 1).descFactorial (j + 2) with hF
  have hF2 : j = 0 → F = (m + 1) * m := by
    intro h
    subst h
    rw [hF, show n' - 1 = m + 1 by omega]
    simp [Nat.descFactorial_succ, Nat.mul_comm]
  have hF3 : 1 ≤ j → (m + 2) * (m + 1) * m ≤ F := by
    intro h
    rw [hF, show n' - 1 = m + (j + 2) - 1 by omega]
    exact desc_three' m (j + 2) (by omega)
  have hA : Disjoint M (H ∪ L) := disjoint_union_right.mpr ⟨dMH, dML⟩
  have hMsum : M.card * T1 ≤ ∑ s ∈ M, (edgeBdry (sliceAt0 S s)).card :=
    le_trans (by rw [sum_const, smul_eq_mul]) (sum_le_sum inM)
  have hMin : M.card * T1 ≤ (inSliceBdry S).card := by
    rw [hin]
    exact hMsum.trans (sum_le_sum_of_subset (subset_univ _))
  have two_pairs : j = 0 → 1 < H.card ∨ 1 < L.card → H.Nonempty → L.Nonempty →
      ∑ s ∈ M, (edgeBdry (sliceAt0 S s)).card + 2 * ((m + 1) * m) ≤ (edgeBdry S).card := by
    intro hj hbig2 ⟨h0, hh0⟩ ⟨l0, hl0⟩
    have h2c : 2 ≤ (j + 1) * m := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have two : ∃ P ⊆ H ×ˢ L, P.card = 2 ∧
        (∀ s, (P.filter fun x => x.1 = s).card ≤ 2) ∧
        (∀ s, (P.filter fun x => x.2 = s).card ≤ 2) := by
      have few : ∀ (P : Finset (Fin (n' + 1) × Fin (n' + 1))), P.card = 2 →
          ∀ f : Fin (n' + 1) × Fin (n' + 1) → Prop, ∀ [DecidablePred f],
          (P.filter f).card ≤ 2 := fun P hP f _ => (card_filter_le _ _).trans hP.le
      rcases hbig2 with h | h
      · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h
        have hc : ({(a, l0), (b, l0)} : Finset (Fin (n' + 1) × Fin (n' + 1))).card = 2 :=
          card_pair (fun e => hab (congrArg Prod.fst e))
        refine ⟨{(a, l0), (b, l0)}, ?_, hc, fun s => few _ hc _, fun s => few _ hc _⟩
        simp [insert_subset_iff, ha, hb, hl0]
      · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h
        have hc : ({(h0, a), (h0, b)} : Finset (Fin (n' + 1) × Fin (n' + 1))).card = 2 :=
          card_pair (fun e => hab (congrArg Prod.snd e))
        refine ⟨{(h0, a), (h0, b)}, ?_, hc, fun s => few _ hc _, fun s => few _ hc _⟩
        simp [insert_subset_iff, ha, hb, hh0]
    obtain ⟨P, hP, hPc, hP1, hP2⟩ := two
    have h := pairs M P hP hA 2 h2c (fun s _ => hP1 s) (fun s _ => hP2 s)
    rwa [hPc, hF2 hj] at h
  by_cases hM2 : 2 ≤ M.card
  · have h2T : 2 * T1 ≤ M.card * T1 := Nat.mul_le_mul_right _ hM2
    by_cases h23 : j = 0 ∧ m = 4
    · -- `A(7,3)`: two middle slices give `64`, four short of the target `68`.
      obtain ⟨hj, hm3⟩ := h23
      have hT18 : T1 = 32 := by rw [hT1, hj, hm3]
      have hgoal' : m * (m + 5) = 36 := by rw [hm3]
      have hn5 : n' = 6 := by omega
      have hN20 : N = 30 := by
        rw [hNd, hn5, hj]; rfl
      have hcm : (j + 1) * m = 4 := by rw [hj, hm3]
      rw [hgoal', hT18]
      by_cases hM3 : 3 ≤ M.card
      · have : 3 * T1 ≤ M.card * T1 := Nat.mul_le_mul_right _ hM3
        omega
      have hMc : M.card = 2 := by omega
      by_cases hH0 : H.card = 0
      · obtain ⟨a, b, hab, hMab⟩ := card_eq_two.mp hMc
        wlog hqab : q b ≤ q a generalizing a b
        · exact this b a hab.symm (by rw [hMab, pair_comm]) (by omega)
        have haM : a ∈ M := by rw [hMab]; exact mem_insert_self _ _
        have hbM : b ∈ M := by rw [hMab]; exact mem_insert_of_mem (mem_singleton_self _)
        have hu : univ.erase a = insert b L := by
          ext s
          rw [mem_erase, mem_insert]
          constructor
          · rintro ⟨hsa, _⟩
            by_cases hsb : s = b
            · exact Or.inl hsb
            have h1 : s ∉ M := by rw [hMab]; simp [hsa, hsb]
            have h2 : s ∉ H := by rw [card_eq_zero.mp hH0]; simp
            rw [memM] at h1; rw [memH] at h2
            exact Or.inr ((memL s).mpr (by omega))
          · rintro (rfl | hs)
            · exact ⟨hab.symm, mem_univ _⟩
            · exact ⟨fun e => disjoint_left.mp dML haM (e ▸ hs), mem_univ _⟩
        have hbL : b ∉ L := disjoint_left.mp dML hbM
        have haL : a ∉ insert b L := by
          rw [← hu]; simp
        have h4 := hcross a
        change m * q a ≤ _ + ∑ s ∈ univ.erase a, q s at h4
        rw [hu, sum_insert hbL] at h4
        have hsum : (edgeBdry (sliceAt0 S a)).card + ((edgeBdry (sliceAt0 S b)).card +
            ∑ s ∈ L, (edgeBdry (sliceAt0 S s)).card) ≤ (inSliceBdry S).card := by
          rw [hin, ← sum_insert (f := fun s => (edgeBdry (sliceAt0 S s)).card) hbL,
            ← sum_insert (f := fun s => (edgeBdry (sliceAt0 S s)).card) haL]
          exact sum_le_sum_of_subset (subset_univ _)
        have hL3 : 4 * ∑ s ∈ L, q s ≤ ∑ s ∈ L, (edgeBdry (sliceAt0 S s)).card := by
          rw [mul_sum]
          refine sum_le_sum fun s hs => ?_
          have := inL s hs
          rwa [hcm, Nat.mul_comm] at this
        have ha8 := inM a haM
        have hb8 := inM b hbM
        have hqa := ((memM a).mp haM).1
        have hmq : m * q a = 4 * q a := by rw [hm3]
        omega
      · have hHne : H.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hH0)
        have hHc : H.card ≤ 3 := by
          by_contra hc
          have h1 : H.card * 22 ≤ ∑ s ∈ H, q s := by
            rw [← smul_eq_mul, ← sum_const]
            exact sum_le_sum fun s hs => by have := (memH s).mp hs; omega
          have h2 : M.card * 9 ≤ ∑ s ∈ M, q s := by
            rw [← smul_eq_mul, ← sum_const]
            exact sum_le_sum fun s hs => by have := (memM s).mp hs; omega
          have h3 : ∑ s ∈ M, q s + ∑ s ∈ H, q s ≤ S.card := by
            rw [← sum_union dMH, ← hsumq]
            exact sum_le_sum_of_subset (subset_univ _)
          have h4 : 2 * S.card ≤ (n' + 1) * N := hhalf
          have h5 : (n' + 1) * N = 210 := by rw [hn5, hN20]
          omega
        obtain ⟨h0, hh0⟩ := hHne
        obtain ⟨l0, hl0⟩ := card_pos.mp (show 0 < L.card by omega)
        have h := pairs M {(h0, l0)} (by simp [hh0, hl0]) hA 1 hc1
          (fun s _ => (card_filter_le _ _).trans (card_singleton _).le)
          (fun s _ => (card_filter_le _ _).trans (card_singleton _).le)
        rw [card_singleton, one_mul] at h
        have : F = 20 := by rw [hF2 hj, hm3]
        rw [hMc, hT18] at hMsum
        omega
    · have : m * (m + 5) ≤ T1 := by
        have key : m * (m + 5) + 20 ≤ (m + 1) * ((j + 1) * m) + 4 * ((j + 2) * m) := by
          have e : (m + 1) * ((j + 1) * m) + 4 * ((j + 2) * m) =
              m * (m + 5) + (j * (m * m + 5 * m) + 4 * m) := by ring
          have : 20 ≤ j * (m * m + 5 * m) + 4 * m := by
            rcases Nat.eq_zero_or_pos j with h | h
            · have : 5 ≤ m := by
                have : m ≠ 4 := fun e => h23 ⟨h, e⟩
                omega
              omega
            · have h1 : 1 * (4 * 4 + 5 * 4) ≤ j * (m * m + 5 * m) :=
                Nat.mul_le_mul h (Nat.add_le_add (Nat.mul_le_mul hm hm) (by omega))
              omega
          omega
        omega
      omega
  by_cases hM1 : M.card = 1
  · obtain ⟨s0, hs0⟩ := card_eq_one.mp hM1
    have hsM : s0 ∈ M := by rw [hs0]; exact mem_singleton_self _
    have hmid := inM s0 hsM
    have hMs : ∑ s ∈ M, (edgeBdry (sliceAt0 S s)).card =
        (edgeBdry (sliceAt0 S s0)).card := by rw [hs0, sum_singleton]
    by_cases hH0 : H.card = 0
    · -- one middle slice, no heavy slice
      have hrest : ∀ s ∈ univ.erase s0, s ∈ L := by
        intro s hs
        have h1 : s ∉ M := by rw [hs0, mem_singleton]; exact (mem_erase.mp hs).1
        have h2 : s ∉ H := by rw [card_eq_zero.mp hH0]; simp
        rw [memM] at h1; rw [memH] at h2; rw [memL]; omega
      have h1 : ∑ s ∈ univ.erase s0, q s ≤
          ∑ s ∈ univ.erase s0, (edgeBdry (sliceAt0 S s)).card :=
        sum_le_sum fun s hs => (one_le _).trans (inL s (hrest s hs))
      have h2 := add_sum_erase univ (fun s => (edgeBdry (sliceAt0 S s)).card) (mem_univ s0)
      have h3 : m * (m + 5) ≤ m * q s0 := Nat.mul_le_mul_left _ ((memM s0).mp hsM).1
      have h4 := hcross s0
      change m * q s0 ≤ _ + ∑ s ∈ univ.erase s0, q s at h4
      omega
    · have hHne : H.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hH0)
      have hLne : L.Nonempty := card_pos.mp (by omega)
      rcases Nat.eq_zero_or_pos j with hj | hj
      · have h := two_pairs hj (by omega) hHne hLne
        have : m * (m + 5) ≤ 2 * ((m + 1) * m) := by nlinarith
        omega
      · obtain ⟨h0, hh0⟩ := hHne
        obtain ⟨l0, hl0⟩ := hLne
        have h := pairs M {(h0, l0)} (by simp [hh0, hl0]) hA 1 hc1
          (fun s _ => (card_filter_le _ _).trans (card_singleton _).le)
          (fun s _ => (card_filter_le _ _).trans (card_singleton _).le)
        rw [hMs, card_singleton, one_mul] at h
        have : m * (m + 5) ≤ F := by
          refine le_trans ?_ (hF3 hj)
          have : (m + 5) * 1 ≤ (m + 2) * (m + 1) := by nlinarith
          rw [Nat.mul_comm m]
          exact Nat.mul_le_mul_right _ (by omega)
        omega
  · have hM0 : M.card = 0 := by omega
    have hT1le : T1 + m * (m + 5) + 20 = (m + 1) * ((j + 2) * m) + 4 * ((j + 3) * m) := by
      have e : (m + 1) * ((j + 2) * m) + 4 * ((j + 3) * m) =
          (m + 1) * ((j + 1) * m) + 4 * ((j + 2) * m) + m * (m + 5) := by ring
      omega
    by_cases hH1 : H.card = 1
    · -- one heavy slice: its complement has boundary of its own
      obtain ⟨s0, hs0⟩ := card_eq_one.mp hH1
      have hsH : s0 ∈ H := by rw [hs0]; exact mem_singleton_self _
      have hrest : ∀ s ∈ univ.erase s0, s ∈ L := by
        intro s hs
        have h1 : s ∉ H := by rw [hs0, mem_singleton]; exact (mem_erase.mp hs).1
        have h2 : s ∉ M := by rw [card_eq_zero.mp hM0]; simp
        rw [memH] at h1; rw [memM] at h2; rw [memL]; omega
      have h1 : ∑ s ∈ univ.erase s0, q s ≤
          ∑ s ∈ univ.erase s0, (edgeBdry (sliceAt0 S s)).card :=
        sum_le_sum fun s hs => (one_le _).trans (inL s (hrest s hs))
      have h2 := add_sum_erase univ (fun s => (edgeBdry (sliceAt0 S s)).card) (mem_univ s0)
      have h4 := hcross s0
      change m * q s0 ≤ _ + ∑ s ∈ univ.erase s0, q s at h4
      have hown : (N - q s0) * m ≤ (edgeBdry (sliceAt0 S s0)).card :=
        le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))) (inH s0 hsH)
      have hmN : m * q s0 + (N - q s0) * m = m * N := by
        rw [Nat.mul_comm (N - q s0), ← Nat.mul_add, Nat.add_sub_cancel' (hqN s0)]
      have h3 : (m + 1) * ((j + 2) * m) + 4 * ((j + 3) * m) ≤ m * N := by
        have e : (m + 1) * ((j + 2) * m) + 4 * ((j + 3) * m) =
            m * ((m + 1) * (j + 2) + 4 * (j + 3)) := by ring
        rw [e]
        refine Nat.mul_le_mul_left _ (le_trans ?_ hNpair)
        have h7 : (j + 2 + m) * (j + 4) ≤ (j + 2 + m) * (j + 1 + m) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith
      omega
    · have hH2 : 1 < H.card := by omega
      have hL2 : 1 < L.card := by omega
      have hA0 : Disjoint (∅ : Finset (Fin (n' + 1))) (H ∪ L) := disjoint_empty_left _
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hH2
      obtain ⟨c, hc, d, hd, hcd⟩ := one_lt_card.mp hL2
      rcases Nat.eq_zero_or_pos j with hj | hj
      · have h2c : 2 ≤ (j + 1) * m := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
        set P : Finset (Fin (n' + 1) × Fin (n' + 1)) := {a, b} ×ˢ {c, d} with hPdef
        have hPc : P.card = 4 := by
          rw [hPdef, card_product, card_pair hab, card_pair hcd]
        have hP : P ⊆ H ×ˢ L :=
          product_subset_product (by simp [insert_subset_iff, ha, hb])
            (by simp [insert_subset_iff, hc, hd])
        have hP1 : ∀ s, (P.filter fun x => x.1 = s).card ≤ 2 := by
          intro s
          have h : P.filter (fun x => x.1 = s) ⊆ {(s, c), (s, d)} := by
            intro x hx
            obtain ⟨hx1, rfl⟩ := mem_filter.mp hx
            rcases mem_insert.mp (mem_product.mp hx1).2 with h | h
            · exact mem_insert.mpr (Or.inl (Prod.ext rfl h))
            · exact mem_insert_of_mem (mem_singleton.mpr (Prod.ext rfl (mem_singleton.mp h)))
          exact (card_le_card h).trans card_le_two
        have hP2 : ∀ s, (P.filter fun x => x.2 = s).card ≤ 2 := by
          intro s
          have h : P.filter (fun x => x.2 = s) ⊆ {(a, s), (b, s)} := by
            intro x hx
            obtain ⟨hx1, rfl⟩ := mem_filter.mp hx
            rcases mem_insert.mp (mem_product.mp hx1).1 with h | h
            · exact mem_insert.mpr (Or.inl (Prod.ext h rfl))
            · exact mem_insert_of_mem (mem_singleton.mpr (Prod.ext (mem_singleton.mp h) rfl))
          exact (card_le_card h).trans card_le_two
        have h := pairs ∅ P hP hA0 2 h2c (fun s _ => hP1 s) (fun s _ => hP2 s)
        rw [sum_empty, zero_add, hPc, hF2 hj] at h
        have : (m + 1) * ((j + 2) * m) + 4 * ((j + 3) * m) ≤ 4 * ((m + 1) * m) + 20 := by
          rw [hj]
          have e : (m + 1) * ((0 + 2) * m) + 4 * ((0 + 3) * m) = 2 * (m * m) + 14 * m := by ring
          have e' : 4 * ((m + 1) * m) = 4 * (m * m) + 4 * m := by ring
          rw [e, e']
          have : 5 * m ≤ m * m + 10 := by
            obtain ⟨i, rfl⟩ : ∃ i, m = i + 4 := ⟨m - 4, by omega⟩
            nlinarith
          omega
        omega
      · have hPc : ({(a, c), (b, d)} : Finset (Fin (n' + 1) × Fin (n' + 1))).card = 2 :=
          card_pair (fun e => hab (congrArg Prod.fst e))
        have few : ∀ (s : Fin (n' + 1)) (f : Fin (n' + 1) × Fin (n' + 1) → Fin (n' + 1)),
            f (a, c) ≠ f (b, d) →
            (({(a, c), (b, d)} : Finset _).filter fun x => f x = s).card ≤ 1 := by
          intro s f hf
          refine card_le_one.mpr (fun x hx y hy => ?_)
          obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
          obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
          rw [mem_insert, mem_singleton] at hx1 hy1
          rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
          · rfl
          · exact absurd (hx2.trans hy2.symm) hf
          · exact absurd (hy2.trans hx2.symm) hf
          · rfl
        have h := pairs ∅ {(a, c), (b, d)} (by simp [insert_subset_iff, ha, hb, hc, hd]) hA0 1 hc1
          (fun s _ => few s Prod.fst hab) (fun s _ => few s Prod.snd hcd)
        rw [sum_empty, zero_add, hPc] at h
        have h3 : (m + j + 1) * ((m + 1) * m) ≤ F := by
          rw [hF, show n' - 1 = (m + j) + 1 by omega, Nat.succ_descFactorial_succ]
          exact Nat.mul_le_mul_left _ (desc_two m j hj)
        have : (m + 1) * ((j + 2) * m) + 4 * ((j + 3) * m) ≤
            2 * ((m + j + 1) * ((m + 1) * m)) := by
          have e : (m + 1) * ((j + 2) * m) + 4 * ((j + 3) * m) =
              m * ((m + 1) * (j + 2) + 4 * (j + 3)) := by ring
          have e' : 2 * ((m + j + 1) * ((m + 1) * m)) =
              m * (2 * ((m + j + 1) * (m + 1))) := by ring
          rw [e, e']
          refine Nat.mul_le_mul_left _ ?_
          have h9 : 4 * j ≤ m * j := Nat.mul_le_mul_right _ hm
          have h8 : 4 * m ≤ m * m := Nat.mul_le_mul_right _ hm
          nlinarith
        omega

/-! ## All slices small -/

private lemma fourth_small_arith (K M : ℤ) (hK : 2 ≤ K) (hM : 4 ≤ M) :
    K * ((M + 1) * (K * M) + 4 * ((K + 1) * M) - 20) ≤
      (K + 1) * ((2 * M + 4) * ((K - 1) * M)) := by
  obtain ⟨a, rfl⟩ : ∃ a, K = a + 2 := ⟨K - 2, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, M = b + 4 := ⟨M - 4, by ring⟩
  have ha : 0 ≤ a := by omega
  have hb : 0 ≤ b := by omega
  have e : (a + 2 + 1) * ((2 * (b + 4) + 4) * ((a + 2 - 1) * (b + 4))) -
      (a + 2) * ((b + 4 + 1) * ((a + 2) * (b + 4)) + 4 * ((a + 2 + 1) * (b + 4)) - 20) =
      a ^ 2 * b ^ 2 + 7 * a ^ 2 * b + 12 * a ^ 2 + 4 * a * b ^ 2 + 24 * a * b + 52 * a +
        2 * b ^ 2 + 8 := by ring
  have h2 : 0 ≤ a ^ 2 * b ^ 2 + 7 * a ^ 2 * b + 12 * a ^ 2 + 4 * a * b ^ 2 + 24 * a * b +
      52 * a + 2 * b ^ 2 + 8 := by positivity
  omega

private lemma fourth_window_small (m k' : ℕ) (hm : 4 ≤ m) (hk' : 2 ≤ k')
    (S : Finset (ArrVertex (k' + m + 1) (k' + 1))) (hlo : 2 * m + 4 ≤ S.card)
    (hsmall : ∀ (p : Fin (k' + 1)) (s), (sliceAt0 (front p S) s).card ≤ m + 4) :
    (m + 1) * (k' * m) + 4 * ((k' + 1) * m) - 20 ≤ (edgeBdry S).card := by
  classical
  set T := (m + 1) * (k' * m) + 4 * ((k' + 1) * m) - 20 with hT
  set R := S.card with hR
  have h6 : 20 ≤ 4 * ((k' + 1) * m) := by
    have : 2 * 4 ≤ (k' + 1) * m := Nat.mul_le_mul (by omega) hm
    omega
  have hTz : (T : ℤ) = (m + 1) * (k' * m) + 4 * ((k' + 1) * m) - 20 := by
    rw [hT, Nat.cast_sub (le_trans h6 (Nat.le_add_left _ _))]
    push_cast
    ring
  have hid := sum_inSlice_front (n := k' + m) (k := k') S
  have hsumR : ∀ p : Fin (k' + 1), ∑ s, (sliceAt0 (front p S) s).card = R := fun p => by
    rw [card_sliceAt0_sum, card_front]
  have total : (k' + 1) * (R * ((k' - 1) * m)) ≤ k' * (edgeBdry S).card := by
    rw [← hid]
    have : ∀ p : Fin (k' + 1), R * ((k' - 1) * m) ≤
        ∑ s, (edgeBdry (sliceAt0 (front p S) s)).card := by
      intro p
      rw [← hsumR p, sum_mul]
      exact sum_le_sum fun s _ =>
        fourth_light (k := k') hm (by omega) (by omega) _ (hsmall p s)
    refine le_trans (le_of_eq ?_) (sum_le_sum fun p _ => this p)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have key : k' * T ≤ (k' + 1) * (R * ((k' - 1) * m)) := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlo))
    have h := fourth_small_arith k' m (by exact_mod_cast hk') (by exact_mod_cast hm)
    rw [← hTz] at h
    have e : ((k' - 1 : ℕ) : ℤ) = k' - 1 := by omega
    rw [← e] at h
    exact_mod_cast h
  exact Nat.le_of_mul_le_mul_left (key.trans total) (by omega)

/-! ## Sizes `m+5, …, 2m+3` -/

private lemma fourth_post_clique {m k : ℕ} (hm : 4 ≤ m) (hk : 3 ≤ k)
    (S : Finset (ArrVertex (m + k) k)) (h1 : m + 5 ≤ S.card) (h2 : S.card ≤ 2 * m + 3) :
    k * m * (m + 5) ≤ (edgeBdry S).card + (m + 1) * m + 20 := by
  have hkm : 3 * m ≤ k * m := Nat.mul_le_mul_right _ hk
  have hbd := card_edgeBdry_add_inner S
  rw [Nat.add_sub_cancel] at hbd
  have hbd' : (edgeBdry S).card + Arrangement.EdgeSmall.inner2 S = S.card * (k * m) := hbd
  rcases Nat.lt_or_ge (2 * m + 2) S.card with h | h
  · have e : S.card = 2 * m + 3 := by omega
    have hin := Arrangement.EdgeSmall.inner2_2m3 hm S e
    rw [e] at hbd'
    obtain ⟨b, rfl⟩ : ∃ b, m = b + 4 := ⟨m - 4, by omega⟩
    have := Nat.mul_le_mul_right (b + 2) hkm
    nlinarith
  rcases Nat.lt_or_ge (2 * m + 1) S.card with h' | h'
  · have e : S.card = 2 * m + 2 := by omega
    have hin := Arrangement.EdgeSmall.inner2_two_lines (by omega) S e
    rw [e] at hbd'
    obtain ⟨b, rfl⟩ : ∃ b, m = b + 4 := ⟨m - 4, by omega⟩
    have := Nat.mul_le_mul_right (b + 1) hkm
    nlinarith
  · have h3 := Arrangement.EdgeSmall.card_edgeBdry_add_profile S h'
    obtain ⟨d, hd⟩ : ∃ d, S.card = m + 5 + d := ⟨S.card - (m + 5), by omega⟩
    rw [Arrangement.EdgeSmall.profile_top (by omega), hd, show m + 5 + d - m = d + 5 by omega,
      show d + 5 - 1 = d + 4 by omega] at h3
    have hd9 : d + 9 ≤ k * m := by omega
    have hmul := Nat.mul_le_mul_left d hd9
    nlinarith

/-- **The fourth edge window.** For `m + 5 ≤ |S| ≤ |V| / 2` in `A(k + m, k)` with
`m ≥ 4`, the edge boundary is at least `(m+1)(k-1)m + 4km - 20`. -/
theorem fourth_window_bound (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    ∀ n, n = k + m → ∀ S : Finset (ArrVertex n k), m + 5 ≤ S.card →
      2 * S.card ≤ n.descFactorial k →
      (m + 1) * ((k - 1) * m) + 4 * (k * m) - 20 ≤ (edgeBdry S).card := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    intro n hn S hlo hhalf
    obtain rfl : n = 2 + m := hn
    have e : (2 + m).descFactorial 2 = (2 + m) * (m + 1) := by
      rw [show 2 + m = m + 2 by omega]
      simp [Nat.descFactorial_succ, Nat.mul_comm]
    have h := fourth_window_two m hm S hlo (e ▸ hhalf)
    rw [show (2 - 1) * m = m by omega, show 4 * (2 * m) = 8 * m by omega]
    exact h
  | succ k' hk' ih =>
    intro n hn S hlo hhalf
    obtain rfl : n = k' + m + 1 := by omega
    change (m + 1) * (k' * m) + 4 * ((k' + 1) * m) - 20 ≤ (edgeBdry S).card
    by_cases hfew : S.card ≤ 2 * m + 3
    · have h := fourth_post_clique (k := k' + 1) (m := m) hm (by omega)
      rw [show m + (k' + 1) = k' + m + 1 by omega] at h
      have h := h S hlo hfew
      have e : (k' + 1) * m * (m + 5) =
          (m + 1) * (k' * m) + 4 * ((k' + 1) * m) + (m + 1) * m := by ring
      omega
    by_cases hbig : ∃ (p : Fin (k' + 1)) (s : Fin (k' + m + 1)),
        m + 5 ≤ (sliceAt0 (front p S) s).card
    · obtain ⟨p, s, hs⟩ := hbig
      have hhalf' : 2 * S.card ≤ (k' + m + 1) * (k' + m).descFactorial k' := by
        rwa [Nat.succ_descFactorial_succ] at hhalf
      have h := fourth_window_step m k' hm hk' (fun U h1 h2 => ih (k' + m) rfl U h1 h2)
        (front p S) (by rwa [card_front]) ⟨s, hs⟩
      rwa [card_edgeBdry_front] at h
    · push Not at hbig
      exact fourth_window_small m k' hm hk' S (by omega) fun p s => by
        have := hbig p s
        omega

/-! ## The witness: a full line with three words of a second line -/

private lemma exists_line_four_pendants (m k : ℕ) (hm : 4 ≤ m) (hk : 3 ≤ k) :
    ∃ S : Finset (ArrVertex (k + m) k), S.card = m + 5 ∧
      (edgeBdry S).card = (m + 1) * ((k - 1) * m) + 4 * (k * m) - 20 ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S) x y) ∧
      (∀ x ∉ S, ∃ T : Finset (ArrVertex (k + m) k), m + 5 ≤ T.card ∧ Disjoint T S ∧
        ∀ y ∈ T, ReflTransGen (fun a b => arr_adjacent a b ∧ a ∉ S ∧ b ∉ S) x y) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have h01 : (0 : Fin (j + 3)) ≠ 1 := fun h => by simpa using congrArg Fin.val h
  -- the base word `u`, with `u r = r`
  set u : ArrVertex (j + 3 + m) (j + 3) :=
    ⟨fun r => ⟨r.val, by omega⟩, fun a b h => by
      apply Fin.ext
      exact congrArg (fun x : Fin (j + 3 + m) => x.val) h⟩ with hu
  have uv : ∀ r, (u.val r).val = r.val := fun r => rfl
  -- three further words of the second line through `u`
  set f : Fin 4 → ArrVertex (j + 3 + m) (j + 3) := fun i =>
    ⟨fun r => if r = 1 then ⟨j + 3 + i.val, by omega⟩ else ⟨r.val, by omega⟩, fun a b h => by
      by_cases ha : a = 1 <;> by_cases hb : b = 1
      · rw [ha, hb]
      · simp only [ha, hb, ite_true, ite_false, Fin.mk.injEq] at h
        have := b.isLt
        omega
      · simp only [ha, hb, ite_true, ite_false, Fin.mk.injEq] at h
        have := a.isLt
        omega
      · simp only [ha, hb, ite_false, Fin.mk.injEq] at h
        exact Fin.ext h⟩ with hf
  have f1 : ∀ i, ((f i).val 1).val = j + 3 + i.val := fun i => by simp [hf]
  have fne : ∀ i r, r ≠ 1 → (f i).val r = u.val r := fun i r hr => by simp [hf, hu, hr]
  have f1u : ∀ i, (f i).val 1 ≠ u.val 1 := fun i h => by
    have h' := congrArg Fin.val h
    rw [f1, uv] at h'
    have : ((1 : Fin (j + 3)) : ℕ) = 1 := rfl
    omega
  have finj : Function.Injective f := fun a b h => by
    have h' := congrArg (fun w : ArrVertex (j + 3 + m) (j + 3) => (w.val 1).val) h
    simp only [f1] at h'
    exact Fin.ext (by omega)
  set P := univ.image f with hP
  have hPc : P.card = 4 := by rw [hP, card_image_of_injective _ finj, card_univ, Fintype.card_fin]
  have memP : ∀ z ∈ P, (∀ r, r ≠ 1 → z.val r = u.val r) ∧ z.val 1 ≠ u.val 1 := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact ⟨fne i, f1u i⟩
  -- the full line through `u` in coordinate `0`
  set L := univ.filter fun w : ArrVertex (j + 3 + m) (j + 3) =>
    ∀ r, r ≠ 0 → w.val r = u.val r with hL
  have memL : ∀ w, w ∈ L ↔ ∀ r, r ≠ 0 → w.val r = u.val r := fun w => by simp [hL]
  have huL : u ∈ L := (memL u).mpr fun _ _ => rfl
  have lineAdj : ∀ (q : Fin (j + 3)) (a b : ArrVertex (j + 3 + m) (j + 3)),
      (∀ r, r ≠ q → a.val r = u.val r) → (∀ r, r ≠ q → b.val r = u.val r) → a ≠ b →
      arr_adjacent a b := by
    intro q a b ha hb hab
    have hrest : ∀ r, r ≠ q → a.val r = b.val r := fun r hr => (ha r hr).trans (hb r hr).symm
    refine adj_of_single_diff q (fun h => hab (Subtype.ext (funext fun r => ?_))) hrest
    by_cases hr : r = q
    · rw [hr]; exact h
    · exact hrest r hr
  have hLcard : L.card = m + 1 := by
    have himg : L.image (fun w => w.val 0) =
        insert (u.val 0) (univ.filter fun s => ∀ r, u.val r ≠ s) := by
      ext s
      simp only [mem_image, mem_insert, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, rfl⟩
        by_cases h : w.val 0 = u.val 0
        · exact Or.inl h
        refine Or.inr fun r hr => ?_
        by_cases hr0 : r = 0
        · rw [hr0] at hr; exact h hr.symm
        · have := w.property (((memL w).mp hw r hr0).trans hr)
          exact hr0 this
      · rintro (rfl | hs)
        · exact ⟨u, huL, rfl⟩
        have hinj : Function.Injective (Function.update u.val 0 s) := by
          intro a b hab
          by_cases ha : a = 0 <;> by_cases hb : b = 0
          · rw [ha, hb]
          · subst ha
            rw [Function.update_self, Function.update_of_ne hb] at hab
            exact absurd hab.symm (hs b)
          · subst hb
            rw [Function.update_self, Function.update_of_ne ha] at hab
            exact absurd hab (hs a)
          · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
            exact u.property hab
        refine ⟨⟨_, hinj⟩, (memL _).mpr fun r hr => Function.update_of_ne hr _ _, ?_⟩
        exact Function.update_self (0 : Fin (j + 3)) s u.val
    have hinj : Set.InjOn (fun w : ArrVertex (j + 3 + m) (j + 3) => w.val 0) L := by
      intro a ha b hb h
      refine Subtype.ext (funext fun r => ?_)
      by_cases hr : r = 0
      · rw [hr]; exact h
      · exact ((memL a).mp ha r hr).trans ((memL b).mp hb r hr).symm
    rw [← card_image_of_injOn hinj, himg, card_insert_of_notMem, card_unused]
    · omega
    · simp
  have memN : ∀ x y : ArrVertex (j + 3 + m) (j + 3), y ∈ nbrs x ↔ arr_adjacent x y :=
    fun x y => by simp [nbrs]
  have hdis : Disjoint P L := disjoint_left.mpr fun z hz hzL =>
    (memP z hz).2 ((memL z).mp hzL 1 h01.symm)
  set S := L ∪ P with hS
  have hScard : S.card = m + 5 := by
    rw [hS, card_union_of_disjoint hdis.symm, hLcard, hPc]
  have huS : u ∈ S := mem_union_left _ huL
  -- a word of `P` sees only `u` on the line
  have nbrL : ∀ z ∈ P, nbrs z ∩ L = {u} := by
    intro z hz
    obtain ⟨hz0, hz1⟩ := memP z hz
    have huz : arr_adjacent u z :=
      lineAdj 1 u z (fun _ _ => rfl) hz0 fun h => hz1 (h ▸ rfl)
    ext a
    rw [mem_inter, memN, mem_singleton]
    constructor
    · rintro ⟨hza, haL⟩
      by_contra hau
      have a0 : a.val 0 ≠ z.val 0 := by
        rw [hz0 0 h01]
        exact fun h => hau (Subtype.ext (funext fun r => by
          by_cases hr : r = 0
          · rw [hr]; exact h
          · exact (memL a).mp haL r hr))
      have := agree_of_adj_of_ne (arr_adjacent_symm hza) a0 1 h01.symm
      exact hz1 (this.symm.trans ((memL a).mp haL 1 h01.symm))
    · rintro rfl
      exact ⟨arr_adjacent_symm huz, huL⟩
  have clique : ∀ T : Finset (ArrVertex (j + 3 + m) (j + 3)),
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → arr_adjacent a b) →
      Arrangement.EdgeSmall.inner2 T = T.card * (T.card - 1) := by
    intro T hT
    unfold Arrangement.EdgeSmall.inner2
    rw [sum_congr rfl (g := fun _ => T.card - 1) fun a ha => ?_, sum_const, smul_eq_mul]
    have : nbrs a ∩ T = T.erase a := by
      ext b
      rw [mem_inter, memN, mem_erase]
      exact ⟨fun h => ⟨fun e => arr_adjacent_irrefl a (e ▸ h.1), h.2⟩,
        fun h => ⟨hT a ha b h.2 h.1.symm, h.2⟩⟩
    rw [this, card_erase_of_mem ha]
  refine ⟨S, hScard, ?_, ?_, ?_⟩
  · have hsum := card_edgeBdry_add_inner S
    rw [hScard, show j + 3 + m - (j + 3) = m by omega] at hsum
    change (edgeBdry S).card + Arrangement.EdgeSmall.inner2 S = _ at hsum
    have hsd : S \ P = L := by
      rw [hS, union_sdiff_right, sdiff_eq_self_of_disjoint hdis.symm]
    have hsplit := Arrangement.EdgeSmall.inner2_split_eq S P (hS ▸ subset_union_right)
    rw [hsd, sum_congr rfl (g := fun _ => 1) (fun z hz => by rw [nbrL z hz, card_singleton]),
      sum_const, smul_eq_mul, hPc,
      clique L (fun a ha b hb => lineAdj 0 a b ((memL a).mp ha) ((memL b).mp hb)),
      clique P (fun a ha b hb => lineAdj 1 a b (memP a ha).1 (memP b hb).1), hLcard, hPc,
      Nat.add_sub_cancel] at hsplit
    rw [hsplit] at hsum
    have e : (m + 5) * ((j + 3) * m) =
        (m + 1) * ((j + 3 - 1) * m) + 4 * ((j + 3) * m) + (m * m + m) := by
      rw [show j + 3 - 1 = j + 2 by omega]
      ring
    have h6 : 20 ≤ 4 * ((j + 3) * m) := by
      have : 3 * 4 ≤ (j + 3) * m := Nat.mul_le_mul (by omega) hm
      omega
    have e2 : (m + 1) * m = m * m + m := by ring
    omega
  · have toU : ∀ x ∈ S, ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S) x u ∧
        ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S) u x := by
      intro x hx
      by_cases hxu : x = u
      · rw [hxu]; exact ⟨.refl, .refl⟩
      have hadj : arr_adjacent x u := by
        rcases mem_union.mp hx with h | h
        · exact lineAdj 0 x u ((memL x).mp h) (fun _ _ => rfl) hxu
        · exact lineAdj 1 x u (memP x h).1 (fun _ _ => rfl) hxu
      exact ⟨.single ⟨hadj, hx, huS⟩, .single ⟨arr_adjacent_symm hadj, huS, hx⟩⟩
    exact fun x hx y hy => (toU x hx).1.trans (toU y hy).2
  · intro x hx
    -- off the second line a word sees at most two words of `S`
    have few : ∀ z ∉ S, (¬ ∀ r, r ≠ 1 → z.val r = u.val r) → (nbrs z ∩ S).card ≤ 2 := by
      intro z hz hz1
      have h1 : (nbrs z ∩ L).card ≤ 1 := by
        refine Arrangement.EdgeSmall.card_nbrs_line_le_one univ 0 u z fun h => hz ?_
        exact mem_union_left _ ((memL z).mpr h)
      have h2 : (nbrs z ∩ P).card ≤ 1 := by
        refine le_trans (card_le_card (inter_subset_inter_left fun w hw => ?_))
          (Arrangement.EdgeSmall.card_nbrs_line_le_one univ 1 u z hz1)
        exact mem_filter.mpr ⟨mem_univ _, (memP w hw).1⟩
      rw [hS, inter_union_distrib_left]
      exact (card_union_le _ _).trans (Nat.add_le_add h1 h2)
    obtain ⟨z, hzS, hz2, hxz⟩ : ∃ z ∉ S, (nbrs z ∩ S).card ≤ 2 ∧
        ReflTransGen (fun a b => arr_adjacent a b ∧ a ∉ S ∧ b ∉ S) x z := by
      by_cases hx1 : ∀ r, r ≠ 1 → x.val r = u.val r
      swap
      · exact ⟨x, hx, few x hx hx1, .refl⟩
      -- move off the line by changing coordinate `0`
      obtain ⟨s, hs⟩ : ∃ s : Fin (j + 3 + m), ∀ r, x.val r ≠ s := by
        have h : (univ.image x.val).card < (univ : Finset (Fin (j + 3 + m))).card := by
          rw [card_image_of_injective _ x.2, card_univ, card_univ, Fintype.card_fin,
            Fintype.card_fin]
          omega
        obtain ⟨s, _, hs⟩ := exists_mem_notMem_of_card_lt_card h
        exact ⟨s, fun r hr => hs (mem_image.mpr ⟨r, mem_univ _, hr⟩)⟩
      have hinj : Function.Injective (Function.update x.val 0 s) := by
        intro a b hab
        by_cases ha : a = 0 <;> by_cases hb : b = 0
        · rw [ha, hb]
        · subst ha
          rw [Function.update_self, Function.update_of_ne hb] at hab
          exact absurd hab.symm (hs b)
        · subst hb
          rw [Function.update_self, Function.update_of_ne ha] at hab
          exact absurd hab (hs a)
        · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
          exact x.property hab
      set z : ArrVertex (j + 3 + m) (j + 3) := ⟨_, hinj⟩ with hz
      have z0 : z.val 0 = s := Function.update_self (0 : Fin (j + 3)) s x.val
      have zr : ∀ r, r ≠ 0 → z.val r = x.val r := fun r hr => Function.update_of_ne hr _ _
      have hxz : arr_adjacent x z :=
        adj_of_single_diff 0 (z0 ▸ hs 0) fun r hr => (zr r hr).symm
      -- `x ∉ S` has coordinate `1` different from `u`
      have x1 : x.val 1 ≠ u.val 1 := fun h => hx (mem_union_left _ ((memL x).mpr fun r _ => by
        by_cases hr : r = 1
        · rw [hr]; exact h
        · exact hx1 r hr))
      have z1 : z.val 1 ≠ u.val 1 := by rw [zr 1 h01.symm]; exact x1
      have hzL : z ∉ L := fun h => z1 ((memL z).mp h 1 h01.symm)
      have hzP : z ∉ P := fun h => by
        have h0 := (memP z h).1 0 h01
        rw [z0, ← hx1 0 h01] at h0
        exact hs 0 h0.symm
      have hzS : z ∉ S := fun h => (mem_union.mp h).elim hzL hzP
      refine ⟨z, hzS, few z hzS fun h => ?_, .single ⟨hxz, hx, hzS⟩⟩
      have h0 := h 0 h01
      rw [z0, ← hx1 0 h01] at h0
      exact hs 0 h0.symm
    refine ⟨nbrs z \ S, ?_, sdiff_disjoint, fun y hy => ?_⟩
    · have h1 := card_sdiff_add_card_inter (nbrs z) S
      rw [card_nbrs, show j + 3 + m - (j + 3) = m by omega] at h1
      have h3 : 3 * m ≤ (j + 3) * m := Nat.mul_le_mul_right _ (by omega)
      omega
    · obtain ⟨hn, hyS⟩ := mem_sdiff.mp hy
      exact hxz.tail ⟨(memN _ _).mp hn, hzS, hyS⟩

/-! ## The cut theorem -/

/-- **`λ_(m+4)(A(k+m, k)) = (m+1)(k-1)m + 4km - 20`** for all `k ≥ 2` and `m ≥ 4`. -/
theorem fourth_extra_edge_connectivity (m k : ℕ) (hm : 4 ≤ m) (hk : 2 ≤ k) :
    IsLeast {c : ℕ | ∃ F : Finset (Sym2 (ArrVertex (k + m) k)),
        IsExtraEdgeCut (m + 4) F ∧ F.card = c}
      ((m + 1) * ((k - 1) * m) + 4 * (k * m) - 20) := by
  classical
  have hNbig : 2 * (m + 5) ≤ (k + m).descFactorial k := by
    have h1 := descFactorial_ge_top_two (k + m) k (by omega) (by omega)
    have h2 : (m + 2) * (m + 1) ≤ (k + m) * (k + m - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : 2 * (m + 5) ≤ (m + 2) * (m + 1) := by nlinarith
    exact h3.trans (h2.trans h1)
  refine isLeast_extraEdgeCut_of_witness (m + 4) _ hNbig
    (fun S h1 h2 => fourth_window_bound m hm k hk _ rfl S h1 h2) ?_
  rcases eq_or_lt_of_le hk with h2 | h3
  · subst h2
    -- For `k = 2` the row filling of `m + 5` words has both sides connected.
    have hn : 3 ≤ 2 + m := by omega
    have hlt : m + 5 < (2 + m) * (2 + m - 1) := by
      rw [show 2 + m - 1 = m + 1 by omega]
      nlinarith
    obtain ⟨S, hS, hW, hin, hout⟩ := Arrangement.A2Profile.exists_rowFilled hn (m + 5) hlt
    refine ⟨S, hS, ?_, hin, fun x hx => ?_⟩
    · have h := Arrangement.A2Profile.card_edgeBdry_eq S
      rw [hS, hW] at h
      have hp : Arrangement.A2Profile.profile (2 + m) (m + 5) =
          Arrangement.A2Profile.gq ((m : ℤ) + 2) 1 4 := by
        rw [Arrangement.A2Profile.profile_eq (2 + m) (m + 5) (by omega) 1 4 (by norm_num)
          (by norm_num) (by push_cast; omega) (by push_cast; ring)]
        congr 1
        push_cast
        ring
      rw [hp] at h
      unfold Arrangement.A2Profile.gq at h
      rw [min_eq_left (by omega)] at h
      have h' : ((edgeBdry S).card : ℤ) = (m + 1) * m + 8 * m - 20 := by
        rw [h]; push_cast; ring
      have h6 : 20 ≤ (m + 1) * m + 4 * (2 * m) := by omega
      rw [show (2 - 1) * m = m by omega]
      have : (((m + 1) * m + 4 * (2 * m) - 20 : ℕ) : ℤ) = (edgeBdry S).card := by
        rw [Nat.cast_sub h6, h']
        push_cast
        ring
      exact_mod_cast this.symm
    · have hx' : x ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, hx⟩
      refine ⟨univ \ S, ?_, sdiff_disjoint, fun y hy => ?_⟩
      · have hV : Fintype.card (ArrVertex (2 + m) 2) = (2 + m).descFactorial 2 :=
          card_arrVertex _ _
        rw [card_sdiff_of_subset (subset_univ _), card_univ, hV, hS]; omega
      · exact ReflTransGen.mono (fun a b hab =>
          ⟨hab.1, (mem_sdiff.mp hab.2.1).2, (mem_sdiff.mp hab.2.2).2⟩) x y (hout x hx' y hy)
  · exact exists_line_four_pendants m k hm h3

end Arrangement.EdgeConnectivity
