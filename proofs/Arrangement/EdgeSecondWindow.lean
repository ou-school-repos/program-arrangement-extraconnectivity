import Arrangement.EdgeNextWindow
import Arrangement.EdgeSmallProfile

/-!
# The second window: base case and induction step

For `m ≥ 2` the target is `(m+1)(k-1)m + 2km - 6`, the value of `λ_(m+2)(A(k+m,k))`.
This file has the case `k = 2`, the bound for slices of at most `m + 2` words, and
the induction step when some first-coordinate slice has at least `m + 3` words.
-/

set_option autoImplicit false

namespace Arrangement.EdgeConnectivity

open Finset

/-! ## Small slices -/

/-- A set of at most `m + 2` words of `A(n,k)` keeps `(k-1)m` outside edges per word. -/
lemma second_light {m k n : ℕ} (hm : 2 ≤ m) (hn : n = m + k) (hk : 1 ≤ k)
    (U : Finset (ArrVertex n k)) (hU : U.card ≤ m + 2) :
    U.card * ((k - 1) * m) ≤ (edgeBdry U).card := by
  subst hn
  have h := Arrangement.EdgeSmall.card_edgeBdry_add_profile (m := m) U (by omega)
  have hp : Arrangement.EdgeSmall.profile m U.card ≤ U.card * m := by
    unfold Arrangement.EdgeSmall.profile
    split
    · rcases Nat.eq_zero_or_pos U.card with h0 | h0
      · simp [h0]
      · exact Nat.mul_le_mul_left _ (by omega)
    · have e : U.card = m + 2 := by omega
      rw [e, show m + 2 - m = 2 by omega]
      norm_num
      nlinarith
  have e : U.card * (k * m) = U.card * ((k - 1) * m) + U.card * m := by
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  omega

/-! ## Base case `k = 2` -/

lemma second_window_two (m : ℕ) (hm : 2 ≤ m) (S : Finset (ArrVertex (2 + m) 2))
    (hlo : m + 3 ≤ S.card) (hhalf : 2 * S.card ≤ (2 + m) * (m + 1)) :
    (m + 1) * m + 4 * m - 6 ≤ (edgeBdry S).card := by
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
  have key : ((m : ℤ) + 1) * m + 4 * m - 6 ≤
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
    have a5 : (2 : ℤ) ≤ m := by exact_mod_cast hm
    rcases eq_or_lt_of_le a1 with hq' | hq'
    · have ht2 : (2 : ℤ) ≤ t := by
        have e : q = 1 := by exact_mod_cast hq'.symm
        rw [e] at hdm
        exact_mod_cast (show 2 ≤ t by omega)
      rw [← hq', min_eq_left (by omega)]
      rcases eq_or_lt_of_le a5 with h2 | h2
      · have e : (t : ℤ) = 2 := by omega
        rw [e, ← h2]; norm_num
      · nlinarith [mul_nonneg (show (0 : ℤ) ≤ t - 2 by omega)
          (show (0 : ℤ) ≤ 2 * m - 3 - t by omega)]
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
      have c4 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (m - 3) := by
        rcases eq_or_lt_of_le a5 with h2 | h2
        · rw [← h2]; norm_num
        · exact mul_nonneg (by omega) (by omega)
      nlinarith
  have : (((m + 1) * m + 4 * m - 6 : ℕ) : ℤ) ≤ (edgeBdry S).card := by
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
/-- The induction step when some first-coordinate slice has at least `m + 3` words. -/
lemma second_window_step (m k' : ℕ) (hm : 2 ≤ m) (hk' : 2 ≤ k')
    (ih : ∀ T : Finset (ArrVertex (k' + m) k'), m + 3 ≤ T.card →
      2 * T.card ≤ (k' + m).descFactorial k' →
      (m + 1) * ((k' - 1) * m) + 2 * (k' * m) - 6 ≤ (edgeBdry T).card)
    (S : Finset (ArrVertex (k' + m + 1) (k' + 1)))
    (hhalf : 2 * S.card ≤ (k' + m + 1) * (k' + m).descFactorial k')
    (hbig : ∃ s, m + 3 ≤ (sliceAt0 S s).card) :
    (m + 1) * (k' * m) + 2 * ((k' + 1) * m) - 6 ≤ (edgeBdry S).card := by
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
  have hN2 : 2 * m + 6 ≤ N :=
    le_trans (by nlinarith) (le_trans (Nat.mul_le_mul (show m + 2 ≤ j + 2 + m by omega)
      (show m + 1 ≤ j + 1 + m by omega)) hNpair)
  set q : Fin (n' + 1) → ℕ := fun s => (sliceAt0 S s).card with hq
  have hsumq : ∑ s, q s = S.card := card_sliceAt0_sum S
  have hqN : ∀ s, q s ≤ N := fun s => card_le_univ _
  -- The target, split as one smaller instance plus `m (m + 3)`.
  set T1 := (m + 1) * ((j + 1) * m) + 2 * ((j + 2) * m) - 6 with hT1
  have h6 : 6 ≤ 2 * ((j + 2) * m) := by
    have : 2 * 2 ≤ (j + 2) * m := Nat.mul_le_mul (by omega) hm
    omega
  have hgoal : (m + 1) * ((j + 2) * m) + 2 * ((j + 2 + 1) * m) - 6 = T1 + m * (m + 3) := by
    have e : (m + 1) * ((j + 2) * m) + 2 * ((j + 2 + 1) * m) =
        (m + 1) * ((j + 1) * m) + 2 * ((j + 2) * m) + m * (m + 3) := by ring
    omega
  rw [hgoal]
  set H := univ.filter fun s => N ≤ q s + (m + 2) with hHdef
  set L := univ.filter fun s => q s ≤ m + 2 with hLdef
  set M := univ.filter fun s => m + 3 ≤ q s ∧ q s + (m + 3) ≤ N with hMdef
  have memH : ∀ s, s ∈ H ↔ N ≤ q s + (m + 2) := fun s => by simp [hHdef]
  have memL : ∀ s, s ∈ L ↔ q s ≤ m + 2 := fun s => by simp [hLdef]
  have memM : ∀ s, s ∈ M ↔ m + 3 ≤ q s ∧ q s + (m + 3) ≤ N := fun s => by simp [hMdef]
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
      rw [memM, memH]; change m + 3 ≤ q s at hs; omega
    rcases this with h | h
    · have := card_pos.mpr ⟨s, h⟩; omega
    · have := card_pos.mpr ⟨s, h⟩; omega
  -- In-slice bounds.
  have hc1 : (j + 1) * m ≥ 1 := Nat.mul_pos (by omega) (by omega)
  have light : ∀ T : Finset (ArrVertex n' (j + 2)), T.card ≤ m + 2 →
      T.card * ((j + 1) * m) ≤ (edgeBdry T).card := fun T hT =>
    second_light (k := j + 2) hm (by omega) (by omega) T hT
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
      change q s + (m + 3) ≤ N at h2
      exact ih _ (by rw [hc]; omega) (by rw [hc]; omega)
  have hsplit := card_edgeBdry_eq_in_add_cross S
  have hin := card_edgeBdry_in S
  have one_le : ∀ x : ℕ, x ≤ x * ((j + 1) * m) := fun x => Nat.le_mul_of_pos_right _ hc1
  have hHle : H.card ≤ n' - 1 := by
    by_contra hcon
    have hHn : n' ≤ H.card := by omega
    have h1 : n' * (N - (m + 2)) ≤ S.card := by
      rw [← hsumq]
      calc n' * (N - (m + 2)) ≤ H.card * (N - (m + 2)) := Nat.mul_le_mul_right _ hHn
        _ = ∑ _s ∈ H, (N - (m + 2)) := by simp
        _ ≤ ∑ s ∈ H, q s := sum_le_sum fun s hs => by have := (memH s).mp hs; omega
        _ ≤ ∑ s, q s := sum_le_sum_of_subset (subset_univ _)
    have h2 : 2 * (m + 2) * n' < (n' - 1) * N := by
      have h3 : 2 * (m + 2) < (n' - 1) * (n' - 1) := by
        have : m + 1 ≤ n' - 1 := by omega
        exact lt_of_lt_of_le (by nlinarith) (Nat.mul_le_mul this this)
      calc 2 * (m + 2) * n' < (n' - 1) * (n' - 1) * n' :=
            Nat.mul_lt_mul_of_pos_right h3 (by omega)
        _ = (n' - 1) * (n' * (n' - 1)) := by ring
        _ ≤ (n' - 1) * N := Nat.mul_le_mul_left _ hNbig
    have h4 : 2 * (n' * (N - (m + 2))) ≤ (n' + 1) * N := by
      have : 2 * S.card ≤ (n' + 1) * N := hhalf
      omega
    have hmN : m + 2 ≤ N := by omega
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
    have h2c : 2 ≤ (j + 1) * m := le_trans hm (Nat.le_mul_of_pos_left _ (by omega))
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
    by_cases h22 : j = 0 ∧ m = 2
    · -- `A(5,3)`: two middle slices give `16`, two short of the target `18`.
      obtain ⟨hj, hm2⟩ := h22
      have hT18 : T1 = 8 := by rw [hT1, hj, hm2]
      have hgoal' : m * (m + 3) = 10 := by rw [hm2]
      have hn4 : n' = 4 := by omega
      have hN12 : N = 12 := by
        rw [hNd, hn4, hj]; rfl
      have hcm : (j + 1) * m = 2 := by rw [hj, hm2]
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
        have hL2 : 2 * ∑ s ∈ L, q s ≤ ∑ s ∈ L, (edgeBdry (sliceAt0 S s)).card := by
          rw [mul_sum]
          refine sum_le_sum fun s hs => ?_
          have := inL s hs
          rwa [hcm, Nat.mul_comm] at this
        have ha8 := inM a haM
        have hb8 := inM b hbM
        have hqa := ((memM a).mp haM).1
        have hmq : m * q a = 2 * q a := by rw [hm2]
        omega
      · have hHne : H.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hH0)
        have hHc : H.card ≤ 2 := by
          by_contra hc
          have h1 : H.card * 8 ≤ ∑ s ∈ H, q s := by
            rw [← smul_eq_mul, ← sum_const]
            exact sum_le_sum fun s hs => by have := (memH s).mp hs; omega
          have h2 : M.card * 5 ≤ ∑ s ∈ M, q s := by
            rw [← smul_eq_mul, ← sum_const]
            exact sum_le_sum fun s hs => by have := (memM s).mp hs; omega
          have h3 : ∑ s ∈ M, q s + ∑ s ∈ H, q s ≤ S.card := by
            rw [← sum_union dMH, ← hsumq]
            exact sum_le_sum_of_subset (subset_univ _)
          have h4 : 2 * S.card ≤ (n' + 1) * N := hhalf
          have h5 : (n' + 1) * N = 60 := by rw [hn4, hN12]
          omega
        obtain ⟨h0, hh0⟩ := hHne
        obtain ⟨l0, hl0⟩ := card_pos.mp (show 0 < L.card by omega)
        have h := pairs M {(h0, l0)} (by simp [hh0, hl0]) hA 1 hc1
          (fun s _ => (card_filter_le _ _).trans (card_singleton _).le)
          (fun s _ => (card_filter_le _ _).trans (card_singleton _).le)
        rw [card_singleton, one_mul] at h
        have : F = 6 := by rw [hF2 hj, hm2]
        rw [hMc, hT18] at hMsum
        omega
    · have : m * (m + 3) ≤ T1 := by
        have key : m * (m + 3) + 6 ≤ (m + 1) * ((j + 1) * m) + 2 * ((j + 2) * m) := by
          have e : (m + 1) * ((j + 1) * m) + 2 * ((j + 2) * m) =
              m * (m + 3) + (j * (m * m + 3 * m) + 2 * m) := by ring
          have : 6 ≤ j * (m * m + 3 * m) + 2 * m := by
            rcases Nat.eq_zero_or_pos j with h | h
            · have : 3 ≤ m := by
                have : m ≠ 2 := fun e => h22 ⟨h, e⟩
                omega
              omega
            · have h1 : 1 * (2 * 2 + 3 * 2) ≤ j * (m * m + 3 * m) :=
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
      have h3 : m * (m + 3) ≤ m * q s0 := Nat.mul_le_mul_left _ ((memM s0).mp hsM).1
      have h4 := hcross s0
      change m * q s0 ≤ _ + ∑ s ∈ univ.erase s0, q s at h4
      omega
    · have hHne : H.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hH0)
      have hLne : L.Nonempty := card_pos.mp (by omega)
      rcases Nat.eq_zero_or_pos j with hj | hj
      · have h := two_pairs hj (by omega) hHne hLne
        have : m * (m + 3) ≤ 2 * ((m + 1) * m) := by nlinarith
        omega
      · obtain ⟨h0, hh0⟩ := hHne
        obtain ⟨l0, hl0⟩ := hLne
        have h := pairs M {(h0, l0)} (by simp [hh0, hl0]) hA 1 hc1
          (fun s _ => (card_filter_le _ _).trans (card_singleton _).le)
          (fun s _ => (card_filter_le _ _).trans (card_singleton _).le)
        rw [hMs, card_singleton, one_mul] at h
        have : m * (m + 3) ≤ F := by
          refine le_trans ?_ (hF3 hj)
          have : (m + 3) * 1 ≤ (m + 2) * (m + 1) := by nlinarith
          rw [Nat.mul_comm m]
          exact Nat.mul_le_mul_right _ (by omega)
        omega
  · have hM0 : M.card = 0 := by omega
    have hT1le : T1 + m * (m + 3) + 6 = (m + 1) * ((j + 2) * m) + 2 * ((j + 3) * m) := by
      have e : (m + 1) * ((j + 2) * m) + 2 * ((j + 3) * m) =
          (m + 1) * ((j + 1) * m) + 2 * ((j + 2) * m) + m * (m + 3) := by ring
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
      have h3 : (m + 1) * ((j + 2) * m) + 2 * ((j + 3) * m) ≤ m * N := by
        have e : (m + 1) * ((j + 2) * m) + 2 * ((j + 3) * m) =
            m * ((m + 1) * (j + 2) + 2 * (j + 3)) := by ring
        rw [e]
        refine Nat.mul_le_mul_left _ (le_trans ?_ hNpair)
        have h7 : (j + 2 + m) * (j + 3) ≤ (j + 2 + m) * (j + 1 + m) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith
      omega
    · have hH2 : 1 < H.card := by omega
      have hL2 : 1 < L.card := by omega
      have hA0 : Disjoint (∅ : Finset (Fin (n' + 1))) (H ∪ L) := disjoint_empty_left _
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hH2
      obtain ⟨c, hc, d, hd, hcd⟩ := one_lt_card.mp hL2
      rcases Nat.eq_zero_or_pos j with hj | hj
      · have h2c : 2 ≤ (j + 1) * m := le_trans hm (Nat.le_mul_of_pos_left _ (by omega))
        have three : ∃ P ⊆ H ×ˢ L, P.card = 3 ∧
            (∀ s, (P.filter fun x => x.1 = s).card ≤ 2) ∧
            (∀ s, (P.filter fun x => x.2 = s).card ≤ 2) := by
          have few : ∀ (P : Finset (Fin (n' + 1) × Fin (n' + 1))) (f : _ → Prop)
              [DecidablePred f] (x), x ∈ P → ¬ f x → P.card = 3 → (P.filter f).card ≤ 2 := by
            intro P f _ x hx hf hP
            have h1 : P.filter f ⊆ P.erase x := fun y hy =>
              mem_erase.mpr ⟨fun e => hf (e ▸ (mem_filter.mp hy).2), (mem_filter.mp hy).1⟩
            have h2 := card_le_card h1
            rw [card_erase_of_mem hx, hP] at h2
            exact h2
          have mk : ∀ x y z : Fin (n' + 1) × Fin (n' + 1), x ≠ y → x ≠ z → y ≠ z →
              ({x, y, z} : Finset _).card = 3 := fun x y z h1 h2 h3 => by
            rw [card_insert_of_notMem (by simp [h1, h2]), card_pair h3]
          have : 2 < H.card ∨ 2 < L.card := by omega
          rcases this with h | h
          · obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp h
            have h3 := mk (x, c) (y, c) (z, d) (fun e => hxy (congrArg Prod.fst e))
              (fun e => hxz (congrArg Prod.fst e)) (fun e => hyz (congrArg Prod.fst e))
            refine ⟨{(x, c), (y, c), (z, d)}, by simp [insert_subset_iff, hx, hy, hz, hc, hd],
              h3, fun s => ?_, fun s => ?_⟩
            · by_cases hs : x = s
              · exact few _ _ (y, c) (by simp) (fun e => hxy (hs.trans e.symm)) h3
              · exact few _ _ (x, c) (by simp) hs h3
            · by_cases hs : c = s
              · exact few _ _ (z, d) (by simp) (fun e => hcd (hs.trans e.symm)) h3
              · exact few _ _ (x, c) (by simp) hs h3
          · obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp h
            have h3 := mk (a, x) (a, y) (b, z) (fun e => hxy (congrArg Prod.snd e))
              (fun e => hxz (congrArg Prod.snd e)) (fun e => hyz (congrArg Prod.snd e))
            refine ⟨{(a, x), (a, y), (b, z)}, by simp [insert_subset_iff, ha, hb, hx, hy, hz],
              h3, fun s => ?_, fun s => ?_⟩
            · by_cases hs : a = s
              · exact few _ _ (b, z) (by simp) (fun e => hab (hs.trans e.symm)) h3
              · exact few _ _ (a, x) (by simp) hs h3
            · by_cases hs : x = s
              · exact few _ _ (a, y) (by simp) (fun e => hxy (hs.trans e.symm)) h3
              · exact few _ _ (a, x) (by simp) hs h3
        obtain ⟨P, hP, hPc, hP1, hP2⟩ := three
        have h := pairs ∅ P hP hA0 2 h2c (fun s _ => hP1 s) (fun s _ => hP2 s)
        rw [sum_empty, zero_add, hPc, hF2 hj] at h
        have : (m + 1) * ((j + 2) * m) + 2 * ((j + 3) * m) ≤ 3 * ((m + 1) * m) + 6 := by
          rw [hj]
          have e : (m + 1) * ((0 + 2) * m) + 2 * ((0 + 3) * m) = 2 * (m * m) + 8 * m := by ring
          have e' : 3 * ((m + 1) * m) = 3 * (m * m) + 3 * m := by ring
          rw [e, e']
          have : 5 * m ≤ m * m + 6 := by
            rcases eq_or_lt_of_le hm with h2 | h2
            · subst h2; norm_num
            obtain ⟨i, rfl⟩ : ∃ i, m = i + 3 := ⟨m - 3, by omega⟩
            have : i ≤ i * i := Nat.le_mul_self i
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
        have : (m + 1) * ((j + 2) * m) + 2 * ((j + 3) * m) ≤
            2 * ((m + j + 1) * ((m + 1) * m)) := by
          have e : (m + 1) * ((j + 2) * m) + 2 * ((j + 3) * m) =
              m * ((m + 1) * (j + 2) + 2 * (j + 3)) := by ring
          have e' : 2 * ((m + j + 1) * ((m + 1) * m)) =
              m * (2 * ((m + j + 1) * (m + 1))) := by ring
          rw [e, e']
          exact Nat.mul_le_mul_left _ (by nlinarith)
        omega

end Arrangement.EdgeConnectivity
