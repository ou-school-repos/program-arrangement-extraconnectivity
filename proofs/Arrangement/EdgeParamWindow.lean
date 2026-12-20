import Arrangement.EdgeThirdWindow
import Arrangement.EdgeParamBase
import Arrangement.EdgeLinearSlope

/-!
# The unified window: `λ_(m+r)(A(k+m,k))` for `4 ≤ m`, `1 ≤ r ≤ m`

`λ_(m+r)(A(k+m,k)) = (m+1)(k-1)m + rkm - r(r+1)` for all `k ≥ 2`.
The proof follows the fourth window with `4` replaced by `r`: sizes up to `2m+r-1` use
the linear-slope bound, all-small slices use the summed light bound, and otherwise
the heavy/middle/light induction with increment `m(m+r+1)`.  The exceptional family
`k = 3`, `r = m` (where two middle slices fall short by `m`) is handled by the
cross estimate or one heavy-light pair.
-/

set_option autoImplicit false

namespace Arrangement.EdgeConnectivity

open Finset Relation

lemma targetZ_add (m r k : ℕ) (hm : 4 ≤ m) (hr : r ≤ m) (hk : 1 ≤ k) :
    targetZ r (k + 1) m + r * (r + 1) = (m + 1) * (k * m) + r * ((k + 1) * m) := by
  have h1 : r * (r + 1) ≤ r * (2 * m) := Nat.mul_le_mul_left _ (by omega)
  have h2 : r * (2 * m) ≤ r * ((k + 1) * m) := Nat.mul_le_mul_left _ (by nlinarith)
  have e : (m + 1) * k * m + r * (k + 1) * m = (m + 1) * (k * m) + r * ((k + 1) * m) := by
    ring
  unfold targetZ
  rw [Nat.add_sub_cancel]
  omega

lemma targetZ_succ (m r j : ℕ) (hm : 4 ≤ m) (hr : r ≤ m) :
    targetZ r (j + 2 + 1) m = targetZ r (j + 2) m + m * (m + r + 1) := by
  have h1 : targetZ r (j + 1 + 1) m + r * (r + 1) = (m + 1) * ((j + 1) * m)
      + r * ((j + 1 + 1) * m) := targetZ_add m r (j + 1) hm hr (by omega)
  have h2 : targetZ r (j + 2 + 1) m + r * (r + 1) = (m + 1) * ((j + 2) * m)
      + r * ((j + 2 + 1) * m) := targetZ_add m r (j + 2) hm hr (by omega)
  have key : (m + 1) * ((j + 2) * m) + r * ((j + 2 + 1) * m) =
      ((m + 1) * ((j + 1) * m) + r * ((j + 1 + 1) * m)) + m * (m + r + 1) := by ring
  have e : targetZ r (j + 1 + 1) m = targetZ r (j + 2) m := rfl
  omega

lemma targetZ_ge (m r j : ℕ) (hm : 4 ≤ m) (hr1 : 1 ≤ r) (hr : r ≤ m)
    (hne : ¬ (j = 0 ∧ r = m)) : m * (m + r + 1) ≤ targetZ r (j + 2) m := by
  have h : targetZ r (j + 1 + 1) m + r * (r + 1) = (m + 1) * ((j + 1) * m)
      + r * ((j + 1 + 1) * m) := targetZ_add m r (j + 1) hm hr (by omega)
  have key : m * (m + r + 1) + r * (r + 1) ≤ (m + 1) * ((j + 1) * m) + r * ((j + 1 + 1) * m) := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      have hr' : r + 1 ≤ m := by omega
      nlinarith [Nat.mul_le_mul_left r hr']
    · have hX : m * (m + 1) ≤ (m + 1) * ((j + 1) * m) := by
        nlinarith [Nat.mul_le_mul_left (m + 1) (Nat.mul_le_mul_right m (show 1 ≤ j + 1 by omega))]
      have hY : m * r + r * (r + 1) ≤ r * ((j + 1 + 1) * m) := by
        have : r * (3 * m) ≤ r * ((j + 1 + 1) * m) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        nlinarith [Nat.mul_le_mul_left r (show r + 1 ≤ 2 * m by omega)]
      nlinarith
  have e : targetZ r (j + 1 + 1) m = targetZ r (j + 2) m := rfl
  omega

lemma pairs4_arith (m r : ℕ) (hr : r ≤ m) :
    (m + 1) * ((0 + 2) * m) + r * ((0 + 2 + 1) * m) ≤ 4 * ((m + 1) * m) + r * (r + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  nlinarith [Nat.zero_le (r * d), Nat.zero_le (d * d), Nat.zero_le (r * r)]

lemma heavy_count_arith (m X : ℕ) (hm : 4 ≤ m)
    (h1 : (m + 1) * ((m + 2) * (m + 1) - 2 * m) + 2 * (2 * m + 1) ≤ X)
    (h2 : 2 * X ≤ (m + 2 + 1) * ((m + 2) * (m + 1))) : False := by
  have hle : 2 * m ≤ (m + 2) * (m + 1) := by nlinarith
  have hm' : (4 : ℤ) ≤ m := by exact_mod_cast hm
  zify [hle] at h1 h2
  have h3 : (0 : ℤ) ≤ (m : ℤ) ^ 2 * ((m : ℤ) - 2) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith [h3]

private lemma desc_three_p (a k : ℕ) (hk : 3 ≤ k) :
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

/-! ## Inductive step -/

set_option maxHeartbeats 1000000 in
-- One induction step with all heavy/middle/light cases; the context is large.
/-- The induction step when some first-coordinate slice has at least `m + r + 1` words. -/
lemma param_window_step (m r k' : ℕ) (hm : 4 ≤ m) (hr1 : 1 ≤ r) (hr : r ≤ m) (hk' : 2 ≤ k')
    (ih : ∀ T : Finset (ArrVertex (k' + m) k'), m + r + 1 ≤ T.card →
      2 * T.card ≤ (k' + m).descFactorial k' → targetZ r k' m ≤ (edgeBdry T).card)
    (S : Finset (ArrVertex (k' + m + 1) (k' + 1)))
    (hhalf : 2 * S.card ≤ (k' + m + 1) * (k' + m).descFactorial k')
    (hbig : ∃ s, m + r + 1 ≤ (sliceAt0 S s).card) :
    targetZ r (k' + 1) m ≤ (edgeBdry S).card := by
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
  have hN2 : 2 * m + 2 * r + 1 ≤ N :=
    le_trans (by nlinarith) (le_trans (Nat.mul_le_mul (show m + 2 ≤ j + 2 + m by omega)
      (show m + 1 ≤ j + 1 + m by omega)) hNpair)
  set q : Fin (n' + 1) → ℕ := fun s => (sliceAt0 S s).card with hq
  have hsumq : ∑ s, q s = S.card := card_sliceAt0_sum S
  have hqN : ∀ s, q s ≤ N := fun s => card_le_univ _
  set T1 := targetZ r (j + 2) m with hT1
  have hgoal : targetZ r (j + 2 + 1) m = T1 + m * (m + r + 1) := targetZ_succ m r j hm hr
  have hZ2 : T1 + r * (r + 1) = (m + 1) * ((j + 1) * m) + r * ((j + 2) * m) :=
    targetZ_add m r (j + 1) hm hr (by omega)
  have hZ3 : targetZ r (j + 2 + 1) m + r * (r + 1) =
      (m + 1) * ((j + 2) * m) + r * ((j + 2 + 1) * m) :=
    targetZ_add m r (j + 2) hm hr (by omega)
  rw [hgoal]
  set H := univ.filter fun s => N ≤ q s + (m + r) with hHdef
  set L := univ.filter fun s => q s ≤ m + r with hLdef
  set M := univ.filter fun s => m + r + 1 ≤ q s ∧ q s + (m + r + 1) ≤ N with hMdef
  have memH : ∀ s, s ∈ H ↔ N ≤ q s + (m + r) := fun s => by simp [hHdef]
  have memL : ∀ s, s ∈ L ↔ q s ≤ m + r := fun s => by simp [hLdef]
  have memM : ∀ s, s ∈ M ↔ m + r + 1 ≤ q s ∧ q s + (m + r + 1) ≤ N := fun s => by simp [hMdef]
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
      rw [memM, memH]; change m + r + 1 ≤ q s at hs; omega
    rcases this with h | h
    · have := card_pos.mpr ⟨s, h⟩; omega
    · have := card_pos.mpr ⟨s, h⟩; omega
  -- In-slice bounds.
  have hc1 : (j + 1) * m ≥ 1 := Nat.mul_pos (by omega) (by omega)
  have light : ∀ T : Finset (ArrVertex n' (j + 2)), T.card ≤ m + r →
      T.card * ((j + 1) * m) ≤ (edgeBdry T).card := fun T hT =>
    light_of_le (k := j + 2) hr (by omega) (by omega) T hT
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
    by_cases h : 2 * q s ≤ N
    · exact ih _ h1 h
    · have hc : (univ \ sliceAt0 S s).card = N - q s := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ]
      rw [← card_edgeBdry_compl]
      change q s + (m + r + 1) ≤ N at h2
      exact ih _ (by rw [hc]; omega) (by rw [hc]; omega)
  have hsplit := card_edgeBdry_eq_in_add_cross S
  have hin := card_edgeBdry_in S
  have one_le : ∀ x : ℕ, x ≤ x * ((j + 1) * m) := fun x => Nat.le_mul_of_pos_right _ hc1
  have hHle : H.card ≤ n' - 1 := by
    by_contra hcon
    have hHn : n' ≤ H.card := by omega
    have h1 : n' * (N - (m + r)) ≤ S.card := by
      rw [← hsumq]
      calc n' * (N - (m + r)) ≤ H.card * (N - (m + r)) := Nat.mul_le_mul_right _ hHn
        _ = ∑ _s ∈ H, (N - (m + r)) := by simp
        _ ≤ ∑ s ∈ H, q s := sum_le_sum fun s hs => by have := (memH s).mp hs; omega
        _ ≤ ∑ s, q s := sum_le_sum_of_subset (subset_univ _)
    have h2 : 2 * (m + r) * n' < (n' - 1) * N := by
      have h3 : 2 * (m + r) < (n' - 1) * (n' - 1) := by
        have : m + 1 ≤ n' - 1 := by omega
        exact lt_of_lt_of_le (by nlinarith) (Nat.mul_le_mul this this)
      calc 2 * (m + r) * n' < (n' - 1) * (n' - 1) * n' :=
            Nat.mul_lt_mul_of_pos_right h3 (by omega)
        _ = (n' - 1) * (n' * (n' - 1)) := by ring
        _ ≤ (n' - 1) * N := Nat.mul_le_mul_left _ hNbig
    have h4 : 2 * (n' * (N - (m + r))) ≤ (n' + 1) * N := by
      have : 2 * S.card ≤ (n' + 1) * N := hhalf
      omega
    have hmN : m + r ≤ N := by omega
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
    exact desc_three_p m (j + 2) (by omega)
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
    by_cases h23 : j = 0 ∧ r = m
    · -- `k = 3`, `r = m`: two middle slices fall short by `m`.
      obtain ⟨hj, hrm⟩ := h23
      have hT1v : T1 = 2 * (m * m) := by
        have h := hZ2
        rw [hj, hrm] at h
        have e : (m + 1) * ((0 + 1) * m) + m * ((0 + 2) * m) = 3 * (m * m) + m := by ring
        have e2 : m * (m + 1) = m * m + m := by ring
        omega
      have hg2 : m * (m + r + 1) = 2 * (m * m) + m := by rw [hrm]; ring
      rw [hg2]
      have hmm : m ≤ m * m := Nat.le_mul_self m
      have hcm : (j + 1) * m = m := by rw [hj]; ring
      have hn5 : n' = m + 2 := by omega
      have hFm : F = m * m + m := by rw [hF2 hj]; ring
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
          rw [hcm] at this
          calc 4 * q s ≤ q s * m := by
                rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hm
            _ ≤ _ := this
        have ha8 := inM a haM
        have hb8 := inM b hbM
        have hqa := ((memM a).mp haM).1
        have hmq : 4 * q a ≤ m * q a := Nat.mul_le_mul_right _ hm
        omega
      · have hHne : H.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hH0)
        have hN3 : N = (m + 2) * (m + 1) := by
          rw [hNd, hn5, hj]
          simp [Nat.descFactorial_succ] <;> ring
        have hHc : H.card ≤ m := by
          by_contra hc
          have hc' : m + 1 ≤ H.card := by omega
          have h1 : H.card * (N - 2 * m) ≤ ∑ s ∈ H, q s := by
            rw [← smul_eq_mul, ← sum_const]
            exact sum_le_sum fun s hs => by have := (memH s).mp hs; omega
          have h2 : M.card * (2 * m + 1) ≤ ∑ s ∈ M, q s := by
            rw [← smul_eq_mul, ← sum_const]
            exact sum_le_sum fun s hs => by have := (memM s).mp hs; omega
          have h3 : ∑ s ∈ M, q s + ∑ s ∈ H, q s ≤ S.card := by
            rw [← sum_union dMH, ← hsumq]
            exact sum_le_sum_of_subset (subset_univ _)
          have hcm1 : (m + 1) * (N - 2 * m) ≤ H.card * (N - 2 * m) :=
            Nat.mul_le_mul_right _ hc'
          rw [hMc] at h2
          have hX : (m + 1) * (N - 2 * m) + 2 * (2 * m + 1) ≤ S.card := by omega
          have hh : 2 * S.card ≤ (m + 2 + 1) * ((m + 2) * (m + 1)) := by
            have e : (n' + 1) * N = (m + 2 + 1) * ((m + 2) * (m + 1)) := by rw [hn5, hN3]
            omega
          rw [hN3] at hX
          exact heavy_count_arith m S.card hm hX hh
        obtain ⟨h0, hh0⟩ := hHne
        obtain ⟨l0, hl0⟩ := card_pos.mp (show 0 < L.card by omega)
        have h := pairs M {(h0, l0)} (by simp [hh0, hl0]) hA 1 hc1
          (fun s _ => (card_filter_le _ _).trans (card_singleton _).le)
          (fun s _ => (card_filter_le _ _).trans (card_singleton _).le)
        rw [card_singleton, one_mul] at h
        rw [hMc] at hMsum
        omega
    · have hZ := targetZ_ge m r j hm hr1 hr h23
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
      have h3 : m * (m + r + 1) ≤ m * q s0 := Nat.mul_le_mul_left _ ((memM s0).mp hsM).1
      have h4 := hcross s0
      change m * q s0 ≤ _ + ∑ s ∈ univ.erase s0, q s at h4
      omega
    · have hHne : H.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hH0)
      have hLne : L.Nonempty := card_pos.mp (by omega)
      rcases Nat.eq_zero_or_pos j with hj | hj
      · have h := two_pairs hj (by omega) hHne hLne
        have : m * (m + r + 1) ≤ 2 * ((m + 1) * m) := by nlinarith
        omega
      · obtain ⟨h0, hh0⟩ := hHne
        obtain ⟨l0, hl0⟩ := hLne
        have h := pairs M {(h0, l0)} (by simp [hh0, hl0]) hA 1 hc1
          (fun s _ => (card_filter_le _ _).trans (card_singleton _).le)
          (fun s _ => (card_filter_le _ _).trans (card_singleton _).le)
        rw [hMs, card_singleton, one_mul] at h
        have : m * (m + r + 1) ≤ F := by
          refine le_trans ?_ (hF3 hj)
          have : (m + r + 1) * 1 ≤ (m + 2) * (m + 1) := by nlinarith
          rw [Nat.mul_comm m]
          exact Nat.mul_le_mul_right _ (by omega)
        omega
  · have hM0 : M.card = 0 := by omega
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
      have h3 : (m + 1) * ((j + 2) * m) + r * ((j + 2 + 1) * m) ≤ m * N := by
        have e : (m + 1) * ((j + 2) * m) + r * ((j + 2 + 1) * m) =
            m * ((m + 1) * (j + 2) + r * (j + 2 + 1)) := by ring
        rw [e]
        refine Nat.mul_le_mul_left _ (le_trans ?_ hNpair)
        have hrj : r * (j + 2 + 1) ≤ m * (j + 2 + 1) := Nat.mul_le_mul_right _ hr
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
        have : (m + 1) * ((j + 2) * m) + r * ((j + 2 + 1) * m) ≤
            4 * ((m + 1) * m) + r * (r + 1) := by
          subst hj
          exact pairs4_arith m r hr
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
        have : (m + 1) * ((j + 2) * m) + r * ((j + 2 + 1) * m) ≤
            2 * ((m + j + 1) * ((m + 1) * m)) := by
          have e : (m + 1) * ((j + 2) * m) + r * ((j + 2 + 1) * m) =
              m * ((m + 1) * (j + 2) + r * (j + 2 + 1)) := by ring
          have e' : 2 * ((m + j + 1) * ((m + 1) * m)) =
              m * (2 * ((m + j + 1) * (m + 1))) := by ring
          rw [e, e']
          refine Nat.mul_le_mul_left _ ?_
          have hrj : r * (j + 2 + 1) ≤ m * (j + 2 + 1) := Nat.mul_le_mul_right _ hr
          have h9 : 4 * j ≤ m * j := Nat.mul_le_mul_right _ hm
          have h8 : 4 * m ≤ m * m := Nat.mul_le_mul_right _ hm
          nlinarith
        omega

/-! ## All slices small -/

private lemma param_small_arith (K m r : ℤ) (hK : 2 ≤ K) (hm : 4 ≤ m) (hr1 : 1 ≤ r)
    (hr : r ≤ m) :
    K * ((m + 1) * (K * m) + r * ((K + 1) * m) - r * (r + 1)) ≤
      (K + 1) * ((2 * m + r) * ((K - 1) * m)) := by
  obtain ⟨a, rfl⟩ : ∃ a, K = a + 2 := ⟨K - 2, by ring⟩
  have ha : 0 ≤ a := by omega
  have h1 : 0 ≤ a * (m - 1) * ((a + 4) * m - r) := by
    refine mul_nonneg (mul_nonneg ha (by linarith)) ?_
    nlinarith
  have h2 : 0 ≤ a * r ^ 2 := by positivity
  have h3 : 0 ≤ 7 * m ^ 2 - 20 * m - 4 := by nlinarith
  have h4 := sq_nonneg (4 * r - 3 * m + 2)
  have e : 8 * ((a + 2 + 1) * ((2 * m + r) * ((a + 2 - 1) * m)) -
      (a + 2) * ((m + 1) * ((a + 2) * m) + r * ((a + 2 + 1) * m) - r * (r + 1))) =
      (4 * r - 3 * m + 2) ^ 2 + (7 * m ^ 2 - 20 * m - 4) +
        8 * (a * (m - 1) * ((a + 4) * m - r)) + 8 * (a * r ^ 2) := by ring
  nlinarith [e, h1, h2, h3, h4]

private lemma param_window_small (m r k' : ℕ) (hm : 4 ≤ m) (hr1 : 1 ≤ r) (hr : r ≤ m)
    (hk' : 2 ≤ k') (S : Finset (ArrVertex (k' + m + 1) (k' + 1))) (hlo : 2 * m + r ≤ S.card)
    (hsmall : ∀ (p : Fin (k' + 1)) (s), (sliceAt0 (front p S) s).card ≤ m + r) :
    targetZ r (k' + 1) m ≤ (edgeBdry S).card := by
  classical
  set T := targetZ r (k' + 1) m with hT
  set R := S.card with hR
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
        light_of_le (k := k') hr (by omega) (by omega) _ (hsmall p s)
    refine le_trans (le_of_eq ?_) (sum_le_sum fun p _ => this p)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hZ : T + r * (r + 1) = (m + 1) * (k' * m) + r * ((k' + 1) * m) :=
    targetZ_add m r k' hm hr (by omega)
  have key : k' * T ≤ (k' + 1) * (R * ((k' - 1) * m)) := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlo))
    have h := param_small_arith k' m r (by exact_mod_cast hk') (by exact_mod_cast hm)
      (by exact_mod_cast hr1) (by exact_mod_cast hr)
    have hTz : (T : ℤ) = (m + 1) * (k' * m) + r * ((k' + 1) * m) - r * (r + 1) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hZ
      push_cast at this
      linarith
    rw [← hTz] at h
    have e : ((k' - 1 : ℕ) : ℤ) = k' - 1 := by omega
    rw [← e] at h
    exact_mod_cast h
  exact Nat.le_of_mul_le_mul_left (key.trans total) (by omega)

/-! ## Sizes `m+r+1, …, 2m+r-1` -/

private lemma param_post_clique (m r k : ℕ) (hm : 4 ≤ m) (hr1 : 1 ≤ r) (hr : r ≤ m)
    (hk : 3 ≤ k) (S : Finset (ArrVertex (m + k) k)) (h1 : m + r + 1 ≤ S.card)
    (h2 : S.card ≤ 2 * m + r - 1) : targetZ r k m ≤ (edgeBdry S).card := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  have hbd := card_edgeBdry_add_inner S
  rw [Nat.add_sub_cancel] at hbd
  have hbd' : (edgeBdry S).card + Arrangement.EdgeSmall.inner2 S =
      S.card * ((d + 3) * m) := hbd
  have hin := Arrangement.EdgeSmall.inner2_slope_3m hm S (by omega)
  have hZ : targetZ r (d + 3) m + r * (r + 1) = (m + 1) * ((d + 2) * m) + r * ((d + 3) * m) :=
    targetZ_add m r (d + 2) hm hr (by omega)
  have hd3 : 3 * m ≤ (d + 3) * m := Nat.mul_le_mul_right _ (by omega)
  have hR : ((S.card : ℕ) : ℤ) = S.card := rfl
  have goalz : ((targetZ r (d + 3) m : ℕ) : ℤ) ≤ ((edgeBdry S).card : ℤ) := by
    have hz' : ((targetZ r (d + 3) m : ℕ) : ℤ) + r * (r + 1) =
        (m + 1) * ((d + 2) * m) + r * ((d + 3) * m) := by exact_mod_cast hZ
    have hb' : ((edgeBdry S).card : ℤ) + (Arrangement.EdgeSmall.inner2 S : ℕ) =
        S.card * ((d + 3) * m) := by exact_mod_cast hbd'
    have hi' : ((Arrangement.EdgeSmall.inner2 S : ℕ) : ℤ) ≤
        (Arrangement.EdgeSmall.slopeBound m S.card : ℕ) := by exact_mod_cast hin
    have hmz : (0 : ℤ) ≤ m := by positivity
    have hd0 : (0 : ℤ) ≤ d := by positivity
    have hrm : (r : ℤ) ≤ m := by exact_mod_cast hr
    have hr1' : (1 : ℤ) ≤ r := by exact_mod_cast hr1
    have hm4 : (4 : ℤ) ≤ m := by exact_mod_cast hm
    have hlo : (m : ℤ) + r + 1 ≤ S.card := by exact_mod_cast h1
    have hhi : (S.card : ℤ) ≤ 2 * m + r - 1 := by
      have : S.card + 1 ≤ 2 * m + r := by omega
      have : ((S.card : ℤ)) + 1 ≤ 2 * m + r := by exact_mod_cast this
      linarith
    by_cases hmid : S.card ≤ 2 * m + 1
    · have hs := Arrangement.EdgeSmall.sb_mid (m := m) (x := S.card) (by omega) hmid
      have hf : (0 : ℤ) ≤ ((d + 3 : ℕ) : ℤ) * m - (S.card - m - 1) - r - 1 := by
        have h3 : (3 : ℤ) * m ≤ ((d + 3 : ℕ) : ℤ) * m := by exact_mod_cast hd3
        have : (S.card : ℤ) ≤ 2 * m + 1 := by exact_mod_cast hmid
        linarith
      have he : (0 : ℤ) ≤ (S.card : ℤ) - m - 1 - r := by linarith
      push_cast at hf ⊢
      nlinarith [mul_nonneg he hf]
    · have hs := Arrangement.EdgeSmall.sb_high (m := m) (x := S.card) (by omega)
      have ht : (0 : ℤ) ≤ (S.card : ℤ) - 2 * m - 2 := by
        have : 2 * m + 2 ≤ S.card := by omega
        have : ((2 * m + 2 : ℕ) : ℤ) ≤ S.card := by exact_mod_cast this
        push_cast at this
        linarith
      have h5 : (0 : ℤ) ≤ (2 * m - r) * (m - r) := mul_nonneg (by linarith) (by linarith)
      have h6 : (0 : ℤ) ≤ d * m * (m + 1 - r + ((S.card : ℤ) - 2 * m - 2)) :=
        mul_nonneg (mul_nonneg hd0 hmz) (by linarith)
      push_cast at hs ⊢
      nlinarith [h5, h6]
  exact_mod_cast goalz

/-- **The unified edge window.** For `m + r + 1 ≤ |S| ≤ |V| / 2` in `A(k + m, k)` with
`m ≥ 4` and `1 ≤ r ≤ m`, the edge boundary is at least `targetZ r k m`. -/
theorem param_window_bound (m r : ℕ) (hm : 4 ≤ m) (hr1 : 1 ≤ r) (hr : r ≤ m) (k : ℕ)
    (hk : 2 ≤ k) :
    ∀ n, n = k + m → ∀ S : Finset (ArrVertex n k), m + r + 1 ≤ S.card →
      2 * S.card ≤ n.descFactorial k → targetZ r k m ≤ (edgeBdry S).card := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    intro n hn S hlo hhalf
    obtain rfl : n = 2 + m := hn
    have e : (2 + m).descFactorial 2 = (2 + m) * (m + 1) := by
      rw [show 2 + m = m + 2 by omega]
      simp [Nat.descFactorial_succ, Nat.mul_comm]
    exact window_two_param m r hm hr1 hr S (by omega) (e ▸ hhalf)
  | succ k' hk' ih =>
    intro n hn S hlo hhalf
    obtain rfl : n = k' + m + 1 := by omega
    by_cases hfew : S.card ≤ 2 * m + r - 1
    · have h := param_post_clique m r (k' + 1) hm hr1 hr (by omega)
      rw [show m + (k' + 1) = k' + m + 1 by omega] at h
      exact h S hlo hfew
    by_cases hbig : ∃ (p : Fin (k' + 1)) (s : Fin (k' + m + 1)),
        m + r + 1 ≤ (sliceAt0 (front p S) s).card
    · obtain ⟨p, s, hs⟩ := hbig
      have hhalf' : 2 * S.card ≤ (k' + m + 1) * (k' + m).descFactorial k' := by
        rwa [Nat.succ_descFactorial_succ] at hhalf
      have h := param_window_step m r k' hm hr1 hr hk' (fun U h1 h2 => ih (k' + m) rfl U h1 h2)
        (front p S) (by rwa [card_front]) ⟨s, hs⟩
      rwa [card_edgeBdry_front] at h
    · push Not at hbig
      exact param_window_small m r k' hm hr1 hr hk' S (by omega) fun p s => by
        have := hbig p s
        omega

private lemma exists_line_pendants (m k ρ : ℕ) (hm : 4 ≤ m) (hk : 3 ≤ k) (hρ1 : 1 ≤ ρ)
    (hρ : ρ ≤ m) :
    ∃ S : Finset (ArrVertex (k + m) k), S.card = m + ρ + 1 ∧
      (edgeBdry S).card = targetZ ρ k m ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ReflTransGen (fun a b => arr_adjacent a b ∧ a ∈ S ∧ b ∈ S) x y) ∧
      (∀ x ∉ S, ∃ T : Finset (ArrVertex (k + m) k), m + ρ + 1 ≤ T.card ∧ Disjoint T S ∧
        ∀ y ∈ T, ReflTransGen (fun a b => arr_adjacent a b ∧ a ∉ S ∧ b ∉ S) x y) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have hir : ∀ i : Fin ρ, i.val < m := fun i => lt_of_lt_of_le i.isLt hρ
  have h01 : (0 : Fin (j + 3)) ≠ 1 := fun h => by simpa using congrArg Fin.val h
  -- the base word `u`, with `u r = r`
  set u : ArrVertex (j + 3 + m) (j + 3) :=
    ⟨fun r => ⟨r.val, by omega⟩, fun a b h => by
      apply Fin.ext
      exact congrArg (fun x : Fin (j + 3 + m) => x.val) h⟩ with hu
  have uv : ∀ r, (u.val r).val = r.val := fun r => rfl
  -- three further words of the second line through `u`
  set f : Fin ρ → ArrVertex (j + 3 + m) (j + 3) := fun i =>
    ⟨fun r => if r = 1 then ⟨j + 3 + i.val, by have := hir i; omega⟩ else ⟨r.val, by omega⟩, fun a b h => by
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
  have hPc : P.card = ρ := by rw [hP, card_image_of_injective _ finj, card_univ, Fintype.card_fin]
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
  have hScard : S.card = m + ρ + 1 := by
    rw [hS, card_union_of_disjoint hdis.symm, hLcard, hPc] <;> omega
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
    have hZ : targetZ ρ (j + 3) m + ρ * (ρ + 1) =
        (m + 1) * ((j + 2) * m) + ρ * ((j + 3) * m) :=
      targetZ_add m ρ (j + 2) hm hρ (by omega)
    have e : (m + ρ + 1) * ((j + 3) * m) =
        (m + 1) * ((j + 2) * m) + ρ * ((j + 3) * m) + (m + 1) * m := by ring
    have e3 : ρ * (ρ - 1) + 2 * ρ = ρ * (ρ + 1) := by
      obtain ⟨t, rfl⟩ : ∃ t, ρ = t + 1 := ⟨ρ - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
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

/-- **`λ_(m+r)(A(k+m, k)) = (m+1)(k-1)m + rkm - r(r+1)`** for `k ≥ 2`, `m ≥ 4`,
`1 ≤ r ≤ m`. -/
theorem param_extra_edge_connectivity (m r k : ℕ) (hm : 4 ≤ m) (hr1 : 1 ≤ r) (hr : r ≤ m)
    (hk : 2 ≤ k) :
    IsLeast {c : ℕ | ∃ F : Finset (Sym2 (ArrVertex (k + m) k)),
        IsExtraEdgeCut (m + r) F ∧ F.card = c} (targetZ r k m) := by
  classical
  have hNbig : 2 * (m + r + 1) ≤ (k + m).descFactorial k := by
    have h1 := descFactorial_ge_top_two (k + m) k (by omega) (by omega)
    have h2 : (m + 2) * (m + 1) ≤ (k + m) * (k + m - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : 2 * (m + r + 1) ≤ (m + 2) * (m + 1) := by nlinarith
    exact h3.trans (h2.trans h1)
  refine isLeast_extraEdgeCut_of_witness (m + r) _ hNbig
    (fun S h1 h2 => param_window_bound m r hm hr1 hr k hk _ rfl S h1 h2) ?_
  rcases eq_or_lt_of_le hk with h2 | h3
  · subst h2
    have hn : 3 ≤ 2 + m := by omega
    have hlt : m + 1 + r < (2 + m) * (2 + m - 1) := by
      rw [show 2 + m - 1 = m + 1 by omega]
      nlinarith
    obtain ⟨S, hS, hW, hin, hout⟩ :=
      Arrangement.A2Profile.exists_rowFilled hn (m + 1 + r) hlt
    refine ⟨S, by omega, ?_, hin, fun x hx => ?_⟩
    · have h := Arrangement.A2Profile.card_edgeBdry_eq S
      rw [hS, hW] at h
      have hp : Arrangement.A2Profile.profile (2 + m) (m + 1 + r) =
          Arrangement.A2Profile.gq ((m : ℤ) + 2) 1 r := by
        rw [Arrangement.A2Profile.profile_eq (2 + m) (m + 1 + r) (by omega) 1 r
          (by norm_num) (by positivity) (by push_cast; omega) (by push_cast; ring)]
        congr 1
        push_cast
        ring
      rw [hp] at h
      unfold Arrangement.A2Profile.gq at h
      rw [min_eq_left (by omega)] at h
      have h' : ((edgeBdry S).card : ℤ) = (m + 1) * m + 2 * r * m - r * (r + 1) := by
        rw [h]; push_cast; ring
      have hZ := targetZ_add m r 1 hm hr (by omega)
      have hz' : ((targetZ r 2 m : ℕ) : ℤ) + r * (r + 1) = (m + 1) * (1 * m) + r * ((1 + 1) * m) := by
        exact_mod_cast hZ
      have : (((targetZ r 2 m) : ℕ) : ℤ) = (edgeBdry S).card := by
        rw [h']
        push_cast at hz'
        linarith
      exact_mod_cast this.symm
    · have hx' : x ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, hx⟩
      refine ⟨univ \ S, ?_, sdiff_disjoint, fun y hy => ?_⟩
      · have hV : Fintype.card (ArrVertex (2 + m) 2) = (2 + m).descFactorial 2 :=
          card_arrVertex _ _
        rw [card_sdiff_of_subset (subset_univ _), card_univ, hV, hS]; omega
      · exact ReflTransGen.mono (fun a b hab =>
          ⟨hab.1, (mem_sdiff.mp hab.2.1).2, (mem_sdiff.mp hab.2.2).2⟩) x y (hout x hx' y hy)
  · exact exists_line_pendants m k r hm h3 hr1 hr

end Arrangement.EdgeConnectivity
