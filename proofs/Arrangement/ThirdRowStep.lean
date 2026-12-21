import Arrangement.ThirdRowSlope
import Arrangement.EdgeParamWindow

/-!
# Third-row window: the heavy-slice induction step (work in progress)
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowStep

open Finset Relation Arrangement Arrangement.EdgeSmall Arrangement.EdgeConnectivity
  Arrangement.ThirdRowWindow
open scoped Classical

/-- A slice of at most `2m+1+s ≤ 3m-2` words keeps `3 q` boundary edges (`k' ≥ 2`, `m ≥ 4`). -/
lemma slice_bdry_three {m s k' n : ℕ} (hm : 4 ≤ m) (hsm : s + 3 ≤ m) (hk' : 2 ≤ k')
    (hn : n = m + k') (U : Finset (ArrVertex n k')) (hU : U.card ≤ 2 * m + 1 + s) :
    3 * U.card ≤ (edgeBdry U).card := by
  subst hn
  have h := slice_bdry_ge m k' hm hk' U (by omega)
  have h4 : (4 : ℤ) ≤ ((k' : ℤ) - 1) * m := by
    have : (1 : ℤ) ≤ (k' : ℤ) - 1 := by omega
    nlinarith
  have : (3 : ℤ) * U.card ≤ ((edgeBdry U).card : ℤ) := by nlinarith [(Int.natCast_nonneg U.card)]
  exact_mod_cast this

/-! ### Arithmetic of the cases -/

section Arith

private lemma facts (m s j : ℕ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m) :
    (4 : ℤ) ≤ m ∧ (1 : ℤ) ≤ s ∧ (s : ℤ) + 3 ≤ m ∧ (0 : ℤ) ≤ j := by
  refine ⟨by exact_mod_cast hm, by exact_mod_cast hs, by exact_mod_cast hsm, by positivity⟩

lemma ar1 (m s j : ℕ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m) :
    (m : ℤ) * (2 * m + 2 + s) ≤ 2 * W m s (j + 2) := by
  obtain ⟨h1, h2, h3, hj⟩ := facts m s j hm hs hsm
  unfold W; push_cast
  nlinarith [mul_nonneg hj (show (0 : ℤ) ≤ m * (2 * m + 2 + s) by nlinarith),
    mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - s - 3 by omega),
    mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m - s - 3 by omega),
    mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega)]

lemma ar2 (m s j : ℕ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m) (hj1 : 1 ≤ j) :
    (m : ℤ) * (2 * m + 2 + s) ≤ W m s (j + 2) := by
  obtain ⟨h1, h2, h3, hj⟩ := facts m s j hm hs hsm
  have hj' : (1 : ℤ) ≤ j := by exact_mod_cast hj1
  unfold W; push_cast
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ j - 1 by omega) (show (0 : ℤ) ≤ m * (2 * m + 2 + s) by nlinarith),
    mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - s - 3 by omega),
    mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m - s - 3 by omega),
    mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega)]

lemma ar3 (m s j : ℕ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m) :
    (2 * m + 2 + s : ℤ) ≤ W m s (j + 2) := by
  obtain ⟨h1, h2, h3, hj⟩ := facts m s j hm hs hsm
  unfold W; push_cast
  nlinarith [mul_nonneg hj (show (0 : ℤ) ≤ m * (2 * m + 2 + s) by nlinarith),
    mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - s - 3 by omega),
    mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m - s - 3 by omega),
    mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
    mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m - 4 by omega)]

lemma ar4 (m s j : ℕ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m) :
    (m : ℤ) * (2 * m + 2 + s) ≤ W m s (j + 2) + m * (m + 1) := by
  obtain ⟨h1, h2, h3, hj⟩ := facts m s j hm hs hsm
  unfold W; push_cast
  nlinarith [mul_nonneg hj (show (0 : ℤ) ≤ m * (2 * m + 2 + s) by nlinarith),
    mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - s - 3 by omega),
    mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m - s - 3 by omega),
    mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega)]

lemma ar5 (m s : ℕ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m) :
    (m : ℤ) * (2 * m + 2 + s) ≤ 3 * ((m + 1) * m) := by
  obtain ⟨h1, h2, h3, hj⟩ := facts m s 0 hm hs hsm
  nlinarith

lemma ar6 (m s j : ℕ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m) (N : ℕ)
    (hN : (m + j + 2) * ((m + 1) * (j + 1)) ≤ N) :
    W m s (j + 2) + m * (2 * m + 2 + s) + ((m : ℤ) - 3) * (2 * m + 1 + s) ≤ m * (N : ℤ) := by
  obtain ⟨h1, h2, h3, hj⟩ := facts m s j hm hs hsm
  have hN' : ((m : ℤ) + j + 2) * (((m : ℤ) + 1) * (j + 1)) ≤ N := by exact_mod_cast hN
  have hmN : (m : ℤ) * (((m : ℤ) + j + 2) * (((m : ℤ) + 1) * (j + 1))) ≤ m * N :=
    mul_le_mul_of_nonneg_left hN' (by omega)
  unfold W; push_cast
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    push_cast at hmN ⊢
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - s - 3 by omega),
      mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m - s - 3 by omega),
      mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
      mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m - 4 by omega)]
  · have hj1 : (1 : ℤ) ≤ j := by exact_mod_cast hpos
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ j - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
      mul_nonneg (show (0 : ℤ) ≤ j - 1 by omega) (show (0 : ℤ) ≤ m * m by nlinarith),
      mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m - s - 3 by omega),
      mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - s - 3 by omega),
      mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
      mul_nonneg hj (show (0 : ℤ) ≤ m * m by nlinarith)]

lemma ar7 (m s j : ℕ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m) (F : ℕ)
    (hF : (m + 1) * m * (j + 1) ≤ F) :
    W m s (j + 2) + m * (2 * m + 2 + s) ≤ 6 * (F : ℤ) := by
  obtain ⟨h1, h2, h3, hj⟩ := facts m s j hm hs hsm
  have hF' : ((m : ℤ) + 1) * m * (j + 1) ≤ F := by exact_mod_cast hF
  unfold W; push_cast
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    push_cast at hF' ⊢
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - s - 3 by omega),
      mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - 4 by omega)]
  · have hj1 : (1 : ℤ) ≤ j := by exact_mod_cast hpos
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ j - 1 by omega) (show (0 : ℤ) ≤ m * m by nlinarith),
      mul_nonneg (show (0 : ℤ) ≤ j - 1 by omega) (show (0 : ℤ) ≤ m by omega),
      mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m - s - 3 by omega),
      mul_nonneg (show (0 : ℤ) ≤ s - 1 by omega) (show (0 : ℤ) ≤ m - s - 3 by omega),
      mul_nonneg hj (show (0 : ℤ) ≤ m * m by nlinarith),
      mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m - 4 by omega)]

lemma ar8 (m s X N : ℕ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m) (hN : N = (m + 2) * (m + 1))
    (h1 : (m + 1) * (N - (2 * m + 1 + s)) + 2 * (2 * m + 2 + s) ≤ X)
    (h2 : 2 * X ≤ (m + 3) * N) : False := by
  have hle : 2 * m + 1 + s ≤ N := by subst hN; nlinarith
  obtain ⟨c1, c2, c3, _⟩ := facts m s 0 hm hs hsm
  zify [hle] at h1 h2
  have hNz : (N : ℤ) = (m + 2) * (m + 1) := by exact_mod_cast hN
  rw [hNz] at h1 h2
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m - 4 by omega),
    mul_nonneg (show (0 : ℤ) ≤ m - 4 by omega) (show (0 : ℤ) ≤ m * m by nlinarith)]

end Arith

lemma desc_low (m j : ℕ) : (m + 1) * (j + 1) ≤ (m + j + 1).descFactorial (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show m + (j + 1) + 1 = (m + j + 1) + 1 by ring, Nat.succ_descFactorial_succ]
    calc (m + 1) * (j + 1 + 1) ≤ (m + 1) * ((m + j + 1 + 1) * (j + 1)) :=
          Nat.mul_le_mul_left _ (by nlinarith)
      _ = (m + j + 1 + 1) * ((m + 1) * (j + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ih

lemma box_fibers {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (hA : A.card ≤ 3) (hB : B.card ≤ 3) :
    (∀ s, ((A ×ˢ B).filter fun x => x.1 = s).card ≤ 3) ∧
    (∀ s, ((A ×ˢ B).filter fun x => x.2 = s).card ≤ 3) := by
  constructor
  · intro s
    refine le_trans (Finset.card_le_card_of_injOn Prod.snd (fun x hx => ?_) (fun x hx y hy h => ?_)) hB
    · exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
    · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
      exact Prod.ext (hx2.trans hy2.symm) h
  · intro s
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst (fun x hx => ?_) (fun x hx y hy h => ?_)) hA
    · exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
      exact Prod.ext h (hx2.trans hy2.symm)

lemma mp3 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 6 ≤ a + b) : 3 ≤ min a 3 * min b 3 := by
  rcases Nat.lt_or_ge a 3 with h | h
  · interval_cases a <;> simp only [min_def] <;> split_ifs <;> omega
  · rcases Nat.lt_or_ge b 3 with h' | h'
    · interval_cases b <;> simp only [min_def] <;> split_ifs <;> omega
    · rw [min_eq_right h, min_eq_right h']; norm_num

lemma mp6 (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : 7 ≤ a + b) : 6 ≤ min a 3 * min b 3 := by
  rcases Nat.lt_or_ge a 3 with h | h
  · interval_cases a; simp only [min_def]; split_ifs <;> omega
  · rcases Nat.lt_or_ge b 3 with h' | h'
    · interval_cases b; simp only [min_def]; split_ifs <;> omega
    · rw [min_eq_right h, min_eq_right h']; norm_num

lemma box_exists {α : Type*} (H L : Finset α) (c : ℕ) (hH : 1 ≤ H.card) (hL : 1 ≤ L.card)
    (hc : c = 3 ∨ c = 6) (hsum : 6 + (if c = 6 then 1 else 0) ≤ H.card + L.card)
    (hH2 : c = 6 → 2 ≤ H.card) (hL2 : c = 6 → 2 ≤ L.card) :
    ∃ A' ⊆ H, ∃ B' ⊆ L, A'.card ≤ 3 ∧ B'.card ≤ 3 ∧ c ≤ A'.card * B'.card := by
  obtain ⟨A', hA', hAc⟩ := Finset.exists_subset_card_eq (s := H) (n := min H.card 3) (min_le_left _ _)
  obtain ⟨B', hB', hBc⟩ := Finset.exists_subset_card_eq (s := L) (n := min L.card 3) (min_le_left _ _)
  refine ⟨A', hA', B', hB', by rw [hAc]; exact min_le_right _ _, by rw [hBc]; exact min_le_right _ _, ?_⟩
  rw [hAc, hBc]
  rcases hc with rfl | rfl
  · exact mp3 _ _ hH hL (by simpa using hsum)
  · exact mp6 _ _ (hH2 rfl) (hL2 rfl) (by simpa using hsum)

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

set_option maxHeartbeats 4000000 in
/-- The induction step when some first-coordinate slice has more than `2m+1+s` words. -/
theorem third_window_step (m s k' : ℕ) (hm : 4 ≤ m) (hs : 1 ≤ s) (hsm : s + 3 ≤ m)
    (hk' : 2 ≤ k')
    (ih : ∀ T : Finset (ArrVertex (k' + m) k'), 2 * m + 2 + s ≤ T.card →
      2 * T.card ≤ (k' + m).descFactorial k' → W m s k' ≤ ((edgeBdry T).card : ℤ))
    (S : Finset (ArrVertex (k' + m + 1) (k' + 1)))
    (hhalf : 2 * S.card ≤ (k' + m + 1) * (k' + m).descFactorial k')
    (hbig : ∃ s0, 2 * m + 2 + s ≤ (sliceAt0 S s0).card) :
    W m s (k' + 1) ≤ ((edgeBdry S).card : ℤ) := by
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
  set q : Fin (n' + 1) → ℕ := fun s => (sliceAt0 S s).card with hq
  have hsumq : ∑ s, q s = S.card := card_sliceAt0_sum S
  have hqN : ∀ s, q s ≤ N := fun s => card_le_univ _
  set Wn := W m s (j + 2) with hWn
  have hgoal : W m s (j + 2 + 1) = Wn + m * (2 * m + 2 + s) := W_succ m s (j + 2)
  rw [hgoal]
  set H := univ.filter fun s' => N ≤ q s' + (2 * m + 1 + s) with hHdef
  set L := univ.filter fun s' => q s' ≤ 2 * m + 1 + s with hLdef
  set M := univ.filter fun s' => 2 * m + 2 + s ≤ q s' ∧ q s' + (2 * m + 2 + s) ≤ N with hMdef
  have memH : ∀ s', s' ∈ H ↔ N ≤ q s' + (2 * m + 1 + s) := fun s' => by simp [hHdef]
  have memL : ∀ s', s' ∈ L ↔ q s' ≤ 2 * m + 1 + s := fun s' => by simp [hLdef]
  have memM : ∀ s', s' ∈ M ↔ 2 * m + 2 + s ≤ q s' ∧ q s' + (2 * m + 2 + s) ≤ N := fun s' => by
    simp [hMdef]
  have hN2 : 2 * (2 * m + 2 + s) ≤ N :=
    le_trans (by nlinarith) (le_trans (Nat.mul_le_mul (show m + 2 ≤ j + 2 + m by omega)
      (show m + 1 ≤ j + 1 + m by omega)) hNpair)
  have dHL : Disjoint H L := disjoint_left.mpr fun s' h1 h2 => by
    rw [memH] at h1; rw [memL] at h2; omega
  have dML : Disjoint M L := disjoint_left.mpr fun s' h1 h2 => by
    rw [memM] at h1; rw [memL] at h2; omega
  have dMH : Disjoint M H := disjoint_left.mpr fun s' h1 h2 => by
    rw [memM] at h1; rw [memH] at h2; omega
  have hcount : M.card + H.card + L.card = n' + 1 := by
    have hu : M ∪ H ∪ L = univ := by
      ext s'
      simp only [mem_union, memH, memL, memM, mem_univ, iff_true]
      omega
    rw [← card_union_of_disjoint dMH,
      ← card_union_of_disjoint (disjoint_union_left.mpr ⟨dML, dHL⟩), hu, card_univ,
      Fintype.card_fin]
  have hMH : 1 ≤ M.card + H.card := by
    obtain ⟨s', hs'⟩ := hbig
    have : s' ∈ M ∨ s' ∈ H := by
      rw [memM, memH]; change 2 * m + 2 + s ≤ q s' at hs'; omega
    rcases this with h | h
    · have := card_pos.mpr ⟨s', h⟩; omega
    · have := card_pos.mpr ⟨s', h⟩; omega
  have light : ∀ T : Finset (ArrVertex n' (j + 2)), T.card ≤ 2 * m + 1 + s →
      3 * T.card ≤ (edgeBdry T).card := fun T hT =>
    slice_bdry_three (m := m) (s := s) (k' := j + 2) hm hsm (by omega) (by omega) T hT
  have inL : ∀ s' ∈ L, 3 * q s' ≤ (edgeBdry (sliceAt0 S s')).card :=
    fun s' hs' => light _ ((memL s').mp hs')
  have inH : ∀ s' ∈ H, 3 * (N - q s') ≤ (edgeBdry (sliceAt0 S s')).card := by
    intro s' hs'
    have hc : (univ \ sliceAt0 S s').card = N - q s' := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
    rw [← card_edgeBdry_compl, ← hc]
    exact light _ (by rw [hc]; have := (memH s').mp hs'; omega)
  have inM : ∀ s' ∈ M, Wn ≤ ((edgeBdry (sliceAt0 S s')).card : ℤ) := by
    intro s' hs'
    obtain ⟨h1, h2⟩ := (memM s').mp hs'
    by_cases h : 2 * q s' ≤ N
    · exact ih _ h1 h
    · have hc : (univ \ sliceAt0 S s').card = N - q s' := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ]
      rw [← card_edgeBdry_compl]
      change q s' + (2 * m + 2 + s) ≤ N at h2
      exact ih _ (by rw [hc]; omega) (by rw [hc]; omega)
  have hsplit := card_edgeBdry_eq_in_add_cross S
  have hin := card_edgeBdry_in S
  have hHle : H.card ≤ n' - 1 := by
    by_contra hcon
    have hHn : n' ≤ H.card := by omega
    have h1 : n' * (N - (2 * m + 1 + s)) ≤ S.card := by
      rw [← hsumq]
      calc n' * (N - (2 * m + 1 + s)) ≤ H.card * (N - (2 * m + 1 + s)) :=
            Nat.mul_le_mul_right _ hHn
        _ = ∑ _s ∈ H, (N - (2 * m + 1 + s)) := by simp
        _ ≤ ∑ s' ∈ H, q s' := sum_le_sum fun s' hs' => by have := (memH s').mp hs'; omega
        _ ≤ ∑ s', q s' := sum_le_sum_of_subset (subset_univ _)
    have h2 : 2 * (2 * m + 1 + s) * n' < (n' - 1) * N := by
      have h3 : 2 * (2 * m + 1 + s) < (n' - 1) * (n' - 1) := by
        have : m + 1 ≤ n' - 1 := by omega
        exact lt_of_lt_of_le (by nlinarith) (Nat.mul_le_mul this this)
      calc 2 * (2 * m + 1 + s) * n' < (n' - 1) * (n' - 1) * n' :=
            Nat.mul_lt_mul_of_pos_right h3 (by omega)
        _ = (n' - 1) * (n' * (n' - 1)) := by ring
        _ ≤ (n' - 1) * N := Nat.mul_le_mul_left _ hNbig
    have h4 : 2 * (n' * (N - (2 * m + 1 + s))) ≤ (n' + 1) * N := by
      have : 2 * S.card ≤ (n' + 1) * N := hhalf
      omega
    have hmN : 2 * m + 1 + s ≤ N := by omega
    zify [hmN, (by omega : 1 ≤ n')] at h2 h4
    nlinarith
  have hcross := distinguished_slice_cross (show j + 2 ≤ n' by omega) S
  rw [show n' - (j + 2) = m by omega] at hcross
  -- descending factorials
  have e1 : n' = (m + j + 1) + 1 := by omega
  have hNd1 : N = n' * (m + j + 1).descFactorial (j + 1) := by
    rw [hNd, e1]; exact Nat.succ_descFactorial_succ (m + j + 1) (j + 1)
  have hFD1 : (m + j + 1).descFactorial (j + 2) = m * (m + j + 1).descFactorial (j + 1) := by
    rw [show j + 2 = (j + 1) + 1 by ring, Nat.descFactorial_succ, show m + j + 1 - (j + 1) = m by omega]
  set D1 := (m + j + 1).descFactorial (j + 1) with hD1def
  have hD1 : (m + 1) * (j + 1) ≤ D1 := desc_low m j
  have hFlow : (m + 1) * m * (j + 1) ≤ m * D1 := by
    calc (m + 1) * m * (j + 1) = m * ((m + 1) * (j + 1)) := by ring
      _ ≤ m * D1 := Nat.mul_le_mul_left _ hD1
  have hNlow : (m + j + 2) * ((m + 1) * (j + 1)) ≤ N := by
    rw [hNd1, show n' = m + j + 2 by omega]; exact Nat.mul_le_mul_left _ hD1
  have hA : Disjoint M (H ∪ L) := disjoint_union_right.mpr ⟨dMH, dML⟩
  have pairs3 : ∀ (A : Finset (Fin (n' + 1))) (P : Finset (Fin (n' + 1) × Fin (n' + 1))),
      P ⊆ H ×ˢ L → Disjoint A (H ∪ L) →
      (∀ s' ∈ H, (P.filter fun x => x.1 = s').card ≤ 3) →
      (∀ s' ∈ L, (P.filter fun x => x.2 = s').card ≤ 3) →
      ∑ s' ∈ A, (edgeBdry (sliceAt0 S s')).card + P.card * (m * D1) ≤ (edgeBdry S).card := by
    intro A P hP hAd hH hL
    have := card_edgeBdry_ge_pairs (show 1 ≤ n' by omega) S A H L P hP dHL hAd 3 hH hL
      (fun s' hs' => inH s' hs') (fun s' hs' => inL s' hs')
    rwa [show n' - 1 = m + j + 1 by omega, hFD1] at this
  have box : ∀ (A' B' : Finset (Fin (n' + 1))), A' ⊆ H → B' ⊆ L → A'.card ≤ 3 → B'.card ≤ 3 →
      ∑ s' ∈ M, (edgeBdry (sliceAt0 S s')).card + A'.card * B'.card * (m * D1) ≤
        (edgeBdry S).card := by
    intro A' B' hA' hB' h3A h3B
    have hf := box_fibers A' B' h3A h3B
    have := pairs3 M (A' ×ˢ B') (product_subset_product hA' hB') hA
      (fun s' _ => hf.1 s') (fun s' _ => hf.2 s')
    rwa [card_product] at this
  -- integer bookkeeping
  have hW0 : (2 * m + 2 + s : ℤ) ≤ Wn := ar3 m s j hm hs hsm
  have hbZ : ((edgeBdry S).card : ℤ) = ((inSliceBdry S).card : ℤ) + (crossSliceBdry S).card := by
    exact_mod_cast hsplit
  have hMsumZ : (M.card : ℤ) * Wn ≤ ∑ s' ∈ M, ((edgeBdry (sliceAt0 S s')).card : ℤ) := by
    calc (M.card : ℤ) * Wn = ∑ _s' ∈ M, Wn := by simp
      _ ≤ _ := sum_le_sum inM
  have hMinZ : (M.card : ℤ) * Wn ≤ ((inSliceBdry S).card : ℤ) := by
    rw [hin]
    push_cast
    refine hMsumZ.trans ?_
    exact_mod_cast sum_le_sum_of_subset (f := fun s' => (edgeBdry (sliceAt0 S s')).card) (subset_univ M)
  have hcr0 : (0 : ℤ) ≤ (crossSliceBdry S).card := by positivity
  by_cases hM3 : 3 ≤ M.card
  · have h3 : (3 : ℤ) * Wn ≤ M.card * Wn :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hM3) (by linarith)
    have := ar1 m s j hm hs hsm
    linarith
  have hsumM : ∀ (f : Fin (n' + 1) → ℕ), ((∑ s' ∈ M, f s' : ℕ) : ℤ) = ∑ s' ∈ M, (f s' : ℤ) := by
    intro f; push_cast; rfl
  have hinZ : ((inSliceBdry S).card : ℤ) =
      ∑ s' : Fin (n' + 1), ((edgeBdry (sliceAt0 S s')).card : ℤ) := by
    rw [hin]; push_cast; rfl
  by_cases hM2 : M.card = 2
  · have hM2z : 2 * Wn ≤ ((inSliceBdry S).card : ℤ) := by
      have := hMinZ; rw [hM2] at this; push_cast at this; linarith
    rcases Nat.eq_zero_or_pos j with hj | hjpos
    · have hN3 : N = (m + 2) * (m + 1) := by
        rw [hNd1, hD1def, hj, show n' = m + 2 by omega]; simp
      by_cases hH0 : H.card = 0
      · obtain ⟨a, b, hab, hMab⟩ := card_eq_two.mp hM2
        wlog hqab : q b ≤ q a generalizing a b
        · exact this b a hab.symm (by rw [hMab, pair_comm]) (by omega)
        have haM : a ∈ M := by rw [hMab]; exact mem_insert_self _ _
        have hbM : b ∈ M := by rw [hMab]; exact mem_insert_of_mem (mem_singleton_self _)
        have hu : univ.erase a = insert b L := by
          ext s'
          rw [mem_erase, mem_insert]
          constructor
          · rintro ⟨hsa, _⟩
            by_cases hsb : s' = b
            · exact Or.inl hsb
            have h1 : s' ∉ M := by rw [hMab]; simp [hsa, hsb]
            have h2 : s' ∉ H := by rw [card_eq_zero.mp hH0]; simp
            rw [memM] at h1; rw [memH] at h2
            exact Or.inr ((memL s').mpr (by omega))
          · rintro (rfl | hs')
            · exact ⟨hab.symm, mem_univ _⟩
            · exact ⟨fun e => disjoint_left.mp dML haM (e ▸ hs'), mem_univ _⟩
        have hbL : b ∉ L := disjoint_left.mp dML hbM
        have haL : a ∉ insert b L := by rw [← hu]; simp
        have h4 := hcross a
        change m * q a ≤ _ + ∑ s' ∈ univ.erase a, q s' at h4
        rw [hu, sum_insert hbL] at h4
        have hsum : (edgeBdry (sliceAt0 S a)).card + ((edgeBdry (sliceAt0 S b)).card +
            ∑ s' ∈ L, (edgeBdry (sliceAt0 S s')).card) ≤ (inSliceBdry S).card := by
          rw [hin, ← sum_insert (f := fun s' => (edgeBdry (sliceAt0 S s')).card) hbL,
            ← sum_insert (f := fun s' => (edgeBdry (sliceAt0 S s')).card) haL]
          exact sum_le_sum_of_subset (subset_univ _)
        have hL3 : 3 * ∑ s' ∈ L, q s' ≤ ∑ s' ∈ L, (edgeBdry (sliceAt0 S s')).card := by
          rw [mul_sum]; exact sum_le_sum fun s' hs' => inL s' hs'
        have ha8 := inM a haM
        have hb8 := inM b hbM
        have hqa := ((memM a).mp haM).1
        have hsumZ : (((edgeBdry (sliceAt0 S a)).card : ℕ) : ℤ) + (((edgeBdry (sliceAt0 S b)).card : ℕ) +
            ((∑ s' ∈ L, (edgeBdry (sliceAt0 S s')).card : ℕ) : ℤ)) ≤ ((inSliceBdry S).card : ℤ) := by
          exact_mod_cast hsum
        have h4Z : (m : ℤ) * q a ≤ ((crossSliceBdry S).card : ℤ) + (q b + ((∑ s' ∈ L, q s' : ℕ) : ℤ)) := by
          exact_mod_cast h4
        have hL3Z : 3 * ((∑ s' ∈ L, q s' : ℕ) : ℤ) ≤ ((∑ s' ∈ L, (edgeBdry (sliceAt0 S s')).card : ℕ) : ℤ) := by
          exact_mod_cast hL3
        have hqaZ : (2 * m + 2 + s : ℤ) ≤ q a := by exact_mod_cast hqa
        have hqbZ : (q b : ℤ) ≤ q a := by exact_mod_cast hqab
        have hSq : (0 : ℤ) ≤ ((∑ s' ∈ L, q s' : ℕ) : ℤ) := Int.natCast_nonneg _
        have hm1 : (0 : ℤ) ≤ (m - 1) * (q a - (2 * m + 2 + s)) :=
          mul_nonneg (by have : (4 : ℤ) ≤ m := by exact_mod_cast hm
                         linarith) (by linarith)
        nlinarith
      · obtain ⟨h0, hh0⟩ := card_pos.mp (Nat.pos_of_ne_zero hH0)
        have hHc : H.card ≤ m := by
          by_contra hc
          have hc' : m + 1 ≤ H.card := by omega
          have h1 : H.card * (N - (2 * m + 1 + s)) ≤ ∑ s' ∈ H, q s' := by
            rw [← smul_eq_mul, ← sum_const]
            exact sum_le_sum fun s' hs' => by have := (memH s').mp hs'; omega
          have h2 : M.card * (2 * m + 2 + s) ≤ ∑ s' ∈ M, q s' := by
            rw [← smul_eq_mul, ← sum_const]
            exact sum_le_sum fun s' hs' => ((memM s').mp hs').1
          have h3 : ∑ s' ∈ M, q s' + ∑ s' ∈ H, q s' ≤ S.card := by
            rw [← sum_union dMH, ← hsumq]
            exact sum_le_sum_of_subset (subset_univ _)
          have hcm1 : (m + 1) * (N - (2 * m + 1 + s)) ≤ H.card * (N - (2 * m + 1 + s)) :=
            Nat.mul_le_mul_right _ hc'
          rw [hM2] at h2
          have hX : (m + 1) * (N - (2 * m + 1 + s)) + 2 * (2 * m + 2 + s) ≤ S.card := by omega
          have hh : 2 * S.card ≤ (m + 3) * N := by
            have e : n' + 1 = m + 3 := by omega
            rw [← e]; exact hhalf
          exact ar8 m s S.card N hm hs hsm hN3 hX hh
        obtain ⟨l0, hl0⟩ := card_pos.mp (show 0 < L.card by omega)
        have h := box {h0} {l0} (by simpa using hh0) (by simpa using hl0) (by simp) (by simp)
        rw [card_singleton, card_singleton] at h
        have hFl : (m + 1) * m ≤ m * D1 := by simpa [hj] using hFlow
        have hZ : (∑ s' ∈ M, (edgeBdry (sliceAt0 S s')).card : ℤ) + (1 * 1 * (m * D1) : ℕ) ≤
            (edgeBdry S).card := by exact_mod_cast h
        have hMs2 : 2 * Wn ≤ ∑ s' ∈ M, ((edgeBdry (sliceAt0 S s')).card : ℤ) := by
          have := hMsumZ; rw [hM2] at this; push_cast at this; linarith
        have := ar4 m s j hm hs hsm
        have hFlZ : ((m : ℤ) + 1) * m ≤ m * D1 := by exact_mod_cast hFl
        push_cast at hZ
        linarith
    · have := ar2 m s j hm hs hsm hjpos
      linarith
  have hM2' : M.card ≤ 1 := by omega
  by_cases hM1 : M.card = 1
  · obtain ⟨s0, hs0⟩ := card_eq_one.mp hM1
    have hsM : s0 ∈ M := by rw [hs0]; exact mem_singleton_self _
    have hmid := inM s0 hsM
    have hqs0 : 2 * m + 2 + s ≤ q s0 := ((memM s0).mp hsM).1
    have hMs : ∑ s' ∈ M, ((edgeBdry (sliceAt0 S s')).card : ℤ) =
        ((edgeBdry (sliceAt0 S s0)).card : ℤ) := by rw [hs0, sum_singleton]
    by_cases hH0 : H.card = 0
    · have hrest : ∀ s' ∈ univ.erase s0, s' ∈ L := by
        intro s' hs'
        have h1 : s' ∉ M := by rw [hs0, mem_singleton]; exact (mem_erase.mp hs').1
        have h2 : s' ∉ H := by rw [card_eq_zero.mp hH0]; simp
        rw [memM] at h1; rw [memH] at h2; rw [memL]; omega
      have h1 : 3 * ∑ s' ∈ univ.erase s0, q s' ≤
          ∑ s' ∈ univ.erase s0, (edgeBdry (sliceAt0 S s')).card := by
        rw [mul_sum]; exact sum_le_sum fun s' hs' => inL s' (hrest s' hs')
      have h2 := add_sum_erase univ (fun s' => (edgeBdry (sliceAt0 S s')).card) (mem_univ s0)
      have h4 := hcross s0
      change m * q s0 ≤ _ + ∑ s' ∈ univ.erase s0, q s' at h4
      have h1Z : 3 * ((∑ s' ∈ univ.erase s0, q s' : ℕ) : ℤ) ≤
          ((∑ s' ∈ univ.erase s0, (edgeBdry (sliceAt0 S s')).card : ℕ) : ℤ) := by exact_mod_cast h1
      have h2Z : ((edgeBdry (sliceAt0 S s0)).card : ℤ) +
          ((∑ s' ∈ univ.erase s0, (edgeBdry (sliceAt0 S s')).card : ℕ) : ℤ) =
          ((inSliceBdry S).card : ℤ) := by
        rw [hin]; exact_mod_cast h2
      have h4Z : (m : ℤ) * q s0 ≤ ((crossSliceBdry S).card : ℤ) +
          ((∑ s' ∈ univ.erase s0, q s' : ℕ) : ℤ) := by exact_mod_cast h4
      have hSq : (0 : ℤ) ≤ ((∑ s' ∈ univ.erase s0, q s' : ℕ) : ℤ) := Int.natCast_nonneg _
      have hqZ : (2 * m + 2 + s : ℤ) ≤ q s0 := by exact_mod_cast hqs0
      have hmid' : Wn ≤ ((edgeBdry (sliceAt0 S s0)).card : ℤ) := hmid
      have : (0 : ℤ) ≤ m * (q s0 - (2 * m + 2 + s)) :=
        mul_nonneg (Int.natCast_nonneg _) (by linarith)
      nlinarith
    · have hLpos : 1 ≤ L.card := by omega
      have hHpos : 1 ≤ H.card := by omega
      obtain ⟨A', hA', B', hB', h3A, h3B, hAB⟩ := box_exists H L 3 hHpos hLpos (by simp)
        (by simp; omega) (by simp) (by simp)
      have h := box A' B' hA' hB' h3A h3B
      rw [hs0, sum_singleton] at h
      have hFl : (m + 1) * m ≤ m * D1 := by
        refine le_trans ?_ hFlow; exact Nat.le_mul_of_pos_right _ (by omega)
      have h3F : 3 * (m * D1) ≤ A'.card * B'.card * (m * D1) := Nat.mul_le_mul_right _ hAB
      have hZ : ((edgeBdry (sliceAt0 S s0)).card : ℤ) + (A'.card * B'.card * (m * D1) : ℕ) ≤
          (edgeBdry S).card := by exact_mod_cast h
      have := ar5 m s hm hs hsm
      have hFlZ : ((m : ℤ) + 1) * m ≤ m * D1 := by exact_mod_cast hFl
      have h3FZ : (3 : ℤ) * (m * D1) ≤ (A'.card * B'.card * (m * D1) : ℕ) := by exact_mod_cast h3F
      have hmid' : Wn ≤ ((edgeBdry (sliceAt0 S s0)).card : ℤ) := hmid
      linarith
  have hM0 : M.card = 0 := by omega
  have hHpos : 1 ≤ H.card := by omega
  have hMe : M = ∅ := card_eq_zero.mp hM0
  by_cases hH1 : H.card = 1
  · obtain ⟨s0, hs0⟩ := card_eq_one.mp hH1
    have hsH : s0 ∈ H := by rw [hs0]; exact mem_singleton_self _
    have hrest : ∀ s' ∈ univ.erase s0, s' ∈ L := by
      intro s' hs'
      have h1 : s' ∉ H := by rw [hs0, mem_singleton]; exact (mem_erase.mp hs').1
      have h2 : s' ∉ M := by rw [hMe]; simp
      rw [memH] at h1; rw [memM] at h2; rw [memL]; omega
    have h1 : 3 * ∑ s' ∈ univ.erase s0, q s' ≤
        ∑ s' ∈ univ.erase s0, (edgeBdry (sliceAt0 S s')).card := by
      rw [mul_sum]; exact sum_le_sum fun s' hs' => inL s' (hrest s' hs')
    have h2 := add_sum_erase univ (fun s' => (edgeBdry (sliceAt0 S s')).card) (mem_univ s0)
    have h4 := hcross s0
    change m * q s0 ≤ _ + ∑ s' ∈ univ.erase s0, q s' at h4
    have h1Z : 3 * ((∑ s' ∈ univ.erase s0, q s' : ℕ) : ℤ) ≤
        ((∑ s' ∈ univ.erase s0, (edgeBdry (sliceAt0 S s')).card : ℕ) : ℤ) := by exact_mod_cast h1
    have h2Z : ((edgeBdry (sliceAt0 S s0)).card : ℤ) +
        ((∑ s' ∈ univ.erase s0, (edgeBdry (sliceAt0 S s')).card : ℕ) : ℤ) =
        ((inSliceBdry S).card : ℤ) := by
      rw [hin]; exact_mod_cast h2
    have h4Z : (m : ℤ) * q s0 ≤ ((crossSliceBdry S).card : ℤ) +
        ((∑ s' ∈ univ.erase s0, q s' : ℕ) : ℤ) := by exact_mod_cast h4
    have hSq : (0 : ℤ) ≤ ((∑ s' ∈ univ.erase s0, q s' : ℕ) : ℤ) := Int.natCast_nonneg _
    have hqs : N ≤ q s0 + (2 * m + 1 + s) := (memH s0).mp hsH
    have hqN0 := hqN s0
    have hbH := inH s0 hsH
    have hbHZ : 3 * ((N : ℤ) - q s0) ≤ ((edgeBdry (sliceAt0 S s0)).card : ℤ) := by
      have : ((3 * (N - q s0) : ℕ) : ℤ) ≤ ((edgeBdry (sliceAt0 S s0)).card : ℤ) := by
        exact_mod_cast hbH
      push_cast [Nat.cast_sub hqN0] at this; exact this
    have hqsZ : (N : ℤ) ≤ q s0 + (2 * m + 1 + s) := by exact_mod_cast hqs
    have h6 := ar6 m s j hm hs hsm N hNlow
    have hm3 : (0 : ℤ) ≤ (m - 3) * (q s0 - ((N : ℤ) - (2 * m + 1 + s))) :=
      mul_nonneg (by have : (4 : ℤ) ≤ m := by exact_mod_cast hm
                     linarith) (by linarith)
    nlinarith
  · have hH2 : 2 ≤ H.card := by omega
    have hLpos : 2 ≤ L.card := by omega
    obtain ⟨A', hA', B', hB', h3A, h3B, hAB⟩ := box_exists H L 6 (by omega) (by omega) (by simp)
      (by simp; omega) (fun _ => hH2) (fun _ => hLpos)
    have h := box A' B' hA' hB' h3A h3B
    rw [hMe, sum_empty, zero_add] at h
    have h6F : 6 * (m * D1) ≤ A'.card * B'.card * (m * D1) := Nat.mul_le_mul_right _ hAB
    have h7 := ar7 m s j hm hs hsm (m * D1) hFlow
    have h6FZ : (6 : ℤ) * ((m * D1 : ℕ) : ℤ) ≤ (A'.card * B'.card * (m * D1) : ℕ) := by
      exact_mod_cast h6F
    have hZ : ((A'.card * B'.card * (m * D1) : ℕ) : ℤ) ≤ (edgeBdry S).card := by exact_mod_cast h
    linarith

end Arrangement.ThirdRowStep
