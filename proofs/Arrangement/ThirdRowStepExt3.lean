import Arrangement.ThirdRowStepExt2

/-!
# The third-row window step at `s ∈ {m - 2, m - 1}`

The heavy/middle/light induction step with the middle-slice bound `W - e`, where `e = 2` only at
`k' = 2` (there the `3m² - 3m` bound `window_two_M0` replaces `W_s(2) = 3m² - 3m + 2`), and the
exact value `W` at `|T| = 2m + 2 + s` (`ihD`).
-/

set_option autoImplicit false

namespace Arrangement.ThirdRowStepExt3

open Finset Relation Arrangement Arrangement.EdgeSmall Arrangement.EdgeConnectivity
  Arrangement.ThirdRowWindow Arrangement.ThirdRowStep Arrangement.ThirdRowStepExt
  Arrangement.ThirdRowStepExt2
open scoped Classical

/-- A slice of at most `3m` words keeps `3 q` boundary edges (`n = m + k'`). -/
lemma slice_bdry_three_wrap (m k' n : ℕ) (hm : 4 ≤ m) (hk' : 2 ≤ k') (hn : n = m + k')
    (U : Finset (ArrVertex n k')) (hU : U.card ≤ 3 * m) : 3 * U.card ≤ (edgeBdry U).card := by
  subst hn
  exact slice_bdry_three_ext m k' hm hk' U hU

set_option maxHeartbeats 4000000 in
/-- The induction step when some first-coordinate slice has more than `2m+1+s` words. -/
theorem third_window_step_ext (m s k' : ℕ) (hm : 4 ≤ m) (hs : m ≤ s + 2) (hsm : s + 1 ≤ m)
    (hk' : 2 ≤ k') (e : ℕ) (he : e = 0 ∨ (k' = 2 ∧ e = 2))
    (ih : ∀ T : Finset (ArrVertex (k' + m) k'), 2 * m + 2 + s ≤ T.card →
      2 * T.card ≤ (k' + m).descFactorial k' → W m s k' - e ≤ ((edgeBdry T).card : ℤ))
    (ihD : ∀ T : Finset (ArrVertex (k' + m) k'), T.card = 2 * m + 2 + s →
      2 * T.card ≤ (k' + m).descFactorial k' → W m s k' ≤ ((edgeBdry T).card : ℤ))
    (S : Finset (ArrVertex (k' + m + 1) (k' + 1)))
    (hhalf : 2 * S.card ≤ (k' + m + 1) * (k' + m).descFactorial k')
    (hbig : ∃ s0, 2 * m + 2 + s ≤ (sliceAt0 S s0).card) :
    W m s (k' + 1) ≤ ((edgeBdry S).card : ℤ) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k' = j + 2 := ⟨k' - 2, by omega⟩
  have he' : e = 0 ∨ (j = 0 ∧ e = 2) := by
    rcases he with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, h2⟩
  generalize hn' : j + 2 + m = n' at S ih ihD hhalf hbig
  set N := Fintype.card (ArrVertex n' (j + 2)) with hN
  have hNd : N = n'.descFactorial (j + 2) := card_arrVertex _ _
  rw [← hNd] at hhalf ih ihD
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
    slice_bdry_three_wrap m (j + 2) n' hm (by omega) (by omega) T (by omega)
  have inL : ∀ s' ∈ L, 3 * q s' ≤ (edgeBdry (sliceAt0 S s')).card :=
    fun s' hs' => light _ ((memL s').mp hs')
  have inH : ∀ s' ∈ H, 3 * (N - q s') ≤ (edgeBdry (sliceAt0 S s')).card := by
    intro s' hs'
    have hc : (univ \ sliceAt0 S s').card = N - q s' := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
    rw [← card_edgeBdry_compl, ← hc]
    exact light _ (by rw [hc]; have := (memH s').mp hs'; omega)
  have inM : ∀ s' ∈ M, Wn - e ≤ ((edgeBdry (sliceAt0 S s')).card : ℤ) := by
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
  have hW0 : (e : ℤ) ≤ Wn := ar3e m s j e hm hs hsm he'
  have hbZ : ((edgeBdry S).card : ℤ) = ((inSliceBdry S).card : ℤ) + (crossSliceBdry S).card := by
    exact_mod_cast hsplit
  have hMsumZ : (M.card : ℤ) * (Wn - e) ≤ ∑ s' ∈ M, ((edgeBdry (sliceAt0 S s')).card : ℤ) := by
    calc (M.card : ℤ) * (Wn - e) = ∑ _s' ∈ M, (Wn - e) := by simp; ring
      _ ≤ _ := sum_le_sum inM
  have hMinZ : (M.card : ℤ) * (Wn - e) ≤ ((inSliceBdry S).card : ℤ) := by
    rw [hin]
    push_cast
    refine hMsumZ.trans ?_
    exact_mod_cast sum_le_sum_of_subset (f := fun s' => (edgeBdry (sliceAt0 S s')).card) (subset_univ M)
  have hcr0 : (0 : ℤ) ≤ (crossSliceBdry S).card := by positivity
  by_cases hM3 : 3 ≤ M.card
  · have h3 : (3 : ℤ) * (Wn - e) ≤ M.card * (Wn - e) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hM3) (by linarith)
    have := ar1e m s j e hm hs hsm he'
    linarith
  have hsumM : ∀ (f : Fin (n' + 1) → ℕ), ((∑ s' ∈ M, f s' : ℕ) : ℤ) = ∑ s' ∈ M, (f s' : ℤ) := by
    intro f; push_cast; rfl
  have hinZ : ((inSliceBdry S).card : ℤ) =
      ∑ s' : Fin (n' + 1), ((edgeBdry (sliceAt0 S s')).card : ℤ) := by
    rw [hin]; push_cast; rfl
  by_cases hM2 : M.card = 2
  · have hM2z : 2 * (Wn - e) ≤ ((inSliceBdry S).card : ℤ) := by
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
        have h1e := ar1e m s j e hm hs hsm he'
        have hm4 : (4 : ℤ) ≤ m := by exact_mod_cast hm
        have hD0 : (0 : ℤ) ≤ 2 * m + 2 + s := by positivity
        have he0 : (0 : ℤ) ≤ e := Int.natCast_nonneg _
        have hkey : (2 * m + 2 + s : ℤ) + 2 * e ≤ Wn := by
          have : (4 : ℤ) * (2 * m + 2 + s) ≤ m * (2 * m + 2 + s) := by nlinarith
          have he2 : (e : ℤ) ≤ 2 := by rcases he' with h | ⟨_, h⟩ <;> subst h <;> norm_num
          nlinarith
        linarith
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
          exact ar8e m s j e hm hs hsm he' S.card N hN3 hX hh
        obtain ⟨l0, hl0⟩ := card_pos.mp (show 0 < L.card by omega)
        have h := box {h0} {l0} (by simpa using hh0) (by simpa using hl0) (by simp) (by simp)
        rw [card_singleton, card_singleton] at h
        have hFl : (m + 1) * m ≤ m * D1 := by simpa [hj] using hFlow
        have hZ : (∑ s' ∈ M, (edgeBdry (sliceAt0 S s')).card : ℤ) + (1 * 1 * (m * D1) : ℕ) ≤
            (edgeBdry S).card := by exact_mod_cast h
        have hMs2 : 2 * (Wn - e) ≤ ∑ s' ∈ M, ((edgeBdry (sliceAt0 S s')).card : ℤ) := by
          have := hMsumZ; rw [hM2] at this; push_cast at this; linarith
        have := ar4e m s j e hm hs hsm he'
        have hFlZ : ((m : ℤ) + 1) * m ≤ m * D1 := by exact_mod_cast hFl
        push_cast at hZ
        linarith
    · have he0 : e = 0 := by rcases he' with h | ⟨h1, _⟩ <;> [exact h; omega]
      have := ar2e m s j e hm hs hsm he' hjpos he0
      have he0z : (e : ℤ) = 0 := by exact_mod_cast he0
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
      have hmid' : Wn - e ≤ ((edgeBdry (sliceAt0 S s0)).card : ℤ) := hmid
      have : (0 : ℤ) ≤ m * (q s0 - (2 * m + 2 + s)) :=
        mul_nonneg (Int.natCast_nonneg _) (by linarith)
      by_cases hqD : q s0 = 2 * m + 2 + s
      · have hfull : Wn ≤ ((edgeBdry (sliceAt0 S s0)).card : ℤ) :=
          ihD _ hqD (by have h' : (sliceAt0 S s0).card = 2 * m + 2 + s := hqD; omega)
        have hqDz : (q s0 : ℤ) = 2 * m + 2 + s := by exact_mod_cast hqD
        nlinarith
      · have hq1 : (2 * m + 2 + s + 1 : ℤ) ≤ q s0 := by
          have : 2 * m + 2 + s + 1 ≤ q s0 := by omega
          exact_mod_cast this
        have he2 : (e : ℤ) ≤ 2 := by rcases he' with h | ⟨_, h⟩ <;> subst h <;> norm_num
        have hm4 : (4 : ℤ) ≤ m := by exact_mod_cast hm
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ m by omega) (show (0 : ℤ) ≤ q s0 - (2 * m + 2 + s) - 1 by linarith)]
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
      have := ar5e m s j e hm hs hsm he'
      have hFlZ : ((m : ℤ) + 1) * m ≤ m * D1 := by exact_mod_cast hFl
      have h3FZ : (3 : ℤ) * (m * D1) ≤ (A'.card * B'.card * (m * D1) : ℕ) := by exact_mod_cast h3F
      have hmid' : Wn - e ≤ ((edgeBdry (sliceAt0 S s0)).card : ℤ) := hmid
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
    have h6 := ar6e m s j e hm hs hsm he' N hNlow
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
    have h7 := ar7e m s j e hm hs hsm he' (m * D1) hFlow
    have h6FZ : (6 : ℤ) * ((m * D1 : ℕ) : ℤ) ≤ (A'.card * B'.card * (m * D1) : ℕ) := by
      exact_mod_cast h6F
    have hZ : ((A'.card * B'.card * (m * D1) : ℕ) : ℤ) ≤ (edgeBdry S).card := by exact_mod_cast h
    linarith


end Arrangement.ThirdRowStepExt3
