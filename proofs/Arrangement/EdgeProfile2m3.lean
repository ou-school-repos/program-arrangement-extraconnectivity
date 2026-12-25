import Arrangement.EdgeSmallProfile

/-!
# Most edges on `2m+3` words of `A(m+k,k)`

For `m ≥ 4` and `|S| = 2m+3`, twice the number of edges inside `S` is at most
`2m² + 4m + 4`.  The bound does not depend on `k`.

Take a largest proper slice `A`.  If it has at least `m+2` words, or between `4`
and `m`, split it off.  With at most `3` words every degree is at most `4`.  With
`m+1` words, either some word outside has no neighbor in `A`, or every word outside
has exactly one, so that the `m+2` words outside have minimum degree `2` among
themselves, which caps their edges.
-/

set_option autoImplicit false

namespace Arrangement.EdgeSmall

open Finset Arrangement.EdgeConnectivity
open scoped Classical

noncomputable section

variable {k : ℕ}

lemma card_nbrs_split {n : ℕ} (S P : Finset (ArrVertex n k)) (hP : P ⊆ S) (u : ArrVertex n k) :
    (nbrs u ∩ S).card = (nbrs u ∩ P).card + (nbrs u ∩ (S \ P)).card := by
  rw [← card_union_of_disjoint, ← inter_union_distrib_left, union_sdiff_of_subset hP]
  exact Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff

/-- Splitting off a slice. -/
lemma inner2_slice_split {n : ℕ} (S : Finset (ArrVertex n k)) (p : Fin k) (s : Fin n) :
    inner2 S ≤ inner2 (S.filter fun v => v.1 p = s) +
      inner2 (S \ S.filter fun v => v.1 p = s) + 2 * (S \ S.filter fun v => v.1 p = s).card := by
  refine inner2_split S _ (filter_subset _ _) fun u hu => ?_
  obtain ⟨huS, hu'⟩ := mem_sdiff.mp hu
  exact card_nbrs_slice_le_one S p s u fun h => hu' (mem_filter.mpr ⟨huS, h⟩)

/-- A largest proper slice. -/
lemma exists_max_slice {n : ℕ} (T : Finset (ArrVertex n k)) (h2 : 2 ≤ T.card) :
    ∃ p s, (T.filter fun v => v.1 p = s).card < T.card ∧
      ∀ p' s', (T.filter fun v => v.1 p' = s').card < T.card →
        (T.filter fun v => v.1 p' = s').card ≤ (T.filter fun v => v.1 p = s).card := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨p, hp⟩ : ∃ p, x.1 p ≠ y.1 p := by
    by_contra h
    push Not at h
    exact hxy (val_eq_of_agree h)
  have hne : (univ.filter fun z : Fin k × Fin n =>
      (T.filter fun v => v.1 z.1 = z.2).card < T.card).Nonempty := by
    by_cases h : x.1 p = y.1 p
    · exact absurd h hp
    refine ⟨(p, x.1 p), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact card_lt_card ((filter_ssubset).mpr ⟨y, hy, fun h' => hp h'.symm⟩)
  obtain ⟨⟨p, s⟩, hz, hmax⟩ := exists_max_image _
    (fun z : Fin k × Fin n => (T.filter fun v => v.1 z.1 = z.2).card) hne
  refine ⟨p, s, (mem_filter.mp hz).2, fun p' s' h => ?_⟩
  exact hmax (p', s') (mem_filter.mpr ⟨mem_univ _, h⟩)

/-- If every proper slice has at most `M` words, every degree is at most `2M-2`. -/
lemma deg_le_slices {m : ℕ} (T : Finset (ArrVertex (m + k) k)) (hT : m + 2 ≤ T.card)
    (M : ℕ)
    (hM : ∀ p s, (T.filter fun v => v.1 p = s).card < T.card →
      (T.filter fun v => v.1 p = s).card ≤ M) :
    ∀ u ∈ T, (nbrs u ∩ T).card ≤ 2 * M - 2 := by
  intro u hu
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨p, hp⟩ : ∃ p, x.1 p ≠ y.1 p := by
    by_contra h
    push Not at h
    exact hxy (val_eq_of_agree h)
  set A := T.filter (fun v => v.1 p = u.1 p) with hA
  have huA : u ∈ A := mem_filter.mpr ⟨hu, rfl⟩
  have hAM : A.card ≤ M := by
    refine hM p (u.1 p) (card_lt_card ((filter_ssubset).mpr ?_))
    by_cases h : x.1 p = u.1 p
    · exact ⟨y, hy, fun h' => hp (h.trans h'.symm)⟩
    · exact ⟨x, hx, h⟩
  set L := T.filter (fun v => ∀ r, r ≠ p → v.1 r = u.1 r) with hL
  have huL : u ∈ L := mem_filter.mpr ⟨hu, fun _ _ => rfl⟩
  have hLM : L.card ≤ M := by
    obtain ⟨q, hq, hlt⟩ : ∃ q, q ≠ p ∧
        (T.filter fun v => v.1 q = u.1 q).card < T.card := by
      by_contra h
      push Not at h
      have hall : T ⊆ L := by
        intro v hv
        refine mem_filter.mpr ⟨hv, fun r hr => ?_⟩
        have h1 := h r hr
        have h2 : T.filter (fun w => w.1 r = u.1 r) = T :=
          eq_of_subset_of_card_le (filter_subset _ _) h1
        have : v ∈ T.filter (fun w => w.1 r = u.1 r) := by rw [h2]; exact hv
        exact (mem_filter.mp this).2
      have h1 := card_le_card hall
      have h2 := card_line_le T p u (Nat.le_add_left k m)
      rw [Nat.add_sub_cancel] at h2
      change L.card ≤ m + 1 at h2
      omega
    refine le_trans (card_le_card fun v hv => ?_) (hM q (u.1 q) hlt)
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2 q hq⟩
  have hsub : nbrs u ∩ T ⊆ A.erase u ∪ L.erase u := by
    intro v hv
    have hne := (mem_erase.mp (nbrs_inter_subset T u hv)).1
    obtain ⟨hadj, hvS⟩ := mem_inter.mp hv
    rw [mem_nbrs] at hadj
    by_cases hvp : u.1 p = v.1 p
    · exact mem_union_left _ (mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hvS, hvp.symm⟩⟩)
    · refine mem_union_right _ (mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hvS, fun r hr => ?_⟩⟩)
      exact (agree_of_adj_of_ne hadj hvp r hr).symm
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_erase_of_mem huA, card_erase_of_mem huL] at h1
  have : 1 ≤ A.card := card_pos.mpr ⟨u, huA⟩
  omega

/-- `m+2` words of minimum degree `2` have at most `(m+1)m` edge ends. -/
lemma inner2_m2_mindeg {m : ℕ} (hm : 3 ≤ m) (B : Finset (ArrVertex (m + k) k))
    (hB : B.card = m + 2) (hdeg : ∀ b ∈ B, 2 ≤ (nbrs b ∩ B).card) :
    inner2 B ≤ (m + 1) * m := by
  obtain ⟨p, s, hlt, hmax⟩ := exists_max_slice B (by omega)
  set P := B.filter (fun v => v.1 p = s) with hP
  have hPB : P ⊆ B := filter_subset _ _
  have hsum := card_sdiff_add_card_eq_card hPB
  have hsplit := inner2_slice_split B p s
  rw [← hP] at hsplit
  have hrest := inner2_le_complete (B \ P)
  have hPc := inner2_le_complete P
  by_cases h2 : P.card ≤ 2
  · have hd := deg_le_slices B (by omega) P.card hmax
    have h := (sum_le_card_nsmul B _ (2 * P.card - 2) hd).trans_eq (smul_eq_mul ..)
    change inner2 B ≤ _ at h
    rw [hB] at h
    have : (m + 2) * (2 * P.card - 2) ≤ (m + 2) * 2 :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  by_cases h3 : P.card = m + 1
  · exfalso
    have hc : (B \ P).card = 1 := by omega
    obtain ⟨w, hw⟩ := card_eq_one.mp hc
    have hwB : w ∈ B \ P := by rw [hw]; exact mem_singleton_self _
    have h1 : (nbrs w ∩ P).card ≤ 1 := by
      obtain ⟨hwS, hw'⟩ := mem_sdiff.mp hwB
      exact card_nbrs_slice_le_one B p s w fun h => hw' (mem_filter.mpr ⟨hwS, h⟩)
    have h0 : (nbrs w ∩ (B \ P)).card = 0 := by
      have := card_le_card (nbrs_inter_subset (B \ P) w)
      rw [card_erase_of_mem hwB, hc] at this
      omega
    have := hdeg w (mem_sdiff.mp hwB).1
    rw [card_nbrs_split B P hPB w] at this
    omega
  · have hle : P.card ≤ m := by omega
    have hge : 3 ≤ P.card := by omega
    obtain ⟨c, hc⟩ : ∃ c, (B \ P).card = c := ⟨_, rfl⟩
    rw [hc] at hrest hsplit hsum
    have e : (0 : ℤ) ≤ ((P.card : ℤ) - 3) * (m - P.card) :=
      mul_nonneg (by omega) (by omega)
    have hcz : (c : ℤ) = m + 2 - P.card := by omega
    have hP1 : 1 ≤ P.card := by omega
    have hc1 : 1 ≤ c := by omega
    have hPc' : (inner2 P : ℤ) ≤ P.card * ((P.card : ℤ) - 1) := by
      have := hPc
      zify [hP1] at this
      exact this
    have hrest' : (inner2 (B \ P) : ℤ) ≤ c * ((c : ℤ) - 1) := by
      have := hrest
      zify [hc1] at this
      exact this
    have hsplit' : (inner2 B : ℤ) ≤ inner2 P + inner2 (B \ P) + 2 * c := by
      exact_mod_cast hsplit
    rw [hcz] at hrest' hsplit'
    have : (inner2 B : ℤ) ≤ ((m : ℤ) + 1) * m := by nlinarith
    exact_mod_cast this

/-- **Edge profile at `2m+3`.** -/
theorem inner2_2m3 {m : ℕ} (hm : 4 ≤ m) (S : Finset (ArrVertex (m + k) k))
    (hS : S.card = 2 * m + 3) : inner2 S ≤ 2 * m * m + 4 * m + 4 := by
  by_cases hC : ∃ u ∈ S, (nbrs u ∩ S).card ≤ 2
  · obtain ⟨u, hu, hdeg⟩ := hC
    have hcard := card_erase_of_mem hu
    have h := inner2_two_lines (m := m) (by omega) (S.erase u) (by omega)
    have := inner2_erase S u hu
    nlinarith
  push Not at hC
  obtain ⟨p, s, hlt, hmax⟩ := exists_max_slice S (by omega)
  set A := S.filter (fun v => v.1 p = s) with hA
  have hAS : A ⊆ S := filter_subset _ _
  have hsum := card_sdiff_add_card_eq_card hAS
  have hsplit := inner2_slice_split S p s
  rw [← hA] at hsplit
  have h1 : ∀ u ∈ S \ A, (nbrs u ∩ A).card ≤ 1 := by
    intro u hu
    obtain ⟨huS, hu'⟩ := mem_sdiff.mp hu
    exact card_nbrs_slice_le_one S p s u fun h => hu' (mem_filter.mpr ⟨huS, h⟩)
  have hAc := inner2_le_complete A
  have hBc := inner2_le_complete (S \ A)
  obtain ⟨c, hc⟩ : ∃ c, (S \ A).card = c := ⟨_, rfl⟩
  rw [hc] at hBc hsplit hsum
  by_cases hbig : m + 2 ≤ A.card
  · by_cases htop : A.card = 2 * m + 2
    · have hP := inner2_two_lines (m := m) (by omega) A htop
      have hc1 : c = 1 := by omega
      subst hc1
      have hB0 : inner2 (S \ A) ≤ 0 := by simpa using hBc
      nlinarith
    · have hP := inner2_le_profile (m := m) A (by omega)
      rw [profile_top (by omega)] at hP
      obtain ⟨d, hd⟩ : ∃ d, A.card = m + 2 + d := ⟨A.card - (m + 2), by omega⟩
      rw [hd, show m + 2 + d - m = d + 2 by omega, show d + 2 - 1 = d + 1 by omega] at hP
      have hcd : c = m + 1 - d := by omega
      have hc1 : 1 ≤ c := by omega
      have hdm : d ≤ m - 1 := by omega
      zify [hc1] at hBc
      have e : (0 : ℤ) ≤ (d : ℤ) * (m - d) := mul_nonneg (by positivity) (by omega)
      have hcz : (c : ℤ) = m + 1 - d := by omega
      rw [hcz] at hBc
      have hs' : (inner2 S : ℤ) ≤ inner2 A + inner2 (S \ A) + 2 * ((m : ℤ) + 1 - d) := by
        rw [← hcz]; exact_mod_cast hsplit
      have hP' : (inner2 A : ℤ) ≤ (m + 1) * m + (d + 2) * (d + 1) := by exact_mod_cast hP
      have : (inner2 S : ℤ) ≤ 2 * m * m + 4 * m + 4 := by nlinarith
      exact_mod_cast this
  by_cases htight : A.card = m + 1
  · have hc2 : c = m + 2 := by omega
    subst hc2
    have hBp := inner2_le_profile (m := m) (S \ A) (by omega)
    rw [show (S \ A).card = m + 2 by omega, profile_top (by omega),
      show m + 2 - m = 2 by omega] at hBp
    rw [htight, show m + 1 - 1 = m by omega] at hAc
    by_cases hall : ∀ b ∈ S \ A, (nbrs b ∩ A).card = 1
    · have hmd := inner2_m2_mindeg (m := m) (by omega) (S \ A) hc fun b hb => by
        have := hC b (mem_sdiff.mp hb).1
        rw [card_nbrs_split S A hAS b, hall b hb] at this
        omega
      nlinarith
    · push Not at hall
      obtain ⟨b0, hb0, hne⟩ := hall
      have hb0' : (nbrs b0 ∩ A).card = 0 := by
        have := h1 b0 hb0
        omega
      have hsplit2 := inner2_split_eq S A hAS
      have hswap := sum_nbrs_swap A (S \ A)
      have hle : ∑ v ∈ S \ A, (nbrs v ∩ A).card ≤ m + 1 := by
        rw [← sum_erase_add _ _ hb0, hb0']
        have := (sum_le_card_nsmul ((S \ A).erase b0) (fun v => (nbrs v ∩ A).card) 1
          fun v hv => h1 v (mem_of_mem_erase hv))
        rw [smul_eq_mul, card_erase_of_mem hb0, hc] at this
        omega
      rw [hswap] at hsplit2
      nlinarith
  by_cases h4 : 4 ≤ A.card
  · have hP : A.card ≤ m := by omega
    have hBp := inner2_le_profile (m := m) (S \ A) (by omega)
    rw [profile_top (by omega), hc] at hBp
    obtain ⟨x, hx⟩ : ∃ x, c = m + x := ⟨c - m, by omega⟩
    rw [hx] at hBp hsplit hsum
    rw [show m + x - m = x by omega] at hBp
    have hAc' : inner2 A ≤ A.card * (A.card - 1) := hAc
    have hx3 : x = m + 3 - A.card := by omega
    have e : (0 : ℤ) ≤ ((A.card : ℤ) - 4) * (m - A.card) := mul_nonneg (by omega) (by omega)
    have hA1 : 1 ≤ A.card := by omega
    zify [hA1] at hAc'
    have hx1 : 1 ≤ x := by omega
    have hxz : (x : ℤ) = m + 3 - A.card := by omega
    have hBp' : (inner2 (S \ A) : ℤ) ≤ (m + 1) * m + x * ((x : ℤ) - 1) := by
      have : inner2 (S \ A) ≤ (m + 1) * m + x * (x - 1) := hBp
      zify [hx1] at this
      exact this
    have hs' : (inner2 S : ℤ) ≤ inner2 A + inner2 (S \ A) + 2 * (m + x) := by
      exact_mod_cast hsplit
    rw [hxz] at hBp' hs'
    have : (inner2 S : ℤ) ≤ 2 * m * m + 4 * m + 4 := by nlinarith
    exact_mod_cast this
  · have hd := deg_le_slices S (by omega) A.card hmax
    have h := (sum_le_card_nsmul S _ (2 * A.card - 2) hd).trans_eq (smul_eq_mul ..)
    change inner2 S ≤ _ at h
    rw [hS] at h
    have : (2 * m + 3) * (2 * A.card - 2) ≤ (2 * m + 3) * 4 :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith

end

end Arrangement.EdgeSmall
