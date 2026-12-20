import Arrangement.EdgeZeroSlackBase

/-!
# Most edges on a small vertex set of `A(m+k,k)`

For `|S| = R ≤ 2m+1`, twice the number of edges inside `S` is at most `R(R-1)`
if `R ≤ m+1` and `(m+1)m + (R-m)(R-m-1)` if `R ≥ m+1`: a full line, then a
second partial line. The bound does not depend on `k`.

Induction on `R`, with `p` a coordinate on which `S` is not constant and
`t = R - m - 1`. If some slice at `p`, or some line, has more than `t` words but
not all of `S`, split it off: a word outside it has at most one neighbor inside.
If some word has at most `t` neighbors, delete it. Otherwise let `f` be the
longest line. The `f(t+2-f)` outside neighbors of that line are distinct, so
`2t ≤ m+1`; split off the line and bound the other degrees by `t+f-2`.
-/

set_option autoImplicit false

namespace Arrangement.EdgeSmall

open Finset Arrangement.EdgeConnectivity
open scoped Classical

noncomputable section

variable {n k : ℕ}

/-- Twice the number of edges inside `S`. -/
def inner2 (S : Finset (ArrVertex n k)) : ℕ := ∑ u ∈ S, (nbrs u ∩ S).card

/-- Twice the extremal edge count. -/
def profile (m R : ℕ) : ℕ :=
  if R ≤ m + 1 then R * (R - 1) else (m + 1) * m + (R - m) * (R - m - 1)

lemma mem_nbrs {u v : ArrVertex n k} : v ∈ nbrs u ↔ arr_adjacent u v := by
  simp [nbrs]

lemma nbrs_inter_subset (S : Finset (ArrVertex n k)) (u : ArrVertex n k) :
    nbrs u ∩ S ⊆ S.erase u := by
  intro v hv
  obtain ⟨h1, h2⟩ := mem_inter.mp hv
  refine mem_erase.mpr ⟨fun h => arr_adjacent_irrefl u ?_, h2⟩
  have h3 := mem_nbrs.mp h1
  rwa [h] at h3

lemma inner2_le_complete (S : Finset (ArrVertex n k)) :
    inner2 S ≤ S.card * (S.card - 1) := by
  refine (sum_le_card_nsmul S _ (S.card - 1) fun u hu => ?_).trans_eq (smul_eq_mul ..)
  exact (card_le_card (nbrs_inter_subset S u)).trans_eq (card_erase_of_mem hu)

lemma sum_nbrs_swap (A B : Finset (ArrVertex n k)) :
    ∑ u ∈ A, (nbrs u ∩ B).card = ∑ v ∈ B, (nbrs v ∩ A).card := by
  have key : ∀ (A B : Finset (ArrVertex n k)),
      ∑ u ∈ A, (nbrs u ∩ B).card =
        ∑ u ∈ A, ∑ v ∈ B, if arr_adjacent u v then 1 else 0 := by
    intro A B
    refine sum_congr rfl fun u _ => ?_
    rw [← card_filter]
    congr 1
    ext v
    simp [mem_nbrs, and_comm]
  rw [key, key, sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  exact if_congr ⟨arr_adjacent_symm, arr_adjacent_symm⟩ rfl rfl

/-- Splitting off `P` when outside words have at most one neighbor in `P`. -/
lemma inner2_split (S P : Finset (ArrVertex n k)) (hP : P ⊆ S)
    (h1 : ∀ u ∈ S \ P, (nbrs u ∩ P).card ≤ 1) :
    inner2 S ≤ inner2 P + inner2 (S \ P) + 2 * (S \ P).card := by
  have hcard : ∀ u : ArrVertex n k,
      (nbrs u ∩ S).card = (nbrs u ∩ P).card + (nbrs u ∩ (S \ P)).card := by
    intro u
    rw [← card_union_of_disjoint, ← inter_union_distrib_left, union_sdiff_of_subset hP]
    exact Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff
  have hswap := sum_nbrs_swap P (S \ P)
  have hle : ∑ v ∈ S \ P, (nbrs v ∩ P).card ≤ (S \ P).card :=
    (sum_le_card_nsmul _ _ 1 h1).trans_eq (by simp)
  have hS : inner2 S = ∑ u ∈ P, (nbrs u ∩ S).card + ∑ u ∈ S \ P, (nbrs u ∩ S).card := by
    rw [inner2, add_comm, sum_sdiff hP]
  simp only [hcard, sum_add_distrib] at hS
  unfold inner2 at *
  simp only [hcard]
  simp only [hcard] at hS
  omega

lemma val_eq_of_agree {u v : ArrVertex n k} (h : ∀ r, u.1 r = v.1 r) : u = v :=
  Subtype.ext (funext h)

/-- A word outside a slice has at most one neighbor in it. -/
lemma card_nbrs_slice_le_one (T : Finset (ArrVertex n k)) (p : Fin k) (s : Fin n)
    (u : ArrVertex n k) (hu : u.1 p ≠ s) :
    (nbrs u ∩ T.filter (fun v => v.1 p = s)).card ≤ 1 := by
  refine card_le_one.mpr fun v hv w hw => ?_
  simp only [mem_inter, mem_nbrs, mem_filter] at hv hw
  refine val_eq_of_agree fun r => ?_
  by_cases hr : r = p
  · rw [hr, hv.2.2, hw.2.2]
  have hv' := agree_of_adj_of_ne hv.1 (p := p) (hv.2.2 ▸ hu) r hr
  have hw' := agree_of_adj_of_ne hw.1 (p := p) (hw.2.2 ▸ hu) r hr
  exact hv'.symm.trans hw'

/-- A word outside a line has at most one neighbor on it. -/
lemma card_nbrs_line_le_one (T : Finset (ArrVertex n k)) (p : Fin k)
    (w u : ArrVertex n k) (hu : ¬ ∀ r, r ≠ p → u.1 r = w.1 r) :
    (nbrs u ∩ T.filter (fun v => ∀ r, r ≠ p → v.1 r = w.1 r)).card ≤ 1 := by
  push Not at hu
  obtain ⟨j, hj, hjw⟩ := hu
  refine card_le_one.mpr fun v hv v' hv' => ?_
  simp only [mem_inter, mem_nbrs, mem_filter] at hv hv'
  have key : ∀ z : ArrVertex n k, arr_adjacent u z → (∀ r, r ≠ p → z.1 r = w.1 r) →
      ∀ r, z.1 r = if r = j then w.1 j else u.1 r := by
    intro z hz hzw r
    split_ifs with hr
    · rw [hr]; exact hzw j hj
    · exact (agree_of_adj_of_ne hz (p := j) (by rw [hzw j hj]; exact hjw) r hr).symm
  refine val_eq_of_agree fun r => ?_
  rw [key v hv.1 hv.2.2, key v' hv'.1 hv'.2.2]

/-- A line of `A(n,k)` has at most `n - k + 1` words. -/
lemma card_line_le (T : Finset (ArrVertex n k)) (p : Fin k) (w : ArrVertex n k)
    (hkn : k ≤ n) :
    (T.filter (fun v => ∀ r, r ≠ p → v.1 r = w.1 r)).card ≤ n - k + 1 := by
  set used := (univ.erase p).image w.1 with hused
  have hcard : used.card = k - 1 := by
    rw [hused, card_image_of_injective _ w.2, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
  have h : (T.filter (fun v => ∀ r, r ≠ p → v.1 r = w.1 r)).card ≤ (univ \ used).card := by
    refine card_le_card_of_injOn (fun v => v.1 p) (fun v hv => ?_) fun a ha b hb hab => ?_
    · have hv' := (mem_filter.mp hv).2
      refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
      obtain ⟨r, hr, hrv⟩ := mem_image.mp hmem
      have hrp := (mem_erase.mp hr).1
      exact hrp (v.2 ((hv' r hrp).trans hrv))
    · refine val_eq_of_agree fun r => ?_
      by_cases hr : r = p
      · rw [hr]; exact hab
      · rw [(mem_filter.mp ha).2 r hr, (mem_filter.mp hb).2 r hr]
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard] at h
  have := p.pos
  omega

/-- The two-clique inequality behind both splits. -/
lemma split_arith {m a b : ℕ} (hb : b ≤ m) (ha : a + b ≤ 2 * m + 1)
    (hab : m + 1 ≤ a + b) :
    profile m a + b * (b - 1) + 2 * b ≤ profile m (a + b) := by
  have htwo : b * (b - 1) + 2 * b = b * (b + 1) := by
    cases b with
    | zero => rfl
    | succ c => rw [Nat.add_sub_cancel]; ring
  rw [add_assoc, htwo]
  have key : ∀ x y : ℕ, x * (x - 1) = y → (y : ℤ) = x * ((x : ℤ) - 1) := by
    intro x y h
    subst h
    cases x with
    | zero => simp
    | succ c => push_cast [Nat.add_sub_cancel]; ring
  have htop : profile m (a + b) = (m + 1) * m + (a + b - m) * (a + b - m - 1) := by
    unfold profile
    split_ifs with h
    · have h' : a + b = m + 1 := by omega
      rw [h', Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      simp
    · rfl
  rw [htop]
  have h3 := key (a + b - m) _ rfl
  rw [Nat.cast_sub (by omega)] at h3
  push_cast at h3
  unfold profile
  split_ifs with h
  · have h1 := key a _ rfl
    zify [h1]
    rw [h3]
    have e1 : (0 : ℤ) ≤ (m + 1 - a) * (a + b - m - 1) :=
      mul_nonneg (by omega) (by omega)
    nlinarith [h1]
  · have h2 := key (a - m) _ rfl
    rw [Nat.cast_sub (by omega)] at h2
    zify
    push_cast at h2 h3 ⊢
    rw [h2, h3]
    have e1 : (0 : ℤ) ≤ (a - m - 1) * b := mul_nonneg (by omega) (by omega)
    nlinarith

lemma profile_top {m R : ℕ} (h : m + 1 ≤ R) :
    profile m R = (m + 1) * m + (R - m) * (R - m - 1) := by
  unfold profile
  split_ifs with h'
  · have h1 : R = m + 1 := by omega
    subst h1
    simp
  · rfl

/-- Deleting one word of degree at most `R - m - 1`. -/
lemma profile_succ {m t : ℕ} :
    profile m (m + t + 1) + 2 * (t + 1) = profile m (m + t + 2) := by
  rw [profile_top (by omega), profile_top (by omega),
    show m + t + 1 - m = t + 1 by omega, show m + t + 2 - m = t + 2 by omega,
    show t + 1 - 1 = t by omega, show t + 2 - 1 = t + 1 by omega]
  ring

/-- The bound after splitting off a longest line of `f` words. -/
lemma peel_arith {m t f n : ℕ} (hf : 1 ≤ f) (ht : 1 ≤ t) (hn : f + n = m + 1 + t)
    (hft : f + t ≤ m + 1) :
    f * (f - 1) + n * (t + f - 2) + 2 * n ≤ (m + 1) * m + (t + 1) * t := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have h1 : n * (t + (g + 1) - 2) + 2 * n = n * (t + g + 1) := by
    rw [mul_comm 2 n, ← mul_add]
    congr 1
    omega
  rw [add_assoc, h1, Nat.add_sub_cancel]
  have hn' : (n : ℤ) = m + t - g := by omega
  have key : ((g : ℤ) + 1) * g + n * (t + g + 1) ≤ (m + 1) * m + (t + 1) * t := by
    rw [hn']
    have e : (0 : ℤ) ≤ m * (m - g - t) := mul_nonneg (by positivity) (by omega)
    nlinarith
  exact_mod_cast key

/-- **Edge profile of small sets.** -/
theorem inner2_le_profile {m : ℕ} (S : Finset (ArrVertex (m + k) k))
    (hS : S.card ≤ 2 * m + 1) : inner2 S ≤ profile m S.card := by
  induction hR : S.card using Nat.strong_induction_on generalizing S with
  | _ R ih =>
  subst hR
  by_cases hsmall : S.card ≤ m + 1
  · rw [profile, ite_eq_left hsmall]; exact inner2_le_complete S
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨p, hp⟩ : ∃ p, x.1 p ≠ y.1 p := by
    by_contra h
    push Not at h
    exact hxy (val_eq_of_agree h)
  -- the common split step
  have step : ∀ P ⊆ S, S.card ≤ P.card + m → P.card < S.card →
      (∀ u ∈ S \ P, (nbrs u ∩ P).card ≤ 1) → inner2 P ≤ profile m P.card →
      inner2 S ≤ profile m S.card := by
    intro P hP hbig hlt h1 hPb
    have hsum := card_sdiff_add_card_eq_card hP
    have hsplit := inner2_split S P hP h1
    have hrest := inner2_le_complete (S \ P)
    have har := split_arith (m := m) (a := P.card) (b := (S \ P).card)
      (by omega) (by omega) (by omega)
    rw [show P.card + (S \ P).card = S.card by omega] at har
    omega
  by_cases hA : ∃ s, S.card ≤ (S.filter (fun v => v.1 p = s)).card + m ∧
      (S.filter (fun v => v.1 p = s)).card < S.card
  · obtain ⟨s, hbig, hlt⟩ := hA
    refine step _ (filter_subset _ _) hbig hlt (fun u hu => ?_)
      (ih _ hlt _ (by omega) rfl)
    obtain ⟨huS, hu'⟩ := mem_sdiff.mp hu
    exact card_nbrs_slice_le_one S p s u fun h => hu' (mem_filter.mpr ⟨huS, h⟩)
  set t := S.card - m - 1 with ht
  have hRt : S.card = m + 1 + t := by omega
  have ht1 : 1 ≤ t := by omega
  let line : ArrVertex (m + k) k → Fin k → Finset (ArrVertex (m + k) k) :=
    fun w q => S.filter (fun v => ∀ r, r ≠ q → v.1 r = w.1 r)
  have hline : ∀ w q, (line w q).card ≤ m + 1 := fun w q => by
    have h := card_line_le S q w (Nat.le_add_left k m)
    rwa [Nat.add_sub_cancel] at h
  have hlsplit : ∀ w q, ∀ u ∈ S \ line w q, (nbrs u ∩ line w q).card ≤ 1 := by
    intro w q u hu
    obtain ⟨huS, hu'⟩ := mem_sdiff.mp hu
    exact card_nbrs_line_le_one S q w u fun h => hu' (mem_filter.mpr ⟨huS, h⟩)
  by_cases hB : ∃ w ∈ S, ∃ q, t + 1 ≤ (line w q).card
  · obtain ⟨w, _, q, hbig⟩ := hB
    have h1 := hline w q
    have hlt : (line w q).card < S.card := by omega
    exact step (line w q) (filter_subset _ _) (by omega) hlt (hlsplit w q)
      ((inner2_le_complete _).trans_eq (by rw [profile, ite_eq_left h1]))
  by_cases hC : ∃ u ∈ S, (nbrs u ∩ S).card ≤ t
  · obtain ⟨u, hu, hdeg⟩ := hC
    have hsd : S \ S.erase u = {u} := by
      rw [sdiff_erase hu, Finset.sdiff_self, insert_empty_eq]
    have hcard := card_erase_of_mem hu
    have hsub : (nbrs u ∩ S.erase u).card ≤ (nbrs u ∩ S).card :=
      card_le_card (inter_subset_inter_left (erase_subset _ _))
    have h1 : inner2 S = inner2 (S.erase u) + 2 * (nbrs u ∩ S.erase u).card := by
      have hsame : nbrs u ∩ S = nbrs u ∩ S.erase u := by
        refine Subset.antisymm (fun v hv => ?_)
          (inter_subset_inter_left (erase_subset _ _))
        exact mem_inter.mpr ⟨(mem_inter.mp hv).1, nbrs_inter_subset S u hv⟩
      have hcount : ∀ v, (nbrs v ∩ S).card =
          (nbrs v ∩ S.erase u).card + (nbrs v ∩ {u}).card := by
        intro v
        rw [← card_union_of_disjoint, ← inter_union_distrib_left, union_comm,
          ← insert_eq, insert_erase hu]
        exact Disjoint.mono inter_subset_right inter_subset_right (by simp)
      have hswap := sum_nbrs_swap (S.erase u) {u}
      rw [sum_singleton] at hswap
      unfold inner2
      rw [← sum_erase_add S _ hu, sum_congr rfl fun v _ => hcount v,
        sum_add_distrib, hswap, hsame]
      omega
    have hIH := ih (S.erase u).card (by omega) (S.erase u) (by omega) rfl
    have hsucc := profile_succ (m := m) (t := t - 1)
    rw [show m + (t - 1) + 1 = (S.erase u).card by omega,
      show m + (t - 1) + 2 = S.card by omega,
      show t - 1 + 1 = t by omega] at hsucc
    omega
  -- every degree exceeds `t`
  push Not at hA hB hC
  have huniv : (S ×ˢ (univ : Finset (Fin k))).Nonempty :=
    ⟨(x, p), mem_product.mpr ⟨hx, mem_univ _⟩⟩
  obtain ⟨⟨w, q⟩, hwq, hmax⟩ := exists_max_image _ (fun z => (line z.1 z.2).card) huniv
  have hw := (mem_product.mp hwq).1
  set L := line w q with hL
  set f := L.card with hf
  have hft : f ≤ t := by
    have := hB w hw q
    rw [← hL, ← hf] at this
    omega
  have hdeg : ∀ u ∈ S, (nbrs u ∩ S).card ≤ (t - 1) + (f - 1) := by
    intro u hu
    set A := S.filter (fun v => v.1 p = u.1 p) with hAdef
    have huA : u ∈ A := mem_filter.mpr ⟨hu, rfl⟩
    have huL : u ∈ line u p := mem_filter.mpr ⟨hu, fun _ _ => rfl⟩
    have hsub : nbrs u ∩ S ⊆ A.erase u ∪ (line u p).erase u := by
      intro v hv
      have hne := (mem_erase.mp (nbrs_inter_subset S u hv)).1
      obtain ⟨hadj, hvS⟩ := mem_inter.mp hv
      rw [mem_nbrs] at hadj
      by_cases hvp : u.1 p = v.1 p
      · exact mem_union_left _ (mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hvS, hvp.symm⟩⟩)
      · refine mem_union_right _ (mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hvS, fun r hr => ?_⟩⟩)
        exact (agree_of_adj_of_ne hadj hvp r hr).symm
    have hAt : A.card ≤ t := by
      have hlt : A.card < S.card := by
        refine card_lt_card ((filter_ssubset).mpr ?_)
        by_cases h : x.1 p = u.1 p
        · exact ⟨y, hy, fun h' => hp (h.trans h'.symm)⟩
        · exact ⟨x, hx, h⟩
      by_contra h
      exact absurd (hA (u.1 p) (by rw [← hAdef]; omega)) (by rw [← hAdef]; omega)
    have hLf : (line u p).card ≤ f :=
      hmax (u, p) (mem_product.mpr ⟨hu, mem_univ _⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem huA, card_erase_of_mem huL] at h1
    omega
  have hf3 : 3 ≤ f := by
    have h1 := hC x hx
    have h2 := hdeg x hx
    omega
  have hLS : L ⊆ S := filter_subset _ _
  have hsum := card_sdiff_add_card_eq_card hLS
  rw [← hf] at hsum
  -- the outside neighbors of `L` are distinct
  have hout : f * (t + 2 - f) ≤ (S \ L).card := by
    have hlow : ∀ u ∈ L, t + 2 - f ≤ (nbrs u ∩ (S \ L)).card := by
      intro u hu
      have h1 := hC u (hLS hu)
      have h2 : (nbrs u ∩ L).card ≤ f - 1 :=
        (card_le_card (nbrs_inter_subset L u)).trans_eq (card_erase_of_mem hu)
      have h3 : (nbrs u ∩ S).card = (nbrs u ∩ L).card + (nbrs u ∩ (S \ L)).card := by
        rw [← card_union_of_disjoint, ← inter_union_distrib_left, union_sdiff_of_subset hLS]
        exact Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff
      omega
    have h1 := card_nsmul_le_sum L _ _ hlow
    rw [smul_eq_mul, ← hf, sum_nbrs_swap] at h1
    exact h1.trans ((sum_le_card_nsmul _ _ 1 (hlsplit w q)).trans_eq (by rw [← hL, smul_eq_mul, mul_one]))
  have htm : f + t ≤ m + 1 := by
    have h1 : 3 * t ≤ f + f * (t + 2 - f) := by
      have e : (0 : ℤ) ≤ (f - 3) * (t - f) := mul_nonneg (by omega) (by omega)
      zify [show f ≤ t + 2 by omega]
      nlinarith
    omega
  have hrest : inner2 (S \ L) ≤ (S \ L).card * (t + f - 2) := by
    refine (sum_le_card_nsmul _ _ (t + f - 2) fun u hu => ?_).trans_eq (smul_eq_mul ..)
    have h1 := hdeg u (mem_sdiff.mp hu).1
    have h2 := card_le_card (inter_subset_inter_left (s := nbrs u) (sdiff_subset (s := S) (t := L)))
    omega
  have hsplit := inner2_split S L hLS (hlsplit w q)
  have hL2 := inner2_le_complete L
  rw [← hf] at hL2
  have har := peel_arith (m := m) (t := t) (f := f) (n := (S \ L).card)
    (by omega) ht1 (by omega) htm
  rw [profile, ite_eq_right hsmall, show S.card - m = t + 1 by omega, Nat.add_sub_cancel]
  omega

/-- The edge boundary of a set of at most `2m+1` words. -/
theorem card_edgeBdry_add_profile {m : ℕ} (S : Finset (ArrVertex (m + k) k))
    (hS : S.card ≤ 2 * m + 1) :
    S.card * (k * m) ≤ (edgeBdry S).card + profile m S.card := by
  have h := card_edgeBdry_add_inner S
  rw [Nat.add_sub_cancel] at h
  have h' : (edgeBdry S).card + inner2 S = S.card * (k * m) := h
  have := inner2_le_profile S hS
  omega

/-- Sizes `m+3, …, 2m+1` meet the conjectured value
`λ_{m+2} = km(m+3) - (m+1)m - 6`. -/
theorem edgeBdry_ge_post_clique {m : ℕ} (hk : 3 ≤ k) (hm : 2 ≤ m)
    (S : Finset (ArrVertex (m + k) k))
    (h1 : m + 3 ≤ S.card) (h2 : S.card ≤ 2 * m + 1) :
    k * m * (m + 3) ≤ (edgeBdry S).card + (m + 1) * m + 6 := by
  have h := card_edgeBdry_add_profile S h2
  obtain ⟨d, hd⟩ : ∃ d, S.card = m + 3 + d := ⟨S.card - (m + 3), by omega⟩
  rw [profile_top (by omega), hd, show m + 3 + d - m = d + 3 by omega,
    show d + 3 - 1 = d + 2 by omega] at h
  have hkm : d + 6 ≤ k * m := by
    have := Nat.mul_le_mul_right m hk
    omega
  have hmul := Nat.mul_le_mul_left d hkm
  nlinarith

end

end Arrangement.EdgeSmall
