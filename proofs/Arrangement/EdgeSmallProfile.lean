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

/-! ## Two full lines: `|S| = 2m+2` -/

lemma inner2_erase (S : Finset (ArrVertex n k)) (u : ArrVertex n k) (hu : u ∈ S) :
    inner2 S = inner2 (S.erase u) + 2 * (nbrs u ∩ S).card := by
  have hsame : nbrs u ∩ S = nbrs u ∩ S.erase u := by
    refine Subset.antisymm (fun v hv => ?_) (inter_subset_inter_left (erase_subset _ _))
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
  rw [← sum_erase_add S _ hu, sum_congr rfl fun v _ => hcount v, sum_add_distrib, hswap, hsame]
  omega

lemma inner2_split_eq (S P : Finset (ArrVertex n k)) (hP : P ⊆ S) :
    inner2 S = inner2 P + inner2 (S \ P) + 2 * ∑ u ∈ P, (nbrs u ∩ (S \ P)).card := by
  have hcard : ∀ u : ArrVertex n k,
      (nbrs u ∩ S).card = (nbrs u ∩ P).card + (nbrs u ∩ (S \ P)).card := by
    intro u
    rw [← card_union_of_disjoint, ← inter_union_distrib_left, union_sdiff_of_subset hP]
    exact Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff
  have hswap := sum_nbrs_swap P (S \ P)
  have hS : inner2 S = ∑ u ∈ P, (nbrs u ∩ S).card + ∑ u ∈ S \ P, (nbrs u ∩ S).card := by
    rw [inner2, add_comm, sum_sdiff hP]
  simp only [hcard, sum_add_distrib] at hS
  unfold inner2 at *
  simp only [hcard]
  simp only [hcard] at hS
  omega

/-- A clique of `m+1 ≥ 2` words is a whole line. -/
lemma clique_line {m : ℕ} (hm : 1 ≤ m) (P : Finset (ArrVertex (m + k) k))
    (hP : P.card = m + 1) (hc : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → arr_adjacent x y) :
    ∃ q, ∃ a ∈ P, (∀ x ∈ P, ∀ r, r ≠ q → x.1 r = a.1 r) ∧
      ∀ z : ArrVertex (m + k) k, (∀ r, r ≠ q → z.1 r = a.1 r) → z ∈ P := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < P.card by omega)
  obtain ⟨q, hq⟩ : ∃ q, a.1 q ≠ b.1 q := by
    by_contra h
    push Not at h
    exact hab (val_eq_of_agree h)
  have hagree : ∀ x ∈ P, ∀ r, r ≠ q → x.1 r = a.1 r := by
    intro x hx r hr
    by_cases hxa : x = a
    · rw [hxa]
    by_cases hxb : x = b
    · rw [hxb]
      exact (agree_of_adj_of_ne (hc a ha b hb hab) hq r hr).symm
    by_contra hne
    have h1 := agree_of_adj_of_ne (hc a ha x hx (Ne.symm hxa)) (p := r) (Ne.symm hne)
    have hxq : x.1 q = a.1 q := (h1 q (Ne.symm hr)).symm
    have h2 := agree_of_adj_of_ne (hc b hb x hx (Ne.symm hxb)) (p := q) (hxq ▸ Ne.symm hq)
    have hbr := agree_of_adj_of_ne (hc a ha b hb hab) hq r hr
    exact hne ((h2 r hr).symm.trans hbr.symm)
  refine ⟨q, a, ha, hagree, fun z hz => ?_⟩
  by_contra hzP
  have h := card_line_le (insert z P) q a (Nat.le_add_left k m)
  rw [filter_true_of_mem, card_insert_of_notMem hzP] at h
  · omega
  · intro x hx r hr
    rcases mem_insert.mp hx with rfl | hx
    · exact hz r hr
    · exact hagree x hx r hr

/-- Two disjoint full lines are joined by at most `m` edges. -/
lemma cross_full_lines {m : ℕ} (hm : 1 ≤ m) (P U : Finset (ArrVertex (m + k) k))
    (hP : P.card = m + 1) (hU : U.card = m + 1) (hd : Disjoint P U)
    (hcP : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → arr_adjacent x y)
    (hcU : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → arr_adjacent x y) :
    ∑ x ∈ P, (nbrs x ∩ U).card ≤ m := by
  obtain ⟨q1, a, ha, hPa, hPfull⟩ := clique_line hm P hP hcP
  obtain ⟨q2, b, hb, hUb, hUfull⟩ := clique_line hm U hU hcU
  set W := P.filter (fun x => (nbrs x ∩ U).Nonempty) with hW
  have hle : ∑ x ∈ P, (nbrs x ∩ U).card ≤ W.card := by
    rw [hW, card_filter]
    refine sum_le_sum fun x hx => ?_
    have h1 : (nbrs x ∩ U).card ≤ 1 := by
      have hxU : ¬ ∀ r, r ≠ q2 → x.1 r = b.1 r := fun h =>
        disjoint_left.mp hd hx (hUfull x h)
      have h := card_nbrs_line_le_one U q2 b x hxU
      rwa [filter_true_of_mem hUb] at h
    split_ifs with h
    · exact h1
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
  refine hle.trans ?_
  have hnb : ∀ x ∈ W, x ∈ P ∧ ∃ u ∈ U, arr_adjacent x u := by
    intro x hx
    obtain ⟨hxP, u, hu⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_inter.mp hu
    exact ⟨hxP, u, h2, mem_nbrs.mp h1⟩
  -- the coordinate in which an edge changes
  have hchg : ∀ x u : ArrVertex (m + k) k, arr_adjacent x u →
      ∃ r, x.1 r ≠ u.1 r ∧ ∀ s, s ≠ r → x.1 s = u.1 s := by
    intro x u h
    obtain ⟨r, hr⟩ : ∃ r, x.1 r ≠ u.1 r := by
      by_contra hc
      push Not at hc
      exact arr_adjacent_irrefl x ((val_eq_of_agree hc).symm ▸ h :
        arr_adjacent x x)
    exact ⟨r, hr, agree_of_adj_of_ne h hr⟩
  by_cases hq : q1 = q2
  · subst hq
    rcases W.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
    · simp [h0]
    obtain ⟨hx₀P, u₀, hu₀, hadj₀⟩ := hnb x₀ hx₀
    obtain ⟨r, hr, hagr⟩ := hchg x₀ u₀ hadj₀
    have hrq : r ≠ q1 := by
      intro h
      subst h
      exact disjoint_left.mp hd (hPfull u₀ fun s hs =>
        (hagr s hs).symm.trans (hPa x₀ hx₀P s hs)) hu₀
    have hab : ∀ s, s ≠ q1 → s ≠ r → a.1 s = b.1 s := fun s hs hsr =>
      (hPa x₀ hx₀P s hs).symm.trans ((hagr s hsr).trans (hUb u₀ hu₀ s hs))
    have har : a.1 r ≠ b.1 r := fun h => hr
      ((hPa x₀ hx₀P r hrq).trans (h.trans (hUb u₀ hu₀ r hrq).symm))
    set used := insert (b.1 r) ((univ.erase q1).image a.1) with hused
    have hbr : b.1 r ∉ (univ.erase q1).image a.1 := by
      intro h
      obtain ⟨s, hs, hsv⟩ := mem_image.mp h
      have hsq := (mem_erase.mp hs).1
      by_cases hsr : s = r
      · exact har (hsr ▸ hsv)
      · exact hsr (b.2 ((hab s hsq hsr).symm.trans hsv))
    have hcu : used.card = k := by
      rw [hused, card_insert_of_notMem hbr, card_image_of_injective _ a.2,
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      have := q1.pos
      omega
    have h : W.card ≤ (univ \ used).card := by
      refine card_le_card_of_injOn (fun x => x.1 q1) (fun x hx => ?_) fun x hx y hy hxy => ?_
      · obtain ⟨hxP, u, hu, hadj⟩ := hnb x hx
        refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
        rcases mem_insert.mp hmem with h | h
        · obtain ⟨r', hr', hagr'⟩ := hchg x u hadj
          have hxr : x.1 r ≠ u.1 r := by
            rw [hPa x hxP r hrq, hUb u hu r hrq]; exact har
          have e : r' = r := by
            by_contra hne
            exact hxr (hagr' r (Ne.symm hne))
          have hxq : x.1 q1 = u.1 q1 := hagr' q1 (e ▸ Ne.symm hrq)
          exact hrq (u.2 ((hUb u hu r hrq).trans (h.symm.trans hxq)))
        · obtain ⟨s, hs, hsv⟩ := mem_image.mp h
          have hsq := (mem_erase.mp hs).1
          exact hsq (x.2 ((hPa x hxP s hsq).trans hsv))
      · refine val_eq_of_agree fun s => ?_
        by_cases hs : s = q1
        · rw [hs]; exact hxy
        · rw [hPa x (hnb x hx).1 s hs, hPa y (hnb y hy).1 s hs]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcu] at h
    omega
  · refine le_trans (card_le_one.mpr fun x hx y hy => ?_) hm
    have key : ∀ x ∈ W, x.1 q1 = b.1 q1 := by
      intro x hx
      obtain ⟨hxP, u, hu, hadj⟩ := hnb x hx
      obtain ⟨r, _, hagr⟩ := hchg x u hadj
      have hr1 : r ≠ q1 := by
        intro h
        subst h
        exact disjoint_left.mp hd (hPfull u fun s hs =>
          (hagr s hs).symm.trans (hPa x hxP s hs)) hu
      exact (hagr q1 (Ne.symm hr1)).trans (hUb u hu q1 hq)
    refine val_eq_of_agree fun s => ?_
    by_cases hs : s = q1
    · rw [hs, key x hx, key y hy]
    · rw [hPa x (hnb x hx).1 s hs, hPa y (hnb y hy).1 s hs]

/-- **Edge profile at `2m+2`:** two full lines joined by `m` edges. -/
theorem inner2_two_lines {m : ℕ} (hm : 1 ≤ m) (S : Finset (ArrVertex (m + k) k))
    (hS : S.card = 2 * m + 2) : inner2 S ≤ 2 * m * (m + 2) := by
  by_cases hC : ∃ u ∈ S, (nbrs u ∩ S).card ≤ m
  · obtain ⟨u, hu, hdeg⟩ := hC
    have hcard := card_erase_of_mem hu
    have h := inner2_le_profile (m := m) (S.erase u) (by omega)
    rw [show (S.erase u).card = m + m + 1 by omega, profile_top (by omega),
      show m + m + 1 - m = m + 1 by omega, Nat.add_sub_cancel] at h
    have := inner2_erase S u hu
    nlinarith
  push Not at hC
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨p, hp⟩ : ∃ p, x.1 p ≠ y.1 p := by
    by_contra h
    push Not at h
    exact hxy (val_eq_of_agree h)
  -- a large proper slice
  by_cases hA : ∃ s, m + 2 ≤ (S.filter (fun v => v.1 p = s)).card ∧
      (S.filter (fun v => v.1 p = s)).card < S.card
  · obtain ⟨s, hbig, hlt⟩ := hA
    set P := S.filter (fun v => v.1 p = s) with hPdef
    have hPS : P ⊆ S := filter_subset _ _
    have h1 : ∀ u ∈ S \ P, (nbrs u ∩ P).card ≤ 1 := by
      intro u hu
      obtain ⟨huS, hu'⟩ := mem_sdiff.mp hu
      exact card_nbrs_slice_le_one S p s u fun h => hu' (mem_filter.mpr ⟨huS, h⟩)
    have hsum := card_sdiff_add_card_eq_card hPS
    have hsplit := inner2_split S P hPS h1
    have hPb := inner2_le_profile (m := m) P (by omega)
    have hrest := inner2_le_complete (S \ P)
    obtain ⟨d, hd⟩ : ∃ d, P.card = m + 2 + d := ⟨P.card - (m + 2), by omega⟩
    obtain ⟨e, he⟩ : ∃ e, (S \ P).card = e + 1 := ⟨(S \ P).card - 1, by omega⟩
    have hm' : m = d + e + 1 := by omega
    rw [profile_top (by omega), hd, show m + 2 + d - m = d + 2 by omega,
      show d + 2 - 1 = d + 1 by omega] at hPb
    rw [he, Nat.add_sub_cancel] at hrest
    rw [he] at hsplit
    subst hm'
    nlinarith
  -- a slice or line of exactly `m+1` words
  by_cases hB : ∃ P ⊆ S, P.card = m + 1 ∧ ∀ u ∈ S \ P, (nbrs u ∩ P).card ≤ 1
  · obtain ⟨P, hPS, hPc, h1⟩ := hB
    have hsum := card_sdiff_add_card_eq_card hPS
    have hUc : (S \ P).card = m + 1 := by omega
    have hnc : ∀ T : Finset (ArrVertex (m + k) k), T.card = m + 1 →
        (¬ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → arr_adjacent x y) → inner2 T + 2 ≤ (m + 1) * m := by
      intro T hT h
      push Not at h
      obtain ⟨a, ha, b, hb, hab, hnadj⟩ := h
      have hdeg : ∀ z ∈ T, (nbrs z ∩ T).card + ((if z = a then 1 else 0) +
          (if z = b then 1 else 0)) ≤ m := by
        intro z hz
        have key : ∀ w ∈ T, w ≠ z → ¬ arr_adjacent z w → (nbrs z ∩ T).card + 1 ≤ m := by
          intro w hw hwz hn
          have h : nbrs z ∩ T ⊆ (T.erase z).erase w := by
            intro v hv
            refine mem_erase.mpr ⟨fun h => hn ?_, nbrs_inter_subset T z hv⟩
            exact h ▸ mem_nbrs.mp (mem_inter.mp hv).1
          have h' := card_le_card h
          rw [card_erase_of_mem (mem_erase.mpr ⟨hwz, hw⟩), card_erase_of_mem hz] at h'
          have h2 : 1 < T.card := one_lt_card.mpr ⟨w, hw, z, hz, hwz⟩
          omega
        have hfull : (nbrs z ∩ T).card ≤ m := by
          have h := card_le_card (nbrs_inter_subset T z)
          rw [card_erase_of_mem hz] at h
          omega
        by_cases h1 : z = a
        · have h2 : z ≠ b := h1 ▸ hab
          rw [ite_eq_left h1, ite_eq_right h2]
          exact key b hb (Ne.symm h2) (h1 ▸ hnadj)
        by_cases h2 : z = b
        · rw [ite_eq_right h1, ite_eq_left h2]
          exact key a ha (Ne.symm h1) (fun h => hnadj (arr_adjacent_symm (h2 ▸ h)))
        rw [ite_eq_right h1, ite_eq_right h2]
        simpa using hfull
      have h := sum_le_sum hdeg
      rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' T a fun _ => 1,
        sum_ite_eq' T b fun _ => 1, ite_eq_left ha, ite_eq_left hb, sum_const, smul_eq_mul, hT] at h
      exact h
    have hcomp : ∀ T : Finset (ArrVertex (m + k) k), T.card = m + 1 →
        inner2 T ≤ (m + 1) * m := by
      intro T hT
      have h := inner2_le_complete T
      rwa [hT, Nat.add_sub_cancel] at h
    have hPb := hcomp P hPc
    have hUb := hcomp (S \ P) hUc
    by_cases hcl : (∀ x ∈ P, ∀ y ∈ P, x ≠ y → arr_adjacent x y) ∧
        (∀ x ∈ S \ P, ∀ y ∈ S \ P, x ≠ y → arr_adjacent x y)
    · have h := cross_full_lines hm P (S \ P) hPc hUc disjoint_sdiff hcl.1 hcl.2
      have := inner2_split_eq S P hPS
      nlinarith
    · have hsplit := inner2_split S P hPS h1
      rcases not_and_or.mp hcl with h | h
      · have := hnc P hPc h
        nlinarith
      · have := hnc (S \ P) hUc h
        nlinarith
  -- what is left is empty
  exfalso
  push Not at hA
  let line : ArrVertex (m + k) k → Fin k → Finset (ArrVertex (m + k) k) :=
    fun w q => S.filter (fun v => ∀ r, r ≠ q → v.1 r = w.1 r)
  have hlsplit : ∀ w q, ∀ u ∈ S \ line w q, (nbrs u ∩ line w q).card ≤ 1 := by
    intro w q u hu
    obtain ⟨huS, hu'⟩ := mem_sdiff.mp hu
    exact card_nbrs_line_le_one S q w u fun h => hu' (mem_filter.mpr ⟨huS, h⟩)
  have hline : ∀ w q, (line w q).card ≤ m := by
    intro w q
    have h := card_line_le S q w (Nat.le_add_left k m)
    rw [Nat.add_sub_cancel] at h
    change (line w q).card ≤ m + 1 at h
    have h' : (line w q).card ≠ m + 1 := fun e =>
      hB ⟨line w q, filter_subset _ _, e, hlsplit w q⟩
    omega
  have hslice : ∀ s, (S.filter (fun v => v.1 p = s)).card < S.card →
      (S.filter (fun v => v.1 p = s)).card ≤ m := by
    intro s hlt
    have h1 : ¬ m + 2 ≤ (S.filter (fun v => v.1 p = s)).card := fun h => by
      have := hA s h
      omega
    have h2 : (S.filter (fun v => v.1 p = s)).card ≠ m + 1 := by
      intro e
      refine hB ⟨_, filter_subset _ _, e, fun u hu => ?_⟩
      obtain ⟨huS, hu'⟩ := mem_sdiff.mp hu
      exact card_nbrs_slice_le_one S p s u fun h => hu' (mem_filter.mpr ⟨huS, h⟩)
    omega
  have huniv : (S ×ˢ (univ : Finset (Fin k))).Nonempty :=
    ⟨(x, p), mem_product.mpr ⟨hx, mem_univ _⟩⟩
  obtain ⟨⟨w, q⟩, hwq, hmax⟩ := exists_max_image _ (fun z => (line z.1 z.2).card) huniv
  have hw := (mem_product.mp hwq).1
  set L := line w q with hL
  set f := L.card with hf
  have hfm : f ≤ m := hline w q
  have hdeg : ∀ u ∈ S, (nbrs u ∩ S).card ≤ (m - 1) + (f - 1) := by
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
    have hAm : A.card ≤ m := by
      refine hslice _ (card_lt_card ((filter_ssubset).mpr ?_))
      by_cases h : x.1 p = u.1 p
      · exact ⟨y, hy, fun h' => hp (h.trans h'.symm)⟩
      · exact ⟨x, hx, h⟩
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
  have hout : f * (m + 2 - f) ≤ (S \ L).card := by
    have hlow : ∀ u ∈ L, m + 2 - f ≤ (nbrs u ∩ (S \ L)).card := by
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
    exact h1.trans ((sum_le_card_nsmul _ _ 1 (hlsplit w q)).trans_eq
      (by rw [← hL, smul_eq_mul, mul_one]))
  have h3m : 3 * m ≤ f + f * (m + 2 - f) := by
    have e : (0 : ℤ) ≤ (f - 3) * (m - f) := mul_nonneg (by omega) (by omega)
    zify [show f ≤ m + 2 by omega]
    nlinarith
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
