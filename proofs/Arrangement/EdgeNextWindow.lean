import Arrangement.A2EdgeProfile
import Arrangement.A2ExtraCuts
import Arrangement.EdgeZeroSlack
import Arrangement.LevRudnevSlopeLinear

/-!
# The next window: `λ` beyond the zero-slack range

For `m + 2 ≤ |S| ≤ |V| / 2` the edge boundary of `S ⊆ A(k + m, k)` is at least
`(m+1)(k-1)m + km - 2`.
-/

set_option autoImplicit false

namespace Arrangement.EdgeConnectivity

open Finset

/-! ## Slicing along every coordinate -/

section AllCoords

variable {n k : ℕ}

/-- Move coordinate `p` to the front. -/
noncomputable def front (p : Fin (k + 1)) (S : Finset (ArrVertex n (k + 1))) :
    Finset (ArrVertex n (k + 1)) :=
  S.map (permEmb (Equiv.swap 0 p))

lemma permEmb_adj (e : Fin k ≃ Fin k) (u v : ArrVertex n k) :
    arr_adjacent (permEmb e u) (permEmb e v) ↔ arr_adjacent u v := by
  classical
  unfold arr_adjacent
  have : (univ.filter fun r => u.val r ≠ v.val r) =
      (univ.filter fun r => (permEmb e u).val r ≠ (permEmb e v).val r).map e.toEmbedding := by
    ext r
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
    constructor
    · intro h
      refine ⟨e.symm r, ?_, e.apply_symm_apply r⟩
      show u.val (e (e.symm r)) ≠ v.val (e (e.symm r))
      rwa [e.apply_symm_apply]
    · rintro ⟨a, ha, rfl⟩
      exact ha
  rw [this, card_map]

lemma edgeBdry_map (e : Fin k ≃ Fin k) (S : Finset (ArrVertex n k)) :
    edgeBdry (S.map (permEmb e)) =
      (edgeBdry S).map ((permEmb e).prodMap (permEmb e)) := by
  classical
  ext ⟨a, b⟩
  obtain ⟨a', rfl⟩ : ∃ a', permEmb e a' = a := ⟨_, permEmb_surj e a⟩
  obtain ⟨b', rfl⟩ : ∃ b', permEmb e b' = b := ⟨_, permEmb_surj e b⟩
  have h : (permEmb e a', permEmb e b') = (permEmb e).prodMap (permEmb e) (a', b') := rfl
  rw [h, mem_map']
  simp only [edgeBdry, mem_filter, mem_product, mem_sdiff, mem_univ, true_and,
    Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map, mem_map', permEmb_adj]

lemma card_front (p : Fin (k + 1)) (S : Finset (ArrVertex n (k + 1))) :
    (front p S).card = S.card := card_map _

lemma card_edgeBdry_front (p : Fin (k + 1)) (S : Finset (ArrVertex n (k + 1))) :
    (edgeBdry (front p S)).card = (edgeBdry S).card := by
  rw [front, edgeBdry_map, card_map]

lemma card_inSlice_front (p : Fin (k + 1)) (S : Finset (ArrVertex (n + 1) (k + 1))) :
    (inSliceBdry (front p S)).card =
      ((edgeBdry S).filter fun uv => uv.1.val p = uv.2.val p).card := by
  classical
  have h : inSliceBdry (front p S) =
      ((edgeBdry S).filter fun uv => uv.1.val p = uv.2.val p).map
        ((permEmb (Equiv.swap 0 p)).prodMap (permEmb (Equiv.swap 0 p))) := by
    unfold inSliceBdry front
    rw [edgeBdry_map, filter_map]
    congr 1
  rw [h, card_map]

/-- Every boundary edge lies inside a slice in all but one coordinate. -/
lemma sum_inSlice_front (S : Finset (ArrVertex (n + 1) (k + 1))) :
    ∑ p : Fin (k + 1), ∑ s : Fin (n + 1), (edgeBdry (sliceAt0 (front p S) s)).card =
      k * (edgeBdry S).card := by
  classical
  simp_rw [← card_edgeBdry_in, card_inSlice_front, card_filter]
  rw [sum_comm, mul_comm, card_eq_sum_ones, sum_mul]
  refine sum_congr rfl (fun uv huv => ?_)
  have hadj : arr_adjacent uv.1 uv.2 := (mem_filter.mp huv).2
  rw [← card_filter, one_mul]
  have h1 : (univ.filter fun p => uv.1.val p ≠ uv.2.val p).card = 1 := hadj
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (k + 1))))
    (fun p => uv.1.val p = uv.2.val p)
  rw [card_univ, Fintype.card_fin] at h2
  simp only [ne_eq] at h1 h2
  omega

lemma card_filter_zero (S : Finset (ArrVertex (n + 1) (k + 1))) (s : Fin (n + 1)) :
    (S.filter fun w => w.val 0 = s).card = (sliceAt0 S s).card := by
  classical
  refine (card_bij (fun u _ => liftSlice s u) (fun u hu => ?_) (fun a _ b _ h => ?_)
    (fun w hw => ?_)).symm
  · exact mem_filter.mpr ⟨(mem_filter.mp hu).2, rfl⟩
  · exact liftSlice_inj s h
  · have hpw := (sliceEquiv n k).symm_apply_apply w
    have hp1 : (sliceEquiv n k w).1 = s :=
      (congrArg (fun z => z.val 0) hpw).trans (mem_filter.mp hw).2
    have hL : liftSlice (sliceEquiv n k w).1 (sliceEquiv n k w).2 = w := hpw
    rw [hp1] at hL
    exact ⟨_, mem_filter.mpr ⟨mem_univ _, by rw [hL]; exact (mem_filter.mp hw).1⟩, hL⟩

/-- Removing a part `U` of `S` loses at most the edges between the two parts. -/
lemma card_edgeBdry_split (S : Finset (ArrVertex (n + 1) (k + 1))) (s : Fin (n + 1)) :
    (edgeBdry (S.filter fun w => w.val 0 = s)).card +
        (edgeBdry (S.filter fun w => w.val 0 ≠ s)).card ≤
      (edgeBdry S).card + 2 * (S.filter fun w => w.val 0 ≠ s).card := by
  classical
  set T := S.filter fun w => w.val 0 = s with hT
  set U := S.filter fun w => w.val 0 ≠ s with hU
  set E := (U ×ˢ T).filter fun uv => arr_adjacent uv.1 uv.2 with hE
  have hEcard : E.card ≤ U.card := by
    refine card_le_card_of_injOn Prod.fst
      (fun x hx => (mem_product.mp (mem_filter.mp hx).1).1) (fun x hx y hy h => ?_)
    obtain ⟨hx1, hxa⟩ := mem_filter.mp hx
    obtain ⟨hy1, hya⟩ := mem_filter.mp hy
    obtain ⟨hxU, hxT⟩ := mem_product.mp hx1
    obtain ⟨_, hyT⟩ := mem_product.mp hy1
    refine Prod.ext h (Subtype.ext (funext fun r => ?_))
    have hxs : x.2.val 0 = s := (mem_filter.mp hxT).2
    have hys : y.2.val 0 = s := (mem_filter.mp hyT).2
    have hne : x.1.val 0 ≠ s := (mem_filter.mp hxU).2
    by_cases hr : r = 0
    · rw [hr, hxs, hys]
    · have e1 := agree_of_adj_of_ne hxa (p := 0) (by rw [hxs]; exact hne) r hr
      have e2 := agree_of_adj_of_ne hya (p := 0) (by rw [hys, ← h]; exact hne) r hr
      rw [← e1, ← e2, h]
  have mem : ∀ (A : Finset (ArrVertex (n + 1) (k + 1))) uv, uv ∈ edgeBdry A ↔
      (uv.1 ∈ A ∧ uv.2 ∉ A) ∧ arr_adjacent uv.1 uv.2 := by
    intro A uv
    simp only [edgeBdry, mem_filter, mem_product, mem_sdiff, mem_univ, true_and]
  have hsT : edgeBdry T ⊆ ((edgeBdry S).filter fun uv => uv.1 ∈ T) ∪ E.image Prod.swap := by
    intro uv huv
    obtain ⟨⟨h1, h2⟩, ha⟩ := (mem _ _).mp huv
    by_cases h : uv.2 ∈ S
    · refine mem_union_right _ (mem_image.mpr ⟨uv.swap, ?_, Prod.swap_swap _⟩)
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h, fun hs => h2 ?_⟩, h1⟩,
        arr_adjacent_symm ha⟩
      exact mem_filter.mpr ⟨h, hs⟩
    · exact mem_union_left _ (mem_filter.mpr
        ⟨(mem _ _).mpr ⟨⟨(mem_filter.mp h1).1, h⟩, ha⟩, h1⟩)
  have hsU : edgeBdry U ⊆ ((edgeBdry S).filter fun uv => uv.1 ∉ T) ∪ E := by
    intro uv huv
    obtain ⟨⟨h1, h2⟩, ha⟩ := (mem _ _).mp huv
    have hnT : uv.1 ∉ T := fun h => (mem_filter.mp h1).2 (mem_filter.mp h).2
    by_cases h : uv.2 ∈ S
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h1, ?_⟩, ha⟩)
      refine mem_filter.mpr ⟨h, ?_⟩
      by_contra hs
      exact h2 (mem_filter.mpr ⟨h, hs⟩)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨(mem _ _).mpr ⟨⟨(mem_filter.mp h1).1, h⟩, ha⟩, hnT⟩)
  have c1 := (card_le_card hsT).trans (card_union_le _ _)
  have c2 := (card_le_card hsU).trans (card_union_le _ _)
  have c3 : (E.image Prod.swap).card ≤ E.card := card_image_le
  have c4 := card_filter_add_card_filter_not (s := edgeBdry S) (fun uv => uv.1 ∈ T)
  omega

end AllCoords

/-! ## Base case `k = 2` -/

lemma next_window_two (m : ℕ) (hm : 1 ≤ m) (S : Finset (ArrVertex (2 + m) 2))
    (hlo : m + 2 ≤ S.card) (hhalf : 2 * S.card ≤ (2 + m) * (m + 1)) :
    (m + 1) * m + 2 * m - 2 ≤ (edgeBdry S).card := by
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
  have key : ((m : ℤ) + 1) * m + 2 * m - 2 ≤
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
    have a5 : (1 : ℤ) ≤ m := by exact_mod_cast hm
    have sq : (0 : ℤ) ≤ ((m : ℤ) - 1) * (m - 2) := by
      rcases eq_or_lt_of_le a5 with h1 | h1
      · rw [← h1]; norm_num
      · exact mul_nonneg (by omega) (by omega)
    rcases eq_or_lt_of_le a1 with hq' | hq'
    · have ht1 : (1 : ℤ) ≤ t := by
        have : m + 2 ≤ (m + 1) * 1 + t := by
          have e : q = 1 := by exact_mod_cast hq'.symm
          rw [e] at hdm
          omega
        exact_mod_cast (show 1 ≤ t by omega)
      rw [← hq', min_eq_left (by omega)]
      rcases eq_or_lt_of_le ht1 with h1 | h1
      · rw [← h1]; nlinarith
      · nlinarith [mul_nonneg (show (0 : ℤ) ≤ t - 1 by omega)
          (show (0 : ℤ) ≤ 2 * m - 2 - t by omega)]
    · have hqm : (q : ℤ) ≤ m := by omega
      have big : 2 * (m : ℤ) * m ≤ q * m * (m + 2 - q) := by
        nlinarith [mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ q - 2 by omega)
          (show (0 : ℤ) ≤ m - q by omega)) (show (0 : ℤ) ≤ m by omega)]
      rcases le_or_gt (t : ℤ) (m + 1 - q) with hc | hc
      · rw [min_eq_left hc]
        nlinarith [mul_nonneg a4 (show (0 : ℤ) ≤ 2 * m + 1 - 2 * q - t by omega)]
      · rw [min_eq_right hc.le]
        have : (t : ℤ) ≤ t * (2 * m + 3 - 2 * q - t) :=
          le_mul_of_one_le_right a4 (by omega)
        nlinarith [sq_nonneg ((m : ℤ) - 2)]
  have : (((m + 1) * m + 2 * m - 2 : ℕ) : ℤ) ≤ (edgeBdry S).card := by
    rw [Nat.cast_sub (by nlinarith)]
    push_cast
    push_cast at key h
    omega
  exact_mod_cast this

end Arrangement.EdgeConnectivity
