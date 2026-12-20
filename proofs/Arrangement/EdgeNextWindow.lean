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

/-! ## Inductive step -/

/-- Disjoint heavy–light pairs: each pays for a matching of cross edges, and a
slice in at most `c` pairs recovers its defect from its own boundary. -/
lemma card_edgeBdry_ge_pairs {n' k' : ℕ} (hn' : 1 ≤ n')
    (S : Finset (ArrVertex (n' + 1) (k' + 1))) (A H L : Finset (Fin (n' + 1)))
    (P : Finset (Fin (n' + 1) × Fin (n' + 1))) (hP : P ⊆ H ×ˢ L) (hHL : Disjoint H L)
    (hA : Disjoint A (H ∪ L)) (c : ℕ)
    (hH : ∀ s ∈ H, (P.filter fun x => x.1 = s).card ≤ c)
    (hL : ∀ s ∈ L, (P.filter fun x => x.2 = s).card ≤ c)
    (inH : ∀ s ∈ H, c * (Fintype.card (ArrVertex n' k') - (sliceAt0 S s).card) ≤
      (edgeBdry (sliceAt0 S s)).card)
    (inL : ∀ s ∈ L, c * (sliceAt0 S s).card ≤ (edgeBdry (sliceAt0 S s)).card) :
    ∑ s ∈ A, (edgeBdry (sliceAt0 S s)).card + P.card * (n' - 1).descFactorial k' ≤
      (edgeBdry S).card := by
  classical
  set r : Fin (n' + 1) → ℕ := fun s => Fintype.card (ArrVertex n' k') - (sliceAt0 S s).card
  have hne : ∀ x ∈ P, x.1 ≠ x.2 := fun x hx h =>
    disjoint_left.mp hHL (mem_product.mp (hP hx)).1 (h ▸ (mem_product.mp (hP hx)).2)
  have hcross : ∑ x ∈ P, (crossPair S x.1 x.2).card ≤ (crossSliceBdry S).card := by
    rw [← card_biUnion]
    · refine card_le_card (fun uv huv => ?_)
      obtain ⟨x, hx, h⟩ := mem_biUnion.mp huv
      obtain ⟨he, h1, h2⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨he, by rw [h1, h2]; exact hne x hx⟩
    · intro x _ y _ hxy
      refine disjoint_left.mpr (fun uv hx hy => hxy ?_)
      obtain ⟨_, x1, x2⟩ := mem_filter.mp hx
      obtain ⟨_, y1, y2⟩ := mem_filter.mp hy
      exact Prod.ext (x1.symm.trans y1) (x2.symm.trans y2)
  have side : ∀ (f : Fin (n' + 1) × Fin (n' + 1) → Fin (n' + 1)) (B : Finset (Fin (n' + 1)))
      (w : Fin (n' + 1) → ℕ), (∀ x ∈ P, f x ∈ B) →
      (∀ s ∈ B, (P.filter fun x => f x = s).card ≤ c) →
      (∀ s ∈ B, c * w s ≤ (edgeBdry (sliceAt0 S s)).card) →
      ∑ x ∈ P, w (f x) ≤ ∑ s ∈ B, (edgeBdry (sliceAt0 S s)).card := by
    intro f B w hf hc hw
    rw [← sum_fiberwise_of_maps_to' hf w]
    refine sum_le_sum (fun s hs => le_trans ?_ (hw s hs))
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hc s hs)
  have sH := side Prod.fst H r (fun x hx => (mem_product.mp (hP hx)).1) hH inH
  have sL := side Prod.snd L (fun s => (sliceAt0 S s).card)
    (fun x hx => (mem_product.mp (hP hx)).2) hL inL
  have hmatch : P.card * (n' - 1).descFactorial k' ≤
      ∑ x ∈ P, (crossPair S x.1 x.2).card + ∑ x ∈ P, r x.1 +
        ∑ x ∈ P, (sliceAt0 S x.2).card := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun x hx => crossPair_matching_ge hn' S (hne x hx))
  have hin : ∑ s ∈ A, (edgeBdry (sliceAt0 S s)).card +
      ∑ s ∈ H, (edgeBdry (sliceAt0 S s)).card + ∑ s ∈ L, (edgeBdry (sliceAt0 S s)).card ≤
      (inSliceBdry S).card := by
    rw [card_edgeBdry_in, add_assoc, ← sum_union hHL, ← sum_union hA]
    exact sum_le_sum_of_subset (subset_univ _)
  have := card_edgeBdry_eq_in_add_cross S
  omega

private lemma desc_three (a k : ℕ) (hk : 3 ≤ k) :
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

private lemma desc_two (a j : ℕ) (hj : 1 ≤ j) :
    (a + 1) * a ≤ (a + j).descFactorial (j + 1) := by
  induction j, hj using Nat.le_induction with
  | base =>
    simp [Nat.descFactorial_succ]
    nlinarith
  | succ j hj ih =>
    refine ih.trans ?_
    rw [show a + (j + 1) = (a + j) + 1 by omega, Nat.succ_descFactorial_succ]
    exact Nat.le_mul_of_pos_left _ (by omega)

set_option maxHeartbeats 1000000 in
-- One induction step with all heavy/middle/light cases; the context is large.
/-- The induction step when some first-coordinate slice has at least `m + 2` words. -/
lemma next_window_step (m k' : ℕ) (hm : 1 ≤ m) (hk' : 2 ≤ k') (h31 : k' = 2 → 2 ≤ m)
    (ih : ∀ T : Finset (ArrVertex (k' + m) k'), m + 2 ≤ T.card →
      2 * T.card ≤ (k' + m).descFactorial k' →
      (m + 1) * ((k' - 1) * m) + k' * m - 2 ≤ (edgeBdry T).card)
    (S : Finset (ArrVertex (k' + m + 1) (k' + 1))) (hlo : m + 2 ≤ S.card)
    (hhalf : 2 * S.card ≤ (k' + m + 1) * (k' + m).descFactorial k')
    (hbig : ∃ s, m + 2 ≤ (sliceAt0 S s).card) :
    (m + 1) * (k' * m) + (k' + 1) * m - 2 ≤ (edgeBdry S).card := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k' = j + 2 := ⟨k' - 2, by omega⟩
  generalize hn' : j + 2 + m = n' at S ih hhalf hbig
  set N := Fintype.card (ArrVertex n' (j + 2)) with hN
  have hNd : N = n'.descFactorial (j + 2) := card_arrVertex _ _
  rw [← hNd] at hhalf ih
  have hNbig : n' * (n' - 1) ≤ N := by
    rw [hNd]
    exact descFactorial_ge_top_two n' (j + 2) (by omega) (by omega)
  have hNpair : (m + 2) * (m + 1) ≤ N :=
    le_trans (by
      rw [show n' - 1 = j + 1 + m by omega, ← hn']
      exact Nat.mul_le_mul (by omega) (by omega)) hNbig
  have hN2 : 2 * m + 4 ≤ N := le_trans (by nlinarith) hNpair
  set q : Fin (n' + 1) → ℕ := fun s => (sliceAt0 S s).card with hq
  have hsumq : ∑ s, q s = S.card := card_sliceAt0_sum S
  have hqN : ∀ s, q s ≤ N := fun s => card_le_univ _
  -- The target, split as one smaller instance plus `m (m + 2)`.
  set T1 := (m + 1) * ((j + 1) * m) + (j + 2) * m - 2 with hT1
  have hgoal : (m + 1) * ((j + 2) * m) + (j + 2 + 1) * m - 2 = T1 + m * (m + 2) := by
    have h2 : 2 ≤ (j + 2) * m := le_trans (by omega) (Nat.mul_le_mul_left (j + 2) hm)
    have e : (m + 1) * ((j + 2) * m) + (j + 2 + 1) * m =
        (m + 1) * ((j + 1) * m) + (j + 2) * m + m * (m + 2) := by ring
    omega
  rw [hgoal]
  set H := univ.filter fun s => N ≤ q s + (m + 1) with hHdef
  set L := univ.filter fun s => q s ≤ m + 1 with hLdef
  set M := univ.filter fun s => m + 2 ≤ q s ∧ q s + (m + 2) ≤ N with hMdef
  have memH : ∀ s, s ∈ H ↔ N ≤ q s + (m + 1) := fun s => by simp [hHdef]
  have memL : ∀ s, s ∈ L ↔ q s ≤ m + 1 := fun s => by simp [hLdef]
  have memM : ∀ s, s ∈ M ↔ m + 2 ≤ q s ∧ q s + (m + 2) ≤ N := fun s => by simp [hMdef]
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
      rw [memM, memH]; change m + 2 ≤ q s at hs; omega
    rcases this with h | h
    · have := card_pos.mpr ⟨s, h⟩; omega
    · have := card_pos.mpr ⟨s, h⟩; omega
  -- In-slice bounds.
  have light : ∀ T : Finset (ArrVertex n' (j + 2)), T.card ≤ m + 1 →
      T.card * ((j + 1) * m) ≤ (edgeBdry T).card := by
    intro T hT
    have h := edgeBdry_ge_simple T
    rw [show n' - (j + 2) = m by omega] at h
    rcases Nat.eq_zero_or_pos T.card with h0 | h0
    · simp [h0]
    have e : T.card * ((j + 2) * m) = T.card * ((j + 1) * m) + T.card * m := by ring
    have : T.card * (T.card - 1) ≤ T.card * m := Nat.mul_le_mul_left _ (by omega)
    omega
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
      change q s + (m + 2) ≤ N at h2
      exact ih _ (by rw [hc]; omega) (by rw [hc]; omega)
  have hsplit := card_edgeBdry_eq_in_add_cross S
  have hin := card_edgeBdry_in S
  have hc1 : (j + 1) * m ≥ 1 := Nat.mul_pos (by omega) hm
  have one_le : ∀ x : ℕ, x ≤ x * ((j + 1) * m) := fun x => Nat.le_mul_of_pos_right _ hc1
  by_cases hM2 : 2 ≤ M.card
  · have h1 : 2 * T1 ≤ (inSliceBdry S).card := by
      rw [hin]
      calc 2 * T1 ≤ M.card * T1 := Nat.mul_le_mul_right _ hM2
        _ = ∑ _s ∈ M, T1 := by simp
        _ ≤ ∑ s ∈ M, (edgeBdry (sliceAt0 S s)).card := sum_le_sum inM
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    have : m * (m + 2) ≤ T1 := by
      have h1 : m ≤ (j + 1) * m := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 2 * m ≤ (j + 2) * m := Nat.mul_le_mul_right _ (by omega)
      have h3 : (m + 1) * m ≤ (m + 1) * ((j + 1) * m) := Nat.mul_le_mul_left _ h1
      have h4 : j = 0 → 2 ≤ m := fun h => h31 (by omega)
      have h5 : 2 ≤ (j + 1) * m := by
        rcases Nat.eq_zero_or_pos j with h | h
        · have := h4 h; omega
        · exact le_trans (by omega : 2 ≤ (j + 1) * 1) (Nat.mul_le_mul_left _ hm)
      have e1 : (m + 1) * m + m = m * (m + 2) := by ring
      have e2 : 2 ≤ (j + 2) * m - m := by
        have : (j + 2) * m = (j + 1) * m + m := by ring
        omega
      omega
    omega
  have hHle : H.card ≤ n' - 1 := by
    by_contra hcon
    have hHn : n' ≤ H.card := by omega
    have h1 : n' * (N - (m + 1)) ≤ S.card := by
      rw [← hsumq]
      calc n' * (N - (m + 1)) ≤ H.card * (N - (m + 1)) := Nat.mul_le_mul_right _ hHn
        _ = ∑ _s ∈ H, (N - (m + 1)) := by simp
        _ ≤ ∑ s ∈ H, q s := sum_le_sum fun s hs => by have := (memH s).mp hs; omega
        _ ≤ ∑ s, q s := sum_le_sum_of_subset (subset_univ _)
    have h2 : 2 * (m + 1) * n' < (n' - 1) * N := by
      have h3 : 2 * (m + 1) < (n' - 1) * (n' - 1) := by
        rw [show n' - 1 = j + 1 + m by omega]
        rcases Nat.eq_zero_or_pos j with h | h
        · have := h31 (by omega)
          subst h; nlinarith
        · have : m + 2 ≤ j + 1 + m := by omega
          exact lt_of_lt_of_le (by nlinarith) (Nat.mul_le_mul this this)
      calc 2 * (m + 1) * n' < (n' - 1) * (n' - 1) * n' :=
            Nat.mul_lt_mul_of_pos_right h3 (by omega)
        _ = (n' - 1) * (n' * (n' - 1)) := by ring
        _ ≤ (n' - 1) * N := Nat.mul_le_mul_left _ hNbig
    have h4 : 2 * (n' * (N - (m + 1))) ≤ (n' + 1) * N := by
      have : 2 * S.card ≤ (n' + 1) * N := hhalf
      omega
    have hmN : m + 1 ≤ N := by omega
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
    exact desc_three m (j + 2) (by omega)
  have big3 : 1 ≤ j → m * (m + 2) ≤ F := fun h =>
    le_trans (by
      have : m * (m + 2) * 1 ≤ m * (m + 2) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
      linarith) (hF3 h)
  by_cases hM1 : M.card = 1
  · obtain ⟨s0, hs0⟩ := card_eq_one.mp hM1
    have hsM : s0 ∈ M := by rw [hs0]; exact mem_singleton_self _
    have hmid := inM s0 hsM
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
      have h3 : m * (m + 2) ≤ m * q s0 := Nat.mul_le_mul_left _ ((memM s0).mp hsM).1
      have h4 := hcross s0
      change m * q s0 ≤ _ + ∑ s ∈ univ.erase s0, q s at h4
      omega
    · obtain ⟨h0, hh0⟩ := card_pos.mp (Nat.pos_of_ne_zero hH0)
      have hLpos : 0 < L.card := by omega
      obtain ⟨l0, hl0⟩ := card_pos.mp hLpos
      have hA : Disjoint M (H ∪ L) := disjoint_union_right.mpr ⟨dMH, dML⟩
      have hMsum : ∑ s ∈ M, (edgeBdry (sliceAt0 S s)).card =
          (edgeBdry (sliceAt0 S s0)).card := by rw [hs0, sum_singleton]
      rcases Nat.eq_zero_or_pos j with hj | hj
      · have hm2 : 2 ≤ m := h31 (by omega)
        have h2c : 2 ≤ (j + 1) * m := le_trans hm2 (Nat.le_mul_of_pos_left _ (by omega))
        have two : ∃ P ⊆ H ×ˢ L, P.card = 2 ∧
            (∀ s, (P.filter fun x => x.1 = s).card ≤ 2) ∧
            (∀ s, (P.filter fun x => x.2 = s).card ≤ 2) := by
          have few : ∀ (P : Finset (Fin (n' + 1) × Fin (n' + 1))), P.card = 2 →
              ∀ f : Fin (n' + 1) × Fin (n' + 1) → Prop, ∀ [DecidablePred f],
              (P.filter f).card ≤ 2 := fun P hP f _ => (card_filter_le _ _).trans hP.le
          have : 1 < H.card ∨ 1 < L.card := by omega
          rcases this with h | h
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
        rw [hMsum, hPc, hF2 hj] at h
        have : m * (m + 2) ≤ 2 * ((m + 1) * m) := by nlinarith
        omega
      · have h := pairs M {(h0, l0)} (by simp [hh0, hl0]) hA 1 hc1
          (fun s _ => (card_filter_le _ _).trans (card_singleton _).le)
          (fun s _ => (card_filter_le _ _).trans (card_singleton _).le)
        rw [hMsum, card_singleton, one_mul] at h
        have := big3 hj
        omega
  · have hM0 : M.card = 0 := by omega
    have hT1le : T1 ≤ (m + 1) * ((j + 1) * m) + (j + 2) * m := Nat.sub_le _ _
    by_cases hH1 : H.card = 1
    · -- one heavy slice
      obtain ⟨s0, hs0⟩ := card_eq_one.mp hH1
      have hsH : s0 ∈ H := by rw [hs0]; exact mem_singleton_self _
      have hrest : ∀ s ∈ univ.erase s0, s ∈ L := by
        intro s hs
        have h1 : s ∉ H := by rw [hs0, mem_singleton]; exact (mem_erase.mp hs).1
        have h2 : s ∉ M := by rw [card_eq_zero.mp hM0]; simp
        rw [memH] at h1; rw [memM] at h2; rw [memL]; omega
      have h1 : ∑ s ∈ univ.erase s0, q s ≤ (inSliceBdry S).card := by
        rw [hin]
        exact (sum_le_sum fun s hs => (one_le _).trans (inL s (hrest s hs))).trans
          (sum_le_sum_of_subset (subset_univ _))
      have h4 := hcross s0
      change m * q s0 ≤ _ + ∑ s ∈ univ.erase s0, q s at h4
      have h3 : T1 + m * (m + 2) ≤ m * q s0 := by
        have hq0 : N - (m + 1) ≤ q s0 := by have := (memH s0).mp hsH; omega
        refine le_trans ?_ (Nat.mul_le_mul_left m hq0)
        have hbound : (m + 1) * ((j + 1) * m) + (j + 2) * m + m * (m + 2) ≤
            m * (N - (m + 1)) := by
          have e : (m + 1) * ((j + 1) * m) + (j + 2) * m + m * (m + 2) =
              m * ((m + 1) * (j + 1) + (j + 2) + (m + 2)) := by ring
          rw [e]
          refine Nat.mul_le_mul_left _ (Nat.le_sub_of_add_le ?_)
          rcases Nat.eq_zero_or_pos j with h | h
          · have hm2 := h31 (by omega)
            subst h; nlinarith
          · have h5 : (m + 1 + j + 1) * ((m + 1 + 1) * (m + 1)) ≤ N := by
              rw [hNd, show n' = (m + 1 + j) + 1 by omega, Nat.succ_descFactorial_succ]
              exact Nat.mul_le_mul_left _ (desc_two (m + 1) j h)
            refine le_trans ?_ h5
            have h6 : (m + 1 + j + 1) * 6 ≤ (m + 1 + j + 1) * ((m + 1 + 1) * (m + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega : 3 ≤ m + 1 + 1)
                (by omega : 2 ≤ m + 1))
            have h7 : (m + 1) * (j + 1) ≤ (m + 1 + j + 1) * (m + 1) := by
              rw [Nat.mul_comm (m + 1 + j + 1)]; exact Nat.mul_le_mul_left _ (by omega)
            have h8 : (m + 1 + j + 1) * (m + 1) * 2 ≤
                (m + 1 + j + 1) * ((m + 1 + 1) * (m + 1)) := by
              rw [Nat.mul_assoc, Nat.mul_comm (m + 1) 2]
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
            omega
        omega
      omega
    · have hH2 : 1 < H.card := by omega
      have hL2 : 1 < L.card := by omega
      have hA : Disjoint (∅ : Finset (Fin (n' + 1))) (H ∪ L) := disjoint_empty_left _
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hH2
      obtain ⟨c, hc, d, hd, hcd⟩ := one_lt_card.mp hL2
      rcases Nat.eq_zero_or_pos j with hj | hj
      · have hm2 : 2 ≤ m := h31 (by omega)
        have h2c : 2 ≤ (j + 1) * m := le_trans hm2 (Nat.le_mul_of_pos_left _ (by omega))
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
        have h := pairs ∅ P hP hA 2 h2c (fun s _ => hP1 s) (fun s _ => hP2 s)
        rw [sum_empty, zero_add, hPc, hF2 hj] at h
        have : (m + 1) * m + 2 * m + m * (m + 2) ≤ 3 * ((m + 1) * m) := by nlinarith
        have : T1 ≤ (m + 1) * m + 2 * m := by
          refine hT1le.trans (le_of_eq ?_)
          rw [hj]; ring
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
        have h := pairs ∅ {(a, c), (b, d)} (by simp [insert_subset_iff, ha, hb, hc, hd]) hA 1 hc1
          (fun s _ => few s Prod.fst hab) (fun s _ => few s Prod.snd hcd)
        rw [sum_empty, zero_add, hPc] at h
        have h2 := hF3 hj
        have h3 : (m + j + 1) * ((m + 1) * m) ≤ F := by
          rw [hF, show n' - 1 = (m + j) + 1 by omega, Nat.succ_descFactorial_succ]
          exact Nat.mul_le_mul_left _ (desc_two m j hj)
        have : T1 + m * (m + 2) ≤ 2 * ((m + j + 1) * ((m + 1) * m)) := by
          refine le_trans (Nat.add_le_add_right hT1le _) ?_
          have e : (m + 1) * ((j + 1) * m) + (j + 2) * m + m * (m + 2) =
              m * ((m + 1) * (j + 1) + (j + 2) + (m + 2)) := by ring
          have e' : 2 * ((m + j + 1) * ((m + 1) * m)) =
              m * (2 * ((m + j + 1) * (m + 1))) := by ring
          rw [e, e']
          exact Nat.mul_le_mul_left _ (by nlinarith)
        omega

end Arrangement.EdgeConnectivity
