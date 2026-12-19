import Arrangement.EdgeZeroSlackBasic

/-!
# Zero-slack edge connectivity: the `k = 2` half-volume bound
-/

set_option autoImplicit false

namespace Arrangement.EdgeConnectivity

open Finset Function

section BaseCaseTwo

/-- Row and column sums of a zero-mean array vanishing on the diagonal have
square sum at most `n` times the square sum of the array. -/
lemma offDiag_poincare {n : ℕ} (g : Fin n → Fin n → ℚ) (hd : ∀ i, g i i = 0)
    (h0 : ∑ i, ∑ j, g i j = 0) :
    (∑ i, (∑ j, g i j) ^ 2) + (∑ j, (∑ i, g i j) ^ 2) ≤
      n * ∑ i, ∑ j, g i j ^ 2 := by
  set x : Fin n → ℚ := fun i => ∑ j, g i j with hx
  set y : Fin n → ℚ := fun j => ∑ i, g i j with hy
  have hsx : ∑ i, x i = 0 := h0
  have hsy : ∑ j, y j = 0 := by
    rw [← h0]; exact Finset.sum_comm
  set T : ℚ := ∑ i, x i ^ 2 + ∑ j, y j ^ 2 with hT
  set h : Fin n → Fin n → ℚ := fun i j => if i = j then 0 else x i + y j with hh
  have hgh : ∑ i, ∑ j, g i j * h i j = T := by
    have h1 : ∀ i j, g i j * h i j = g i j * x i + g i j * y j := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [hd]
      · simp only [hh, ite_eq_right hij]; ring
    simp only [h1, Finset.sum_add_distrib]
    have e1 : ∑ i, ∑ j, g i j * x i = ∑ i, x i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, sq]
    have e2 : ∑ i, ∑ j, g i j * y j = ∑ j, y j ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, sq]
    rw [e1, e2]
  have hhh : ∑ i, ∑ j, h i j ^ 2 ≤ n * T := by
    have h1 : ∀ i j, h i j ^ 2 =
        (x i + y j) ^ 2 - if i = j then (x i + y j) ^ 2 else 0 := by
      intro i j
      by_cases hij : i = j <;> simp [hh, hij]
    have hall : ∑ i, ∑ j, (x i + y j) ^ 2 = n * T := by
      have h2 : ∀ i j, (x i + y j) ^ 2 = x i ^ 2 + y j ^ 2 + 2 * (x i * y j) := by
        intro i j; ring
      simp only [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hsx, hT]
      ring
    simp only [h1, Finset.sum_sub_distrib]
    rw [hall]
    have : 0 ≤ ∑ i, ∑ j, if i = j then (x i + y j) ^ 2 else 0 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs <;> positivity
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun p => g p.1 p.2) (fun p => h p.1 p.2)
  simp only [Fintype.sum_prod_type] at hcs
  rw [hgh] at hcs
  have hg0 : 0 ≤ ∑ i, ∑ j, g i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hT0 : 0 ≤ T :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hmain : T * T ≤ (n * ∑ i, ∑ j, g i j ^ 2) * T := by
    calc T * T = T ^ 2 := (sq T).symm
      _ ≤ _ := hcs
      _ ≤ (∑ i, ∑ j, g i j ^ 2) * (n * T) := mul_le_mul_of_nonneg_left hhh hg0
      _ = _ := by ring
  rcases hT0.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_right hmain hpos
  · rw [← hzero]; positivity

/-- A sum over `S` grouped by the value of one coordinate: the fiber sizes squared. -/
lemma sum_fiber_card {n k : ℕ} (S : Finset (ArrVertex n k)) (p : Fin k) :
    ∑ u ∈ S, (S.filter fun v => v.val p = u.val p).card =
      ∑ i : Fin n, (S.filter fun v => v.val p = i).card ^ 2 := by
  rw [← Finset.sum_fiberwise S (fun u => u.val p)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]

/-- For `k = 2`, the neighbors inside `S` are the rest of the row and of the column. -/
lemma card_inner_two {n : ℕ} (S : Finset (ArrVertex n 2)) {u : ArrVertex n 2}
    (hu : u ∈ S) :
    (nbrs u ∩ S).card + 2 =
      (S.filter fun v => v.val 0 = u.val 0).card +
      (S.filter fun v => v.val 1 = u.val 1).card := by
  classical
  have hext : ∀ v : ArrVertex n 2, v.val 0 = u.val 0 → v.val 1 = u.val 1 → v = u := by
    intro v h0 h1
    apply Subtype.ext; funext r
    fin_cases r <;> assumption
  have hunion : nbrs u ∩ S =
      (S.filter fun v => v.val 0 = u.val 0).erase u ∪
      (S.filter fun v => v.val 1 = u.val 1).erase u := by
    ext v
    simp only [Finset.mem_inter, nbrs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨hadj, hv⟩
      have hne : v ≠ u := fun h => arr_adjacent_irrefl u (h ▸ hadj)
      by_cases h0 : u.val 0 = v.val 0
      · exact Or.inl ⟨hne, hv, h0.symm⟩
      · exact Or.inr ⟨hne, hv, (agree_of_adj_of_ne hadj h0 1 (by decide)).symm⟩
    · rintro (⟨hne, hv, h0⟩ | ⟨hne, hv, h1⟩)
      · refine ⟨adj_of_single_diff 1 (fun h1 => hne (hext v h0 h1.symm)) ?_, hv⟩
        intro r hr
        fin_cases r
        · exact h0.symm
        · exact absurd rfl hr
      · refine ⟨adj_of_single_diff 0 (fun h0 => hne (hext v h0.symm h1)) ?_, hv⟩
        intro r hr
        fin_cases r
        · exact absurd rfl hr
        · exact h1.symm
  have hdisj : Disjoint ((S.filter fun v => v.val 0 = u.val 0).erase u)
      ((S.filter fun v => v.val 1 = u.val 1).erase u) := by
    rw [Finset.disjoint_left]
    intro v h0 h1
    obtain ⟨hne, h0'⟩ := Finset.mem_erase.mp h0
    exact hne (hext v (Finset.mem_filter.mp h0').2
      (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2)
  have m0 : u ∈ S.filter fun v => v.val 0 = u.val 0 := Finset.mem_filter.mpr ⟨hu, rfl⟩
  have m1 : u ∈ S.filter fun v => v.val 1 = u.val 1 := Finset.mem_filter.mpr ⟨hu, rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem m0,
    Finset.card_erase_of_mem m1]
  have := Finset.card_pos.mpr ⟨u, m0⟩
  have := Finset.card_pos.mpr ⟨u, m1⟩
  omega

/-- The edge boundary counted from the inside. -/
lemma card_edgeBdry_eq_sum {n k : ℕ} (S : Finset (ArrVertex n k)) :
    (edgeBdry S).card = ∑ u ∈ S, (nbrs u \ S).card := by
  classical
  have h : ∀ u, nbrs u \ S = (Finset.univ \ S).filter fun v => arr_adjacent u v := by
    intro u
    ext v
    simp only [nbrs, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  unfold edgeBdry
  simp only [h, Finset.card_filter, Finset.sum_product]

/-- The degree sum, split into boundary and internal edges. -/
lemma card_edgeBdry_add_inner {n k : ℕ} (S : Finset (ArrVertex n k)) :
    (edgeBdry S).card + ∑ u ∈ S, (nbrs u ∩ S).card = S.card * (k * (n - k)) := by
  classical
  have hsum : (edgeBdry S).card = ∑ u ∈ S, (nbrs u \ S).card := by
    exact card_edgeBdry_eq_sum S
  rw [hsum, ← Finset.sum_add_distrib, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun u _ => by
    rw [Finset.card_sdiff_add_card_inter, card_nbrs]

/-- Base case `k = 2`: for `m ≥ 1`, `m + 1 ≤ |S| ≤ |V| / 2`, `|∂_E S| ≥ (m + 1) * m`. -/
theorem edgeBdry_two_ge (m : ℕ) (hm : 1 ≤ m) (S : Finset (ArrVertex (2 + m) 2))
    (hlo : m + 1 ≤ S.card) (hhalf : 2 * S.card ≤ Fintype.card (ArrVertex (2 + m) 2)) :
    (m + 1) * m ≤ (edgeBdry S).card := by
  classical
  have hV : Fintype.card (ArrVertex (2 + m) 2) = (m + 2) * (m + 1) := by
    rw [card_arrVertex, show 2 + m = m + 2 by omega]
    simp [Nat.descFactorial_succ, Nat.mul_comm]
  rw [hV] at hhalf
  have hm2 : 2 + m - 2 = m := by omega
  rcases Nat.eq_or_lt_of_le hlo with heq | hlt
  · have hs := edgeBdry_ge_simple S
    rw [hm2, ← heq, Nat.add_sub_cancel] at hs
    nlinarith
  set R := S.card with hR
  set r : Fin (2 + m) → ℕ := fun i => (S.filter fun v => v.val 0 = i).card with hr
  set c : Fin (2 + m) → ℕ := fun j => (S.filter fun v => v.val 1 = j).card with hc
  have hcount : (edgeBdry S).card + (∑ i, r i ^ 2) + (∑ j, c j ^ 2) =
      R * (2 * m) + 2 * R := by
    have h1 := card_edgeBdry_add_inner S
    rw [hm2, ← hR] at h1
    have h2 : ∑ u ∈ S, ((nbrs u ∩ S).card + 2) =
        ∑ u ∈ S, ((S.filter fun v => v.val 0 = u.val 0).card +
          (S.filter fun v => v.val 1 = u.val 1).card) :=
      Finset.sum_congr rfl fun u hu => card_inner_two S hu
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_fiber_card,
      sum_fiber_card, Finset.sum_const, smul_eq_mul, ← hR] at h2
    simp only [hr, hc]
    omega
  set P : Finset (Fin (2 + m) × Fin (2 + m)) := S.image fun u => (u.val 0, u.val 1) with hP
  have hinj : Set.InjOn (fun u : ArrVertex (2 + m) 2 => (u.val 0, u.val 1)) S := by
    intro a _ b _ h
    obtain ⟨h0, h1⟩ := Prod.mk.inj h
    apply Subtype.ext; funext t
    fin_cases t <;> assumption
  set χ : Fin (2 + m) → Fin (2 + m) → ℚ := fun i j => if (i, j) ∈ P then 1 else 0 with hχ
  have hrow : ∀ i, ∑ j, χ i j = (r i : ℚ) := by
    intro i
    have h1 : r i = (Finset.univ.filter fun j => (i, j) ∈ P).card := by
      refine Finset.card_bij (fun v _ => v.val 1) ?_ ?_ ?_
      · intro v hv
        obtain ⟨hvS, hv0⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_image.mpr ⟨v, hvS, by rw [hv0]⟩⟩
      · intro a ha b hb h
        exact hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
          (Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h)
      · intro j hj
        obtain ⟨v, hvS, hv⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
        obtain ⟨h0, h1⟩ := Prod.mk.inj hv
        exact ⟨v, Finset.mem_filter.mpr ⟨hvS, h0⟩, h1⟩
    rw [h1, Finset.card_filter]
    push_cast
    rfl
  have hcol : ∀ j, ∑ i, χ i j = (c j : ℚ) := by
    intro j
    have h1 : c j = (Finset.univ.filter fun i => (i, j) ∈ P).card := by
      refine Finset.card_bij (fun v _ => v.val 0) ?_ ?_ ?_
      · intro v hv
        obtain ⟨hvS, hv1⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_image.mpr ⟨v, hvS, by rw [hv1]⟩⟩
      · intro a ha b hb h
        exact hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
          (Prod.ext h ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
      · intro i hi
        obtain ⟨v, hvS, hv⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
        obtain ⟨h0, h1⟩ := Prod.mk.inj hv
        exact ⟨v, Finset.mem_filter.mpr ⟨hvS, h1⟩, h0⟩
    rw [h1, Finset.card_filter]
    push_cast
    rfl
  set n : ℚ := (m : ℚ) + 2 with hn
  have hn1 : n - 1 ≠ 0 := by
    have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    rw [hn]; intro h; linarith
  have hn0 : n ≠ 0 := by
    have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    rw [hn]; intro h; linarith
  have hcard : ((2 + m : ℕ) : ℚ) = n := by rw [hn]; push_cast; ring
  set a : ℚ := (R : ℚ) / (n * (n - 1)) with ha
  set g : Fin (2 + m) → Fin (2 + m) → ℚ :=
    fun i j => χ i j - if i = j then 0 else a with hg
  have hdiagχ : ∀ i, χ i i = 0 := by
    intro i
    simp only [hχ, ite_eq_right_iff]
    intro h
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp h
    obtain ⟨h0, h1⟩ := Prod.mk.inj hv
    exact absurd (v.property (h0.trans h1.symm)) (by decide)
  have hconst : ∀ i : Fin (2 + m),
      (∑ j : Fin (2 + m), if i = j then (0 : ℚ) else a) = (n - 1) * a := by
    intro i
    have : ∀ j : Fin (2 + m), (if i = j then (0 : ℚ) else a) = a - if i = j then a else 0 := by
      intro j; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hcard]
    ring
  have hconst' : ∀ j : Fin (2 + m),
      (∑ i : Fin (2 + m), if i = j then (0 : ℚ) else a) = (n - 1) * a := by
    intro j
    simpa only [eq_comm] using hconst j
  have hra : (n - 1) * a = (R : ℚ) / n := by rw [ha]; field_simp
  have hgrow : ∀ i, ∑ j, g i j = (r i : ℚ) - R / n := by
    intro i; simp only [hg, Finset.sum_sub_distrib, hrow, hconst, hra]
  have hgcol : ∀ j, ∑ i, g i j = (c j : ℚ) - R / n := by
    intro j; simp only [hg, Finset.sum_sub_distrib, hcol, hconst', hra]
  have hsumr : ∑ i, (r i : ℚ) = R := by
    have : ∑ i, r i = R :=
      (Finset.card_eq_sum_card_fiberwise (f := fun v : ArrVertex (2 + m) 2 => v.val 0)
        (t := Finset.univ) fun _ _ => Finset.mem_univ _).symm
    exact_mod_cast this
  have hsumc : ∑ j, (c j : ℚ) = R := by
    have : ∑ j, c j = R :=
      (Finset.card_eq_sum_card_fiberwise (f := fun v : ArrVertex (2 + m) 2 => v.val 1)
        (t := Finset.univ) fun _ _ => Finset.mem_univ _).symm
    exact_mod_cast this
  have hnR : n * ((R : ℚ) / n) = R := by field_simp
  have hcentre : ∀ f : Fin (2 + m) → ℚ, ∑ i, f i = R →
      ∑ i, (f i - R / n) ^ 2 = (∑ i, f i ^ 2) - R ^ 2 / n := by
    intro f hf
    have h1 : ∀ i, (f i - R / n) ^ 2 = f i ^ 2 - 2 * (R / n) * f i + (R / n) ^ 2 := by
      intro i; ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hf,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard]
    field_simp
    ring
  have h0 : ∑ i, ∑ j, g i j = 0 := by
    simp only [hgrow, Finset.sum_sub_distrib, hsumr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hcard, hnR, sub_self]
  have hsq : ∑ i, ∑ j, g i j ^ 2 = R - R ^ 2 / (n * (n - 1)) := by
    have h1 : ∀ i j, g i j ^ 2 =
        χ i j * (1 - 2 * a) + a * (if i = j then 0 else a) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [hg, hdiagχ]
      · simp only [hg, ite_eq_right hij, hχ]; split_ifs <;> ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hrow,
      hsumr, hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hcard]
    rw [ha]; field_simp; ring
  have hp := offDiag_poincare g (fun i => by simp [hg, hdiagχ]) h0
  simp only [hgrow, hgcol] at hp
  rw [hcentre _ hsumr, hcentre _ hsumc, hsq, hcard] at hp
  have hcountQ : ((edgeBdry S).card : ℚ) + (∑ i, (r i : ℚ) ^ 2) + (∑ j, (c j : ℚ) ^ 2) =
      R * (2 * m) + 2 * R := by exact_mod_cast hcount
  set E : ℚ := ((edgeBdry S).card : ℚ) with hE
  set V : ℚ := n * (n - 1) with hVdef
  have hVpos : 0 < V := by
    have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    rw [hVdef, hn]; nlinarith
  have hmQ : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hlow : (m : ℚ) * R * (V - R) ≤ V * E := by
    have h2 : n * (R - R ^ 2 / V) + 2 * (R ^ 2 / n) = (m + 2) * R + m * R ^ 2 / V := by
      rw [hVdef, show (m : ℚ) = n - 2 by rw [hn]; ring]
      field_simp; ring
    have h3 : (m : ℚ) * R - m * R ^ 2 / V ≤ E := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hVpos.le
    have h5 : V * ((m : ℚ) * R - m * R ^ 2 / V) = m * R * (V - R) := by
      field_simp
    linarith
  have hRlo : (m : ℚ) + 2 ≤ R := by exact_mod_cast (show m + 2 ≤ R by omega)
  have hRhi : 2 * (R : ℚ) ≤ V := by
    have : ((2 * R : ℕ) : ℚ) ≤ (((m + 2) * (m + 1) : ℕ) : ℚ) := by exact_mod_cast hhalf
    push_cast at this
    rw [hVdef, hn]; linarith
  have hmono : ((m : ℚ) + 2) * (V - (m + 2)) ≤ R * (V - R) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hRlo) (show (0 : ℚ) ≤ V - R - (m + 2) by linarith)]
  by_contra hcon
  have hEle : E ≤ (m + 1) * m - 1 := by
    have : (edgeBdry S).card + 1 ≤ (m + 1) * m := by omega
    have : (((edgeBdry S).card + 1 : ℕ) : ℚ) ≤ (((m + 1) * m : ℕ) : ℚ) := by
      exact_mod_cast this
    push_cast at this
    rw [hE]; linarith
  have h6 := mul_le_mul_of_nonneg_left hmono (show (0 : ℚ) ≤ m by positivity)
  have h7 := mul_le_mul_of_nonneg_left hEle hVpos.le
  have hVval : V = (m + 2) * (m + 1) := by rw [hVdef, hn]; ring
  rw [hVval] at hlow h6 h7
  nlinarith

end BaseCaseTwo

end Arrangement.EdgeConnectivity
