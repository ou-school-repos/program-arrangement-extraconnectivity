import Arrangement.ArrDefs
import Mathlib.Tactic

/-!
# Zero-slack edge connectivity: boundary counting and coordinate slicing
-/

set_option autoImplicit false

namespace Arrangement.EdgeConnectivity

open Finset Function

section Helpers

variable {n k : ℕ}

/-- Ordered boundary edges `(u, v)` with `u ∈ S`, `v ∉ S`, and `u ~ v`. -/
noncomputable def edgeBdry (S : Finset (ArrVertex n k)) :
    Finset (ArrVertex n k × ArrVertex n k) := by
  classical
  exact (S ×ˢ (Finset.univ \ S)).filter fun uv => arr_adjacent uv.1 uv.2

/-- Vertices adjacent to `u`. -/
noncomputable def nbrs (u : ArrVertex n k) : Finset (ArrVertex n k) := by
  classical
  exact Finset.univ.filter fun v => arr_adjacent u v

lemma arr_adjacent_irrefl (u : ArrVertex n k) : ¬ arr_adjacent u u := by
  simp [arr_adjacent]

lemma arr_adjacent_symm {u v : ArrVertex n k} (h : arr_adjacent u v) :
    arr_adjacent v u := by
  unfold arr_adjacent at h ⊢
  rw [show (Finset.univ.filter fun r : Fin k => v.val r ≠ u.val r) =
      Finset.univ.filter fun r : Fin k => u.val r ≠ v.val r from
    Finset.filter_congr fun _ _ => ne_comm]
  exact h

lemma agree_of_adj_of_ne {u v : ArrVertex n k} (h : arr_adjacent u v)
    {p : Fin k} (hp : u.val p ≠ v.val p) :
    ∀ r : Fin k, r ≠ p → u.val r = v.val r := by
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h
  have hpm : p ∈ Finset.univ.filter fun r : Fin k => u.val r ≠ v.val r := by
    simp [hp]
  rw [hq] at hpm
  have hpq : p = q := Finset.mem_singleton.mp hpm
  intro r hr
  by_contra hne
  have hrm : r ∈ Finset.univ.filter fun s : Fin k => u.val s ≠ v.val s := by
    simp [hne]
  rw [hq] at hrm
  exact hr ((Finset.mem_singleton.mp hrm).trans hpq.symm)

lemma adj_of_single_diff {u v : ArrVertex n k} (p : Fin k)
    (hp : u.val p ≠ v.val p) (hrest : ∀ r : Fin k, r ≠ p → u.val r = v.val r) :
    arr_adjacent u v := by
  unfold arr_adjacent
  have hset : (Finset.univ.filter fun r : Fin k => u.val r ≠ v.val r) = {p} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hne
      by_contra hrp
      exact hne (hrest r hrp)
    · rintro rfl
      exact hp
  rw [hset]
  simp

lemma upd_inj {f : Fin k → Fin n} (hf : Injective f) (p : Fin k) (s : Fin n)
    (hs : ∀ r, r ≠ p → f r ≠ s) : Injective (update f p s) := by
  intro a b h
  by_cases ha : a = p <;> by_cases hb : b = p
  · exact ha.trans hb.symm
  · subst ha
    have : s = f b := by simpa [update_apply, hb] using h
    exact absurd this.symm (hs b hb)
  · subst hb
    have : f a = s := by simpa [update_apply, ha] using h
    exact absurd this (hs a ha)
  · exact hf (by simpa [update_apply, ha, hb] using h)

lemma card_unused (u : ArrVertex n k) :
    (Finset.univ.filter fun s : Fin n => ∀ r : Fin k, u.val r ≠ s).card = n - k := by
  have h : (Finset.univ.filter fun s : Fin n => ∀ r : Fin k, u.val r ≠ s) =
      Finset.univ \ Finset.univ.image u.val := by
    ext s
    simp
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_image_of_injective _ u.property]
  simp

/-- Every vertex of `A(n, k)` has degree `k * (n - k)`. -/
theorem card_nbrs (u : ArrVertex n k) : (nbrs u).card = k * (n - k) := by
  classical
  have hprod :
      ((Finset.univ : Finset (Fin k)) ×ˢ
        (Finset.univ.filter fun s : Fin n => ∀ r : Fin k, u.val r ≠ s)).card =
      k * (n - k) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_unused]
  rw [← hprod]
  refine Finset.card_bij
    (fun (v : ArrVertex n k) (hv : v ∈ nbrs u) =>
      let h := (Finset.mem_filter.mp hv).2
      let p := Classical.choose (Finset.card_eq_one.mp h)
      (p, v.val p)) ?_ ?_ ?_
  · intro v hv
    have hadj : arr_adjacent u v := (Finset.mem_filter.mp hv).2
    set p := Classical.choose (Finset.card_eq_one.mp hadj)
    have hp_eq : (Finset.univ.filter fun r : Fin k => u.val r ≠ v.val r) = {p} :=
      Classical.choose_spec (Finset.card_eq_one.mp hadj)
    have hpne : u.val p ≠ v.val p := by
      have : p ∈ ({p} : Finset (Fin k)) := Finset.mem_singleton_self p
      rw [← hp_eq] at this
      exact (Finset.mem_filter.mp this).2
    have hagree := agree_of_adj_of_ne hadj hpne
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro r hr
    by_cases hrp : r = p
    · subst hrp
      exact hpne hr
    · exact hrp (v.property ((hagree r hrp).symm.trans hr))
  · intro v₁ hv₁ v₂ hv₂ heq
    have h₁ : arr_adjacent u v₁ := (Finset.mem_filter.mp hv₁).2
    have h₂ : arr_adjacent u v₂ := (Finset.mem_filter.mp hv₂).2
    set p₁ := Classical.choose (Finset.card_eq_one.mp h₁)
    set p₂ := Classical.choose (Finset.card_eq_one.mp h₂)
    have hp₁_eq := Classical.choose_spec (Finset.card_eq_one.mp h₁)
    have hp₂_eq := Classical.choose_spec (Finset.card_eq_one.mp h₂)
    have hp₁_ne : u.val p₁ ≠ v₁.val p₁ := by
      have : p₁ ∈ ({p₁} : Finset (Fin k)) := Finset.mem_singleton_self p₁
      rw [← hp₁_eq] at this
      exact (Finset.mem_filter.mp this).2
    have hp₂_ne : u.val p₂ ≠ v₂.val p₂ := by
      have : p₂ ∈ ({p₂} : Finset (Fin k)) := Finset.mem_singleton_self p₂
      rw [← hp₂_eq] at this
      exact (Finset.mem_filter.mp this).2
    obtain ⟨hp_eq, hval_eq⟩ := Prod.mk.inj heq
    have hpp : p₁ = p₂ := hp_eq
    have hvv : v₁.val p₁ = v₂.val p₂ := hval_eq
    rw [← hpp] at hvv
    apply Subtype.ext
    funext r
    by_cases hr : r = p₁
    · rw [hr]
      exact hvv
    · have hr₂ : r ≠ p₂ := fun h => hr (h.trans hpp.symm)
      exact (agree_of_adj_of_ne h₁ hp₁_ne r hr).symm.trans
        (agree_of_adj_of_ne h₂ hp₂_ne r hr₂)
  · rintro ⟨p, s⟩ hps
    have hs : ∀ r : Fin k, u.val r ≠ s :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hps).2).2
    let v : ArrVertex n k := ⟨update u.val p s, upd_inj u.property p s fun r _ => hs r⟩
    have hadj : arr_adjacent u v := adj_of_single_diff p (by simp [v, hs p]) (by
      intro r hr; simp [v, hr])
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
    set q := Classical.choose (Finset.card_eq_one.mp hadj)
    have hq_eq := Classical.choose_spec (Finset.card_eq_one.mp hadj)
    have hqp : p = q := by
      have : p ∈ Finset.univ.filter fun r : Fin k => u.val r ≠ v.val r := by
        simp [v, hs p]
      rw [hq_eq] at this
      exact Finset.mem_singleton.mp this
    show (q, v.val q) = (p, s)
    rw [← hqp]
    simp [v]

/-- Complement symmetry of the edge boundary. -/
theorem card_edgeBdry_compl (S : Finset (ArrVertex n k)) :
    (edgeBdry (Finset.univ \ S)).card = (edgeBdry S).card := by
  classical
  refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_
  · intro uv huv
    simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_not] at huv ⊢
    exact ⟨⟨huv.1.2, huv.1.1⟩, arr_adjacent_symm huv.2⟩
  · intro a _ b _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro uv huv
    simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at huv
    refine ⟨(uv.2, uv.1), ?_, rfl⟩
    simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_not]
    exact ⟨⟨huv.1.2, huv.1.1⟩, arr_adjacent_symm huv.2⟩

/-- Simple-graph degree bound: `|S| * k(n - k) ≤ |∂_E S| + |S| * (|S| - 1)`. -/
theorem edgeBdry_ge_simple (S : Finset (ArrVertex n k)) :
    S.card * (k * (n - k)) ≤ (edgeBdry S).card + S.card * (S.card - 1) := by
  classical
  have hsum : (edgeBdry S).card = ∑ u ∈ S, (nbrs u \ S).card := by
    have heq : edgeBdry S = S.biUnion fun u => (nbrs u \ S).image (Prod.mk u) := by
      ext ⟨a, b⟩
      simp only [edgeBdry, nbrs, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        exact ⟨a, ha, b, ⟨hab, hb⟩, rfl, rfl⟩
      · rintro ⟨u, hu, v, ⟨huv, hv⟩, rfl, rfl⟩
        exact ⟨⟨hu, hv⟩, huv⟩
    rw [heq, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun u _ =>
        Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hy
      exact hab (Prod.mk.inj h).1.symm
  rw [hsum]
  have hpoint : ∀ u ∈ S, k * (n - k) ≤ (nbrs u \ S).card + (S.card - 1) := by
    intro u hu
    have hsplit : (nbrs u).card = (nbrs u \ S).card + (nbrs u ∩ S).card :=
      (Finset.card_sdiff_add_card_inter (nbrs u) S).symm
    have hinter : nbrs u ∩ S ⊆ S.erase u := by
      intro v hv
      obtain ⟨hvn, hvS⟩ := Finset.mem_inter.mp hv
      refine Finset.mem_erase.mpr ⟨?_, hvS⟩
      intro h
      rw [h] at hvn
      exact arr_adjacent_irrefl u (Finset.mem_filter.mp hvn).2
    have hle : (nbrs u ∩ S).card ≤ S.card - 1 := by
      calc (nbrs u ∩ S).card ≤ (S.erase u).card := Finset.card_le_card hinter
        _ = S.card - 1 := Finset.card_erase_of_mem hu
    rw [card_nbrs u] at hsplit
    omega
  calc S.card * (k * (n - k))
      = ∑ _u ∈ S, k * (n - k) := by simp
    _ ≤ ∑ u ∈ S, ((nbrs u \ S).card + (S.card - 1)) := Finset.sum_le_sum hpoint
    _ = (∑ u ∈ S, (nbrs u \ S).card) + S.card * (S.card - 1) := by
        rw [Finset.sum_add_distrib]; simp

/-- Small-volume consequence (`h + 1 ≤ |S| ≤ m + 1`, `h ≤ m`, `k ≥ 2`). -/
theorem edgeBdry_ge_small {h : ℕ} (hk : 2 ≤ k) (hh : h ≤ n - k)
    (S : Finset (ArrVertex n k)) (hlo : h + 1 ≤ S.card) (hhi : S.card ≤ n - k + 1) :
    (h + 1) * (k * (n - k) - h) ≤ (edgeBdry S).card := by
  have hsimp := edgeBdry_ge_simple S
  set m := n - k
  set R := S.card
  have hkm : h ≤ k * m := by nlinarith
  have hquad : (h + 1) * (k * m - h) + R * (R - 1) ≤ R * (k * m) := by
    have hR1 : 1 ≤ R := by omega
    rcases Nat.eq_or_lt_of_le hlo with heq | hlt
    · rw [← heq, Nat.add_sub_cancel, ← Nat.mul_add, Nat.sub_add_cancel hkm]
    · have h2m : 2 * m ≤ k * m := Nat.mul_le_mul_right _ hk
      have h2 : R + h ≤ k * m := by omega
      have hprod : (0 : ℤ) ≤ ((R : ℤ) - h - 1) * ((k : ℤ) * m - R - h) := by
        apply mul_nonneg
        · omega
        · have : ((R + h : ℕ) : ℤ) ≤ ((k * m : ℕ) : ℤ) := by exact_mod_cast h2
          push_cast at this
          linarith
      zify [hkm, hR1]
      nlinarith [hprod]
  omega

/-- Mid-volume simple-graph shortcut (`m + 1 ≤ |S| ≤ (k - 1) * m`). -/
theorem edgeBdry_ge_mid_simple (hk : 2 ≤ k) (S : Finset (ArrVertex n k))
    (hlo : n - k + 1 ≤ S.card) (hhi : S.card ≤ (k - 1) * (n - k)) :
    (n - k + 1) * ((k - 1) * (n - k)) ≤ (edgeBdry S).card := by
  have hsimp := edgeBdry_ge_simple S
  set m := n - k
  set R := S.card
  have hquad : (m + 1) * ((k - 1) * m) + R * (R - 1) ≤ R * (k * m) := by
    have hR1 : 1 ≤ R := by omega
    have hk1 : 1 ≤ k := by omega
    have hprod : (0 : ℤ) ≤ ((R : ℤ) - m - 1) * (((k : ℤ) - 1) * m - R) := by
      apply mul_nonneg
      · omega
      · have : (R : ℤ) ≤ (((k - 1) * m : ℕ) : ℤ) := by exact_mod_cast hhi
        rw [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one] at this
        linarith
    zify [hR1, hk1]
    nlinarith [hprod]
  omega

end Helpers

section DescFactorialHelpers

lemma succ_mul_descFactorial (n k : ℕ) :
    (n + 1) * n.descFactorial k = (n + 1).descFactorial (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub, ← ih]
    ring

lemma descFactorial_ge_pair (m r : ℕ) (hr : 2 ≤ r) :
    (m + r) * (m + 1) ≤ (m + r).descFactorial r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr2 : r = 1
    · subst hr2
      simp [Nat.descFactorial_succ]
      exact le_of_eq (Nat.mul_comm _ _)
    · have hr' : 2 ≤ r := by omega
      have h1 := ih hr'
      rw [show m + (r + 1) = (m + r) + 1 by omega, ← succ_mul_descFactorial]
      have h2 : m + 1 ≤ (m + r).descFactorial r := by nlinarith
      exact Nat.mul_le_mul_left _ h2

lemma descFactorial_ge_top_two (a r : ℕ) (hr : 2 ≤ r) (hra : r ≤ a) :
    a * (a - 1) ≤ a.descFactorial r := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  rw [← succ_mul_descFactorial, ← succ_mul_descFactorial]
  have hpos : 1 ≤ a'.descFactorial r' := by
    have hle : r' ≤ a' := by omega
    clear hr hra
    induction r' with
    | zero => simp
    | succ j ih =>
      rw [Nat.descFactorial_succ]
      exact Nat.mul_pos (by omega) (ih (by omega))
  have hmul := Nat.mul_le_mul_left ((a' + 2) * (a' + 1)) hpos
  simpa [Nat.mul_assoc] using hmul

lemma descFactorial_match_ge (m k : ℕ) (hk : 3 ≤ k) (hm : 1 ≤ m) :
    (m + 1) * m ≤ (m + k - 2).descFactorial (k - 1) := by
  obtain ⟨r, hr⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  subst hr
  rw [show m + (r + 3) - 2 = m + r + 1 by omega, show r + 3 - 1 = r + 2 by omega]
  clear hk
  induction r with
  | zero =>
    simp [Nat.descFactorial_succ]
    exact le_of_eq (Nat.mul_comm _ _)
  | succ r ih =>
    rw [show m + (r + 1) + 1 = (m + r + 1) + 1 by omega, ← succ_mul_descFactorial]
    have : 1 * ((m + 1) * m) ≤ (m + r + 1 + 1) * (m + r + 1).descFactorial (r + 2) :=
      Nat.mul_le_mul (by omega) ih
    simpa using this

lemma two_mul_descFactorial_match_ge (m k : ℕ) (hk : 3 ≤ k) (hm : 1 ≤ m) :
    (m + 1) * ((k - 1) * m) ≤ 2 * (m + k - 2).descFactorial (k - 1) := by
  by_cases hk3 : k = 3
  · subst hk3
    have h1 : (m + 1).descFactorial 2 = (m + 1) * m := by
      simp [Nat.descFactorial_succ, Nat.mul_comm]
    rw [show m + 3 - 2 = m + 1 by omega, show 3 - 1 = 2 by omega, h1]
    ring_nf
    omega
  · obtain ⟨j, hj⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    subst hj
    have hlow := descFactorial_match_ge m (j + 3) (by omega) hm
    rw [show m + (j + 3) - 2 = m + j + 1 by omega, show j + 3 - 1 = j + 2 by omega] at hlow
    rw [show m + (j + 4) - 2 = (m + j + 1) + 1 by omega,
      show j + 4 - 1 = (j + 2) + 1 by omega, ← succ_mul_descFactorial]
    have hmul : (j + 3) * ((m + 1) * m) ≤
        (m + j + 1 + 1) * (m + j + 1).descFactorial (j + 2) :=
      Nat.mul_le_mul (by omega) hlow
    calc (m + 1) * ((j + 2 + 1) * m) = (j + 3) * ((m + 1) * m) := by ring
      _ ≤ _ := hmul
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

end DescFactorialHelpers

section SlicingPrimitives

/-- Lift a vertex of `A(n', k')` into `A(n' + 1, k' + 1)` with first coordinate `s`. -/
def liftSlice {n' k' : ℕ} (s : Fin (n' + 1)) (u : ArrVertex n' k') :
    ArrVertex (n' + 1) (k' + 1) :=
  ⟨Fin.cons s (fun r => s.succAbove (u.val r)),
    Fin.cons_injective_iff.mpr ⟨fun ⟨_, h⟩ => Fin.succAbove_ne _ _ h,
      Fin.succAbove_right_injective.comp u.property⟩⟩

lemma liftSlice_inj {n' k' : ℕ} (s : Fin (n' + 1)) : Injective (liftSlice (k' := k') s) := by
  intro u v h
  apply Subtype.ext
  funext r
  have hr := congrArg (fun w : ArrVertex (n' + 1) (k' + 1) => w.val r.succ) h
  have h' : s.succAbove (u.val r) = s.succAbove (v.val r) := hr
  exact Fin.succAbove_right_injective h'

lemma liftSlice_adj_iff {n' k' : ℕ} (s : Fin (n' + 1)) (u v : ArrVertex n' k') :
    arr_adjacent (liftSlice s u) (liftSlice s v) ↔ arr_adjacent u v := by
  unfold arr_adjacent
  have hbij :
      (Finset.univ.filter fun r : Fin (k' + 1) =>
        (liftSlice s u).val r ≠ (liftSlice s v).val r).card =
      (Finset.univ.filter fun r : Fin k' => u.val r ≠ v.val r).card := by
    refine Finset.card_bij (fun r hr => r.pred (by
      intro h0
      subst h0
      exact (Finset.mem_filter.mp hr).2 rfl)) ?_ ?_ ?_
    · intro r hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro heq
      have hne := (Finset.mem_filter.mp hr).2
      have h0 : r ≠ 0 := by rintro rfl; exact hne rfl
      obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr h0
      simp only [Fin.pred_succ] at heq
      exact hne (congrArg s.succAbove heq)
    · intro a ha b hb h
      have ha0 : a ≠ 0 := by rintro rfl; exact (Finset.mem_filter.mp ha).2 rfl
      have hb0 : b ≠ 0 := by rintro rfl; exact (Finset.mem_filter.mp hb).2 rfl
      obtain ⟨a', rfl⟩ := Fin.exists_succ_eq.mpr ha0
      obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr hb0
      simpa [Fin.pred_succ] using congrArg Fin.succ h
    · intro r hr
      refine ⟨r.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.pred_succ r⟩
      intro heq
      have h' : s.succAbove (u.val r) = s.succAbove (v.val r) := heq
      exact (Finset.mem_filter.mp hr).2 (Fin.succAbove_right_injective h')
  rw [hbij]

/-- Equivalence `ArrVertex (n' + 1) (k' + 1) ≃ Fin (n' + 1) × ArrVertex n' k'`. -/
noncomputable def sliceEquiv (n' k' : ℕ) :
    ArrVertex (n' + 1) (k' + 1) ≃ Fin (n' + 1) × ArrVertex n' k' := by
  classical
  refine (Equiv.ofBijective
    (fun p : Fin (n' + 1) × ArrVertex n' k' => liftSlice p.1 p.2) ⟨?_, ?_⟩).symm
  · rintro ⟨s₁, u₁⟩ ⟨s₂, u₂⟩ h
    have hs : s₁ = s₂ := by simpa [liftSlice] using congrArg (fun w => w.val 0) h
    subst hs
    exact Prod.ext rfl (liftSlice_inj s₁ h)
  · intro w
    let s := w.val 0
    have hne : ∀ r : Fin k', w.val r.succ ≠ s := fun r h =>
      Fin.succ_ne_zero r (w.property h)
    let f : Fin k' → Fin n' := fun r => Classical.choose (Fin.exists_succAbove_eq (hne r))
    have hf_spec : ∀ r : Fin k', s.succAbove (f r) = w.val r.succ := fun r =>
      Classical.choose_spec (Fin.exists_succAbove_eq (hne r))
    have hfinj : Injective f := fun a b hab =>
      Fin.succ_injective _ (w.property (by rw [← hf_spec a, ← hf_spec b, hab]))
    refine ⟨(s, ⟨f, hfinj⟩), ?_⟩
    apply Subtype.ext
    funext r
    refine Fin.cases rfl (fun r' => ?_) r
    simpa [liftSlice] using hf_spec r'

/-- Exact vertex count `|A(n, k)| = (n)_k`. -/
theorem card_arrVertex (n k : ℕ) :
    Fintype.card (ArrVertex n k) = n.descFactorial k := by
  induction k generalizing n with
  | zero =>
    have : Unique (ArrVertex n 0) :=
      { default := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
        uniq := fun u => Subtype.ext (funext fun a => Fin.elim0 a) }
    simp
  | succ k ih =>
    cases n with
    | zero =>
      have : IsEmpty (ArrVertex 0 (k + 1)) := ⟨fun u => Fin.elim0 (u.val 0)⟩
      simp
    | succ n' =>
      rw [Fintype.card_congr (sliceEquiv n' k), Fintype.card_prod, Fintype.card_fin, ih n',
        succ_mul_descFactorial]

/-- Drop coordinate `0`. -/
def tailWord {n k' : ℕ} (w : ArrVertex n (k' + 1)) : ArrVertex n k' :=
  ⟨fun r => w.val r.succ, fun _a _b h => Fin.succ_injective _ (w.property h)⟩

/-- Slice `Q_s ⊆ A(n', k')` of vertices in `S ⊆ A(n' + 1, k' + 1)` with `w.val 0 = s`. -/
noncomputable def sliceAt0 {n' k' : ℕ} (S : Finset (ArrVertex (n' + 1) (k' + 1)))
    (s : Fin (n' + 1)) : Finset (ArrVertex n' k') := by
  classical
  exact Finset.univ.filter fun u => liftSlice s u ∈ S

lemma card_sliceAt0_sum {n' k' : ℕ} (S : Finset (ArrVertex (n' + 1) (k' + 1))) :
    ∑ s : Fin (n' + 1), (sliceAt0 S s).card = S.card := by
  classical
  have hbij : (Finset.univ.sigma fun s : Fin (n' + 1) => sliceAt0 S s).card = S.card := by
    refine Finset.card_bij (fun p _ => liftSlice p.1 p.2) ?_ ?_ ?_
    · intro p hp
      exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    · rintro ⟨s₁, u₁⟩ _ ⟨s₂, u₂⟩ _ h
      have hs : s₁ = s₂ := by simpa [liftSlice] using congrArg (fun w => w.val 0) h
      subst hs
      exact Sigma.ext rfl (heq_of_eq (liftSlice_inj s₁ h))
    · intro w hw
      let p := sliceEquiv n' k' w
      have hpw : liftSlice p.1 p.2 = w := (sliceEquiv n' k').symm_apply_apply w
      refine ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw.symm ▸ hw⟩⟩, hpw⟩
  simpa [Finset.card_sigma] using hbij

/-- Fiber of `S` over a tail word `p : ArrVertex n k'`. -/
noncomputable def tailFiber {n k' : ℕ} (S : Finset (ArrVertex n (k' + 1)))
    (p : ArrVertex n k') : Finset (ArrVertex n (k' + 1)) := by
  classical
  exact S.filter fun w => tailWord w = p

lemma card_tailFiber_univ {n k' : ℕ} (p : ArrVertex n k') :
    (tailFiber (Finset.univ : Finset (ArrVertex n (k' + 1))) p).card = n - k' := by
  classical
  rw [← card_unused p]
  refine Finset.card_bij (fun w _ => w.val 0) ?_ ?_ ?_
  · intro w hw
    have hp : tailWord w = p := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr => ?_⟩
    have : w.val r.succ = w.val 0 := by
      simpa [tailWord] using (congrArg (fun x => x.val r) hp).trans hr
    exact Fin.succ_ne_zero r (w.property this)
  · intro w₁ hw₁ w₂ hw₂ h0
    have hp₁ : tailWord w₁ = p := (Finset.mem_filter.mp hw₁).2
    have hp₂ : tailWord w₂ = p := (Finset.mem_filter.mp hw₂).2
    apply Subtype.ext
    funext r
    refine Fin.cases h0 (fun r' => ?_) r
    exact congrArg (fun x => x.val r') (hp₁.trans hp₂.symm)
  · intro s hs
    have hfresh : ∀ r : Fin k', p.val r ≠ s := (Finset.mem_filter.mp hs).2
    let w : ArrVertex n (k' + 1) := ⟨Fin.cons s p.val,
      Fin.cons_injective_iff.mpr ⟨fun ⟨r, h⟩ => hfresh r h, p.property⟩⟩
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    apply Subtype.ext
    funext r
    rfl

/-- In-slice boundary edges (same coordinate `0`). -/
noncomputable def inSliceBdry {n' k' : ℕ} (S : Finset (ArrVertex (n' + 1) (k' + 1))) :
    Finset (ArrVertex (n' + 1) (k' + 1) × ArrVertex (n' + 1) (k' + 1)) := by
  classical
  exact (edgeBdry S).filter fun uv => uv.1.val 0 = uv.2.val 0

/-- Cross-slice boundary edges (different coordinate `0`). -/
noncomputable def crossSliceBdry {n' k' : ℕ} (S : Finset (ArrVertex (n' + 1) (k' + 1))) :
    Finset (ArrVertex (n' + 1) (k' + 1) × ArrVertex (n' + 1) (k' + 1)) := by
  classical
  exact (edgeBdry S).filter fun uv => uv.1.val 0 ≠ uv.2.val 0

lemma card_edgeBdry_eq_in_add_cross {n' k' : ℕ} (S : Finset (ArrVertex (n' + 1) (k' + 1))) :
    (edgeBdry S).card = (inSliceBdry S).card + (crossSliceBdry S).card := by
  classical
  exact (Finset.card_filter_add_card_filter_not (s := edgeBdry S)
    (fun uv => uv.1.val 0 = uv.2.val 0)).symm

/-- In-slice boundary count equals the sum of slice edge boundaries. -/
theorem card_edgeBdry_in {n' k' : ℕ} (S : Finset (ArrVertex (n' + 1) (k' + 1))) :
    (inSliceBdry S).card = ∑ s : Fin (n' + 1), (edgeBdry (sliceAt0 S s)).card := by
  classical
  have hbij : (inSliceBdry S).card =
      (Finset.univ.sigma fun s : Fin (n' + 1) => edgeBdry (sliceAt0 S s)).card := by
    refine (Finset.card_bij
      (fun (p : Σ s : Fin (n' + 1), ArrVertex n' k' × ArrVertex n' k') _ =>
        (liftSlice p.1 p.2.1, liftSlice p.1 p.2.2)) ?_ ?_ ?_).symm
    · rintro ⟨s, u, v⟩ hp
      have huv := (Finset.mem_sigma.mp hp).2
      simp only [edgeBdry, sliceAt0, Finset.mem_filter, Finset.mem_product,
        Finset.mem_sdiff, Finset.mem_univ, true_and] at huv
      refine Finset.mem_filter.mpr ⟨?_, rfl⟩
      simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      exact ⟨⟨huv.1.1, huv.1.2⟩, (liftSlice_adj_iff s u v).mpr huv.2⟩
    · rintro ⟨s₁, u₁, v₁⟩ _ ⟨s₂, u₂, v₂⟩ _ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have hs : s₁ = s₂ := by simpa [liftSlice] using congrArg (fun w => w.val 0) h1
      subst hs
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (liftSlice_inj s₁ h1) (liftSlice_inj s₁ h2)))
    · rintro ⟨w₁, w₂⟩ hw
      have hmem := (Finset.mem_filter.mp hw).1
      have h0 : w₁.val 0 = w₂.val 0 := (Finset.mem_filter.mp hw).2
      simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hmem
      let p₁ := sliceEquiv n' k' w₁
      let p₂ := sliceEquiv n' k' w₂
      have hp₁ : liftSlice p₁.1 p₁.2 = w₁ := (sliceEquiv n' k').symm_apply_apply w₁
      have hp₂ : liftSlice p₂.1 p₂.2 = w₂ := (sliceEquiv n' k').symm_apply_apply w₂
      have hs : p₁.1 = p₂.1 := by
        have e1 : p₁.1 = w₁.val 0 := by simpa [liftSlice] using congrArg (fun w => w.val 0) hp₁
        have e2 : p₂.1 = w₂.val 0 := by simpa [liftSlice] using congrArg (fun w => w.val 0) hp₂
        exact e1.trans (h0.trans e2.symm)
      refine ⟨⟨p₁.1, p₁.2, p₂.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩,
        Prod.ext hp₁ (by rw [hs]; exact hp₂)⟩
      simp only [edgeBdry, sliceAt0, Finset.mem_filter, Finset.mem_product,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      refine ⟨⟨hp₁.symm ▸ hmem.1.1, ?_⟩, (liftSlice_adj_iff p₁.1 p₁.2 p₂.2).mp ?_⟩
      · rw [hs, hp₂]; exact hmem.1.2
      · rw [hp₁, hs, hp₂]; exact hmem.2
  simpa [Finset.card_sigma] using hbij

/-- Cross-slice boundary count equals `∑_p c(p) * (m + 1 - c(p))`. -/
theorem card_edgeBdry_cross {n' k' : ℕ} (S : Finset (ArrVertex (n' + 1) (k' + 1))) :
    (crossSliceBdry S).card =
      ∑ p : ArrVertex (n' + 1) k',
        (tailFiber S p).card * (n' + 1 - k' - (tailFiber S p).card) := by
  classical
  have hbij : (crossSliceBdry S).card =
      (Finset.univ.sigma fun p : ArrVertex (n' + 1) k' =>
        tailFiber S p ×ˢ tailFiber (Finset.univ \ S) p).card := by
    refine (Finset.card_bij
      (fun (x : Σ _ : ArrVertex (n' + 1) k',
        ArrVertex (n' + 1) (k' + 1) × ArrVertex (n' + 1) (k' + 1)) _ => x.2) ?_ ?_ ?_).symm
    · rintro ⟨p, u, v⟩ hx
      have huv := (Finset.mem_sigma.mp hx).2
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      obtain ⟨huS, hup⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvS, hvp⟩ := Finset.mem_filter.mp hv
      have hnot : v ∉ S := (Finset.mem_sdiff.mp hvS).2
      have hne0 : u.val 0 ≠ v.val 0 := by
        intro h0
        apply hnot
        have huv_eq : u = v := by
          apply Subtype.ext
          funext r
          refine Fin.cases h0 (fun r' => ?_) r
          exact congrArg (fun z => z.val r') (hup.trans hvp.symm)
        exact huv_eq ▸ huS
      have hadj : arr_adjacent u v := adj_of_single_diff 0 hne0 fun r hr => by
        obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hr
        exact congrArg (fun z => z.val r') (hup.trans hvp.symm)
      refine Finset.mem_filter.mpr ⟨?_, hne0⟩
      simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      exact ⟨⟨huS, hnot⟩, hadj⟩
    · rintro ⟨p₁, u₁, v₁⟩ hx₁ ⟨p₂, u₂, v₂⟩ hx₂ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hp₁ : tailWord u₁ = p₁ :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx₁).2).1).2
      have hp₂ : tailWord u₁ = p₂ :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx₂).2).1).2
      exact Sigma.ext (hp₁.symm.trans hp₂) HEq.rfl
    · rintro ⟨u, v⟩ huv
      have hmem := (Finset.mem_filter.mp huv).1
      have hne0 : u.val 0 ≠ v.val 0 := (Finset.mem_filter.mp huv).2
      simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hmem
      have htail : tailWord v = tailWord u := by
        apply Subtype.ext
        funext r
        exact (agree_of_adj_of_ne hmem.2 hne0 r.succ (Fin.succ_ne_zero r)).symm
      refine ⟨⟨tailWord u, u, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hmem.1.1, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem.1.2⟩, htail⟩⟩⟩, rfl⟩
  rw [hbij, Finset.card_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.card_product]
  congr 1
  have hdisj : Disjoint (tailFiber S p) (tailFiber (Finset.univ \ S) p) := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw₂).1).2 (Finset.mem_filter.mp hw₁).1
  have hunion : tailFiber S p ∪ tailFiber (Finset.univ \ S) p =
      tailFiber (Finset.univ : Finset (ArrVertex (n' + 1) (k' + 1))) p := by
    ext w
    simp only [Finset.mem_union, tailFiber, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    tauto
  have htot := card_tailFiber_univ p
  rw [← hunion, Finset.card_union_of_disjoint hdisj] at htot
  omega

/-- Exact edge-slicing decomposition along coordinate `0`. -/
theorem card_edgeBdry_slice {n' k' : ℕ} (S : Finset (ArrVertex (n' + 1) (k' + 1))) :
    (edgeBdry S).card =
      (∑ s : Fin (n' + 1), (edgeBdry (sliceAt0 S s)).card) +
      (∑ p : ArrVertex (n' + 1) k',
        (tailFiber S p).card * (n' + 1 - k' - (tailFiber S p).card)) := by
  rw [card_edgeBdry_eq_in_add_cross, card_edgeBdry_in, card_edgeBdry_cross]

end SlicingPrimitives

end Arrangement.EdgeConnectivity
