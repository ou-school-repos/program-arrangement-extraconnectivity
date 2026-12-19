import Arrangement.ArrDefs
import Mathlib.Tactic

/-!
# Zero-slack `h`-extra and `h`-restricted edge connectivity of `A(n, k)`

For every `k ≥ 2`, `m = n - k ≥ 1`, and `0 ≤ h ≤ m`, both the `h`-extra edge
connectivity `λ_h(A(n, k))` and the `h`-restricted edge connectivity
`λ^(h)(A(n, k))` exist and equal `(h + 1) * (k * (n - k) - h)`:

* `edge_profile_lower_bound`: every `S ⊆ A(n, k)` with `h + 1 ≤ |S| ≤ |V| / 2`
  has at least `(h + 1) * (k * (n - k) - h)` external boundary edges.
* `extraEdgeCut_card_ge` / `restrictedEdgeCut_card_ge`: matching lower bounds
  for undirected `h`-extra and `h`-restricted edge cuts.
* `fiberCliqueCut_spec`: a single fiber clique `K_{h+1}` gives a matching
  `h`-restricted (hence `h`-extra) edge cut of exact size
  `(h + 1) * (k * (n - k) - h)`.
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

private lemma arr_adjacent_irrefl (u : ArrVertex n k) : ¬ arr_adjacent u u := by
  simp [arr_adjacent]

private lemma arr_adjacent_symm {u v : ArrVertex n k} (h : arr_adjacent u v) :
    arr_adjacent v u := by
  unfold arr_adjacent at h ⊢
  rw [show (Finset.univ.filter fun r : Fin k => v.val r ≠ u.val r) =
      Finset.univ.filter fun r : Fin k => u.val r ≠ v.val r from
    Finset.filter_congr fun _ _ => ne_comm]
  exact h

private lemma agree_of_adj_of_ne {u v : ArrVertex n k} (h : arr_adjacent u v)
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

private lemma adj_of_single_diff {u v : ArrVertex n k} (p : Fin k)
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

private lemma upd_inj {f : Fin k → Fin n} (hf : Injective f) (p : Fin k) (s : Fin n)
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

private lemma card_unused (u : ArrVertex n k) :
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
      rintro rfl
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

private lemma succ_mul_descFactorial (n k : ℕ) :
    (n + 1) * n.descFactorial k = (n + 1).descFactorial (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub, ← ih]
    ring

private lemma descFactorial_ge_pair (m r : ℕ) (hr : 2 ≤ r) :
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

private lemma descFactorial_ge_top_two (a r : ℕ) (hr : 2 ≤ r) (hra : r ≤ a) :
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

private lemma descFactorial_match_ge (m k : ℕ) (hk : 3 ≤ k) (hm : 1 ≤ m) :
    (m + 1) * m ≤ (m + k - 2).descFactorial (k - 1) := by
  obtain ⟨r, hr⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  subst hr
  rw [show m + (r + 3) - 2 = m + r + 1 by omega, show r + 3 - 1 = r + 2 by omega]
  clear hk
  induction r with
  | zero =>
    simp [Nat.descFactorial_succ]
  | succ r ih =>
    rw [show m + (r + 1) + 1 = (m + r + 1) + 1 by omega, ← succ_mul_descFactorial]
    have : 1 * ((m + 1) * m) ≤ (m + r + 1 + 1) * (m + r + 1).descFactorial (r + 2) :=
      Nat.mul_le_mul (by omega) ih
    simpa using this

private lemma two_mul_descFactorial_match_ge (m k : ℕ) (hk : 3 ≤ k) (hm : 1 ≤ m) :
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
  ⟨Fin.cons s (fun r => s.succAbove (u.val r)), by
    intro a b h
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
    · rfl
    · have h' : s = s.succAbove (u.val b') := h
      exact absurd h'.symm (Fin.succAbove_ne _ _)
    · have h' : s.succAbove (u.val a') = s := h
      exact absurd h' (Fin.succAbove_ne _ _)
    · have h' : s.succAbove (u.val a') = s.succAbove (u.val b') := h
      exact congrArg Fin.succ (u.property (Fin.succAbove_right_injective h'))⟩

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
      exact congrArg s.succAbove heq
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
    haveI : Unique (ArrVertex n 0) :=
      { default := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
        uniq := fun u => Subtype.ext (funext fun a => Fin.elim0 a) }
    simp
  | succ k ih =>
    cases n with
    | zero =>
      haveI : IsEmpty (ArrVertex 0 (k + 1)) := ⟨fun u => Fin.elim0 (u.val 0)⟩
      simp
    | succ n' =>
      rw [Fintype.card_congr (sliceEquiv n' k), Fintype.card_prod, Fintype.card_fin, ih n',
        succ_mul_descFactorial]

/-- Drop coordinate `0`. -/
def tailWord {n k' : ℕ} (w : ArrVertex n (k' + 1)) : ArrVertex n k' :=
  ⟨fun r => w.val r.succ, fun a b h => Fin.succ_injective _ (w.property h)⟩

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
    let w : ArrVertex n (k' + 1) := ⟨Fin.cons s p.val, by
      intro a b h
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
      · rfl
      · exact absurd h.symm (hfresh b')
      · exact absurd h (hfresh a')
      · exact congrArg Fin.succ (p.property (by simpa using h))⟩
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

section BaseCaseTwo

private lemma card_coord0_fiber_two (m : ℕ) (i : Fin (2 + m)) :
    ((Finset.univ : Finset (ArrVertex (2 + m) 2)).filter fun u => u.val 0 = i).card = m + 1 := by
  classical
  have heq_n : 2 + m = (1 + m) + 1 := by omega
  let e : ArrVertex (2 + m) 2 ≃ ArrVertex ((1 + m) + 1) 2 :=
    { toFun := fun u => ⟨fun r => Fin.cast heq_n (u.val r),
        fun a b h => u.property (Fin.cast_injective heq_n h)⟩
      invFun := fun u => ⟨fun r => Fin.cast heq_n.symm (u.val r),
        fun a b h => u.property (Fin.cast_injective heq_n.symm h)⟩
      left_inv := fun u => by ext r; simp
      right_inv := fun u => by ext r; simp }
  have hbij :
      ((Finset.univ : Finset (ArrVertex (2 + m) 2)).filter fun u => u.val 0 = i).card =
      Fintype.card (ArrVertex (1 + m) 1) := by
    refine (Finset.card_bij (fun (u : ArrVertex (1 + m) 1) _ =>
        e.symm (liftSlice (Fin.cast heq_n i) u)) ?_ ?_ ?_).symm
    · intro u _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [e, liftSlice]
    · intro a _ b _ h
      exact liftSlice_inj (Fin.cast heq_n i) (e.symm.injective h)
    · intro w hw
      let p := sliceEquiv (1 + m) 1 (e w)
      have hpw : liftSlice p.1 p.2 = e w := (sliceEquiv (1 + m) 1).symm_apply_apply (e w)
      have hp1 : p.1 = Fin.cast heq_n i := by
        have h0 := congrArg (fun z => z.val 0) hpw
        have hw0 : w.val 0 = i := (Finset.mem_filter.mp hw).2
        simpa [liftSlice, e, hw0] using h0
      refine ⟨p.2, Finset.mem_univ _, ?_⟩
      rw [← hp1, hpw, e.symm_apply_apply]
  rw [hbij, card_arrVertex]
  simp [Nat.add_comm]

private lemma card_coord1_fiber_two (m : ℕ) (j : Fin (2 + m)) :
    ((Finset.univ : Finset (ArrVertex (2 + m) 2)).filter fun u => u.val 1 = j).card = m + 1 := by
  classical
  let p : ArrVertex (2 + m) 1 := ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩
  have htf := card_tailFiber_univ (n := 2 + m) (k' := 1) p
  have heq : tailFiber (Finset.univ : Finset (ArrVertex (2 + m) 2)) p =
      (Finset.univ : Finset (ArrVertex (2 + m) 2)).filter fun u => u.val 1 = j := by
    ext u
    simp only [tailFiber, tailWord, Finset.mem_filter, Finset.mem_univ, true_and,
      Subtype.ext_iff, funext_iff, p]
    exact ⟨fun h => h 0, fun h a => by rw [Fin.eq_zero a]; exact h⟩
  rw [← heq, htf]
  omega

/-- Base case `k = 2`: for `m ≥ 1`, `m + 1 ≤ |S| ≤ |V| / 2`, `|∂_E S| ≥ (m + 1) * m`. -/
theorem edgeBdry_two_ge (m : ℕ) (hm : 1 ≤ m) (S : Finset (ArrVertex (2 + m) 2))
    (hlo : m + 1 ≤ S.card) (hhalf : 2 * S.card ≤ Fintype.card (ArrVertex (2 + m) 2)) :
    (m + 1) * m ≤ (edgeBdry S).card := by
  classical
  let n := 2 + m
  have hV : Fintype.card (ArrVertex n 2) = n * (n - 1) := by
    rw [card_arrVertex]
    simp [n, Nat.descFactorial_succ]
  rw [hV] at hhalf
  let r : Fin n → ℕ := fun i => (S.filter fun u => u.val 0 = i).card
  let c : Fin n → ℕ := fun j => (S.filter fun u => u.val 1 = j).card
  have hr_le : ∀ i, r i ≤ m + 1 := fun i =>
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans_eq
      (card_coord0_fiber_two m i)
  have hc_le : ∀ j, c j ≤ m + 1 := fun j =>
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans_eq
      (card_coord1_fiber_two m j)
  -- Row + column boundary decomposition for `k = 2`.
  have hbdry : (edgeBdry S).card =
      (∑ i : Fin n, r i * (m + 1 - r i)) + (∑ j : Fin n, c j * (m + 1 - c j)) := by
    have heq_n : n = (1 + m) + 1 := by omega
    let e : ArrVertex n 2 ≃ ArrVertex ((1 + m) + 1) 2 :=
      { toFun := fun u => ⟨fun a => Fin.cast heq_n (u.val a),
          fun a b h => u.property (Fin.cast_injective heq_n h)⟩
        invFun := fun u => ⟨fun a => Fin.cast heq_n.symm (u.val a),
          fun a b h => u.property (Fin.cast_injective heq_n.symm h)⟩
        left_inv := fun u => by ext a; simp
        right_inv := fun u => by ext a; simp }
    let T := S.map e.toEmbedding
    have hTbdry : (edgeBdry S).card = (edgeBdry T).card := by
      refine Finset.card_bij (fun uv _ => (e uv.1, e uv.2)) ?_ ?_ ?_
      · intro uv huv
        simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at huv ⊢
        refine ⟨⟨Finset.mem_map_of_mem _ huv.1.1, fun h => huv.1.2 (by
          obtain ⟨x, hx, he⟩ := Finset.mem_map.mp h; exact e.injective he ▸ hx)⟩, ?_⟩
        unfold arr_adjacent at huv ⊢; convert huv.2 using 2; ext a; simp [e]
      · intro a _ b _ h
        exact Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2)
      · rintro ⟨u, v⟩ huv
        simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at huv
        refine ⟨(e.symm u, e.symm v), ?_, Prod.ext (e.apply_symm_apply u) (e.apply_symm_apply v)⟩
        simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        refine ⟨⟨by obtain ⟨x, hx, he⟩ := Finset.mem_map.mp huv.1.1; simpa [← he] using hx,
          fun h => huv.1.2 (Finset.mem_map.mpr ⟨e.symm v, h, e.apply_symm_apply v⟩)⟩, ?_⟩
        unfold arr_adjacent at huv ⊢; convert huv.2 using 2; ext a; simp [e]
    rw [hTbdry, card_edgeBdry_slice (n' := 1 + m) (k' := 1) T]
    congr 1
    · refine (Finset.sum_bij (fun (i : Fin n) _ => Fin.cast heq_n i) ?_ ?_ ?_ ?_).symm
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.cast_injective heq_n h
      · intro s _; exact ⟨Fin.cast heq_n.symm s, Finset.mem_univ _, by simp⟩
      · intro i _
        have hq : (sliceAt0 T (Fin.cast heq_n i)).card = r i := by
          refine Finset.card_bij (fun u _ => e.symm (liftSlice (Fin.cast heq_n i) u)) ?_ ?_ ?_
          · intro u hu
            have hmT : liftSlice (Fin.cast heq_n i) u ∈ T := (Finset.mem_filter.mp hu).2
            obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hmT
            refine Finset.mem_filter.mpr ⟨by simpa [← he] using hx, ?_⟩
            simp [e, liftSlice]
          · intro a _ b _ h; exact liftSlice_inj (Fin.cast heq_n i) (e.symm.injective h)
          · intro w hw
            let p := sliceEquiv (1 + m) 1 (e w)
            have hpw : liftSlice p.1 p.2 = e w := (sliceEquiv (1 + m) 1).symm_apply_apply (e w)
            have hp1 : p.1 = Fin.cast heq_n i := by
              have h0 := congrArg (fun z => z.val 0) hpw
              have hw0 : w.val 0 = i := (Finset.mem_filter.mp hw).2
              simpa [liftSlice, e, hw0] using h0
            refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [← hp1, hpw]; exact Finset.mem_map_of_mem _ (Finset.mem_filter.mp hw).1
            · rw [← hp1, hpw, e.symm_apply_apply]
        have hK : (edgeBdry (sliceAt0 T (Fin.cast heq_n i))).card =
            (sliceAt0 T (Fin.cast heq_n i)).card *
              (m + 1 - (sliceAt0 T (Fin.cast heq_n i)).card) := by
          have hall : edgeBdry (sliceAt0 T (Fin.cast heq_n i)) =
              sliceAt0 T (Fin.cast heq_n i) ×ˢ
                (Finset.univ \ sliceAt0 T (Fin.cast heq_n i)) := by
            ext ⟨u, v⟩
            simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
              Finset.mem_univ, true_and, and_iff_left_iff_imp]
            intro ⟨hu, hv⟩
            have hne : u.val 0 ≠ v.val 0 := fun h0 =>
              hv (by convert hu using 1; apply Subtype.ext; funext a; rw [Fin.eq_zero a]; exact h0.symm)
            exact adj_of_single_diff 0 hne fun a ha => absurd (Fin.eq_zero a) ha
          rw [hall, Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, card_arrVertex]
          simp [Nat.add_comm]
        rw [hK, hq]
    · refine (Finset.sum_bij (fun (j : Fin n) _ =>
          (⟨fun _ => Fin.cast heq_n j, fun a b _ => Subsingleton.elim a b⟩ :
            ArrVertex ((1 + m) + 1) 1)) ?_ ?_ ?_ ?_).symm
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h
        exact Fin.cast_injective heq_n (congrArg (fun x : ArrVertex ((1 + m) + 1) 1 => x.val 0) h)
      · intro p _
        exact ⟨Fin.cast heq_n.symm (p.val 0), Finset.mem_univ _,
          Subtype.ext (funext fun a => by rw [Fin.eq_zero a]; simp)⟩
      · intro j _
        have hfib : (tailFiber T ⟨fun _ => Fin.cast heq_n j,
            fun a b _ => Subsingleton.elim a b⟩).card = c j := by
          refine Finset.card_bij (fun u _ => e.symm u) ?_ ?_ ?_
          · intro u hu
            obtain ⟨huT, htail⟩ := Finset.mem_filter.mp hu
            obtain ⟨x, hx, he⟩ := Finset.mem_map.mp huT
            have hu1 : u.val 1 = Fin.cast heq_n j := congrArg (fun z => z.val 0) htail
            refine Finset.mem_filter.mpr ⟨by simpa [← he] using hx, ?_⟩
            simpa [e, hu1]
          · intro a _ b _ h; exact e.symm.injective h
          · intro w hw
            refine ⟨e w, Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ (Finset.mem_filter.mp hw).1,
              ?_⟩, e.symm_apply_apply w⟩
            apply Subtype.ext; funext a; rw [Fin.eq_zero a]
            simpa [tailWord, e] using congrArg (Fin.cast heq_n) (Finset.mem_filter.mp hw).2
        rw [hfib, show 1 + m + 1 - 1 = m + 1 by omega]
  -- Partial lines (size in `[1, m]`) contribute at least `m` each.
  let PR := (Finset.univ : Finset (Fin n)).filter fun i => 1 ≤ r i ∧ r i ≤ m
  let PC := (Finset.univ : Finset (Fin n)).filter fun j => 1 ≤ c j ∧ c j ≤ m
  have hline : ∀ x, 1 ≤ x → x ≤ m → m ≤ x * (m + 1 - x) := fun x h1 h2 => by
    zify [show x ≤ m + 1 by omega] at *
    nlinarith
  have hPR_le : PR.card * m ≤ ∑ i : Fin n, r i * (m + 1 - r i) := by
    calc PR.card * m = ∑ _i ∈ PR, m := by simp
      _ ≤ ∑ i ∈ PR, r i * (m + 1 - r i) := Finset.sum_le_sum fun i hi =>
          hline (r i) (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
      _ ≤ ∑ i : Fin n, r i * (m + 1 - r i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  have hPC_le : PC.card * m ≤ ∑ j : Fin n, c j * (m + 1 - c j) := by
    calc PC.card * m = ∑ _j ∈ PC, m := by simp
      _ ≤ ∑ j ∈ PC, c j * (m + 1 - c j) := Finset.sum_le_sum fun j hj =>
          hline (c j) (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2
      _ ≤ ∑ j : Fin n, c j * (m + 1 - c j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  have hpartial : (PR.card + PC.card) * m ≤ (edgeBdry S).card := by
    rw [hbdry, add_mul]
    exact Nat.add_le_add hPR_le hPC_le
  -- Full rows `A` and full columns `B`.
  let A := (Finset.univ : Finset (Fin n)).filter fun i => r i = m + 1
  let B := (Finset.univ : Finset (Fin n)).filter fun j => c j = m + 1
  have hfull_row_mem : ∀ i ∈ A, ∀ u : ArrVertex n 2, u.val 0 = i → u ∈ S := by
    intro i hi u hu0
    have hfull : S.filter (fun w => w.val 0 = i) =
        (Finset.univ : Finset (ArrVertex n 2)).filter fun w => w.val 0 = i := by
      refine Finset.eq_of_subset_of_card_le
        (Finset.filter_subset_filter _ (Finset.subset_univ _)) ?_
      rw [card_coord0_fiber_two m i]
      exact (Finset.mem_filter.mp hi).2.ge
    have hmem : u ∈ (Finset.univ : Finset (ArrVertex n 2)).filter fun w => w.val 0 = i := by
      simp [hu0]
    rw [← hfull] at hmem
    exact (Finset.mem_filter.mp hmem).1
  have hfull_col_mem : ∀ j ∈ B, ∀ u : ArrVertex n 2, u.val 1 = j → u ∈ S := by
    intro j hj u hu1
    have hfull : S.filter (fun w => w.val 1 = j) =
        (Finset.univ : Finset (ArrVertex n 2)).filter fun w => w.val 1 = j := by
      refine Finset.eq_of_subset_of_card_le
        (Finset.filter_subset_filter _ (Finset.subset_univ _)) ?_
      rw [card_coord1_fiber_two m j]
      exact (Finset.mem_filter.mp hj).2.ge
    have hmem : u ∈ (Finset.univ : Finset (ArrVertex n 2)).filter fun w => w.val 1 = j := by
      simp [hu1]
    rw [← hfull] at hmem
    exact (Finset.mem_filter.mp hmem).1
  have hrow_pos_of_col : ∀ i j : Fin n, j ∈ B → i ≠ j → 1 ≤ r i := by
    intro i j hj hij
    let u : ArrVertex n 2 := ⟨Fin.cons i (fun _ => j), by
      intro a b h
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
      · rfl
      · exact absurd h hij
      · exact absurd h.symm hij
      · exact congrArg Fin.succ (Subsingleton.elim a' b')⟩
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hfull_col_mem j hj u rfl, rfl⟩⟩
  have hcol_pos_of_row : ∀ i j : Fin n, i ∈ A → j ≠ i → 1 ≤ c j := by
    intro i j hi hji
    let u : ArrVertex n 2 := ⟨Fin.cons i (fun _ => j), by
      intro a b h
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
      · rfl
      · exact absurd h.symm hji
      · exact absurd h hji
      · exact congrArg Fin.succ (Subsingleton.elim a' b')⟩
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hfull_row_mem i hi u rfl, rfl⟩⟩
  -- Case split on `(A.card, B.card)`.
  by_cases hA0 : A.card = 0
  · by_cases hB0 : B.card = 0
    · -- Case 1: `a = 0, b = 0`.
      by_cases hbig : m + 1 ≤ PR.card + PC.card
      · exact (Nat.mul_le_mul_right m hbig).trans hpartial
      · have hPR_all : ∀ u ∈ S, u.val 0 ∈ PR := fun u hu => by
          have hpos : 1 ≤ r (u.val 0) :=
            Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
          have hlt : r (u.val 0) ≤ m := by
            have hle := hr_le (u.val 0)
            have hne : u.val 0 ∉ A := by rw [Finset.card_eq_zero.mp hA0]; simp
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hne
            omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hlt⟩
        have hPC_all : ∀ u ∈ S, u.val 1 ∈ PC := fun u hu => by
          have hpos : 1 ≤ c (u.val 1) :=
            Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
          have hlt : c (u.val 1) ≤ m := by
            have hle := hc_le (u.val 1)
            have hne : u.val 1 ∉ B := by rw [Finset.card_eq_zero.mp hB0]; simp
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hne
            omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hlt⟩
        have hr_bound : ∀ i : Fin n, r i ≤ PC.card := fun i => by
          refine Finset.card_le_card_of_injOn (fun u : ArrVertex n 2 => u.val 1) ?_ ?_
          · intro u hu; exact hPC_all u (Finset.mem_filter.mp hu).1
          · intro u₁ hu₁ u₂ hu₂ h1
            apply Subtype.ext; funext a
            refine Fin.cases ((Finset.mem_filter.mp hu₁).2.trans (Finset.mem_filter.mp hu₂).2.symm)
              (fun a' => by rw [Fin.eq_zero a']; exact h1) a
        have hc_bound : ∀ j : Fin n, c j ≤ PR.card := fun j => by
          refine Finset.card_le_card_of_injOn (fun u : ArrVertex n 2 => u.val 0) ?_ ?_
          · intro u hu; exact hPR_all u (Finset.mem_filter.mp hu).1
          · intro u₁ hu₁ u₂ hu₂ h0
            apply Subtype.ext; funext a
            refine Fin.cases h0 (fun a' => by
              rw [Fin.eq_zero a']
              exact (Finset.mem_filter.mp hu₁).2.trans (Finset.mem_filter.mp hu₂).2.symm) a
        have hsum_r : ∑ i : Fin n, r i = S.card := by
          simpa [r] using (Finset.sum_card_fiberwise_eq_card_filter S Finset.univ (fun u => u.val 0))
        have hsum_c : ∑ j : Fin n, c j = S.card := by
          simpa [c] using (Finset.sum_card_fiberwise_eq_card_filter S Finset.univ (fun u => u.val 1))
        have hbd1 : S.card * (m + 1 - PC.card) ≤ ∑ i : Fin n, r i * (m + 1 - r i) := by
          rw [← hsum_r, Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ =>
            Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (hr_bound i) _)
        have hbd2 : S.card * (m + 1 - PR.card) ≤ ∑ j : Fin n, c j * (m + 1 - c j) := by
          rw [← hsum_c, Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ =>
            Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (hc_bound j) _)
        rw [hbdry]
        have hsmall : PR.card + PC.card ≤ m := by omega
        have hstep : (m + 1) * m ≤ S.card * (m + 1 - PC.card) + S.card * (m + 1 - PR.card) := by
          have : m + 2 ≤ (m + 1 - PC.card) + (m + 1 - PR.card) := by omega
          nlinarith
        omega
    · -- Case 2b: `a = 0, b ≥ 1`.
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hB0)
      have hsub : Finset.univ.erase j₀ ⊆ PR := by
        intro i hi
        have hij : i ≠ j₀ := (Finset.mem_erase.mp hi).1
        have hlt : r i ≤ m := by
          have hle := hr_le i
          have hne : i ∉ A := by rw [Finset.card_eq_zero.mp hA0]; simp
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hne
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow_pos_of_col i j₀ hj₀ hij, hlt⟩
      have hcard : m + 1 ≤ PR.card := by
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin] at this
        omega
      exact (Nat.mul_le_mul_right m (by omega : m + 1 ≤ PR.card + PC.card)).trans hpartial
  · by_cases hB0 : B.card = 0
    · -- Case 2a: `a ≥ 1, b = 0`.
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hA0)
      have hsub : Finset.univ.erase i₀ ⊆ PC := by
        intro j hj
        have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        have hlt : c j ≤ m := by
          have hle := hc_le j
          have hne : j ∉ B := by rw [Finset.card_eq_zero.mp hB0]; simp
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hne
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_pos_of_row i₀ j hi₀ hji, hlt⟩
      have hcard : m + 1 ≤ PC.card := by
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at this
        omega
      exact (Nat.mul_le_mul_right m (by omega : m + 1 ≤ PR.card + PC.card)).trans hpartial
    · by_cases hA1 : A.card = 1
      · by_cases hB1 : B.card = 1
        · -- Case 3: `a = 1, b = 1`.
          obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hA1
          obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hB1
          have hi₀ : i₀ ∈ A := by rw [hi₀_eq]; simp
          have hj₀ : j₀ ∈ B := by rw [hj₀_eq]; simp
          by_cases heq : i₀ = j₀
          · subst heq
            have hsub : Finset.univ.erase i₀ ⊆ PR := by
              intro i hi
              have hii : i ≠ i₀ := (Finset.mem_erase.mp hi).1
              have hlt : r i ≤ m := by
                have hle := hr_le i
                have hne : i ∉ A := by rw [hi₀_eq]; simp [hii]
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hne
                omega
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow_pos_of_col i i₀ hj₀ hii, hlt⟩
            have hcard : m + 1 ≤ PR.card := by
              have := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at this
              omega
            exact (Nat.mul_le_mul_right m (by omega : m + 1 ≤ PR.card + PC.card)).trans hpartial
          · have hsubR : (Finset.univ.erase i₀).erase j₀ ⊆ PR := by
              intro i hi
              have hij : i ≠ j₀ := (Finset.mem_erase.mp hi).1
              have hii : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              have hlt : r i ≤ m := by
                have hle := hr_le i
                have hne : i ∉ A := by rw [hi₀_eq]; simp [hii]
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hne
                omega
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow_pos_of_col i j₀ hj₀ hij, hlt⟩
            have hsubC : (Finset.univ.erase j₀).erase i₀ ⊆ PC := by
              intro j hj
              have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
              have hjj : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              have hlt : c j ≤ m := by
                have hle := hc_le j
                have hne : j ∉ B := by rw [hj₀_eq]; simp [hjj]
                simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hne
                omega
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_pos_of_row i₀ j hi₀ hji, hlt⟩
            have hcR : m ≤ PR.card := by
              have := Finset.card_le_card hsubR
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
              omega
            have hcC : m ≤ PC.card := by
              have := Finset.card_le_card hsubC
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨heq, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
              omega
            exact (Nat.mul_le_mul_right m (by omega : m + 1 ≤ PR.card + PC.card)).trans hpartial
        · -- Case 4b: `a = 1, b ≥ 2`.
          obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hA1
          obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
          have hsub : Finset.univ.erase i₀ ⊆ PR := by
            intro i hi
            have hii : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            have hlt : r i ≤ m := by
              have hle := hr_le i
              have hne : i ∉ A := by rw [hi₀_eq]; simp [hii]
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hne
              omega
            have hpos : 1 ≤ r i := by
              by_cases h1 : i = j₁
              · exact hrow_pos_of_col i j₂ hj₂ (h1 ▸ hj12)
              · exact hrow_pos_of_col i j₁ hj₁ h1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hlt⟩
          have hcard : m + 1 ≤ PR.card := by
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
            omega
          exact (Nat.mul_le_mul_right m (by omega : m + 1 ≤ PR.card + PC.card)).trans hpartial
      · by_cases hB1 : B.card = 1
        · -- Case 4a: `a ≥ 2, b = 1`.
          obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hB1
          obtain ⟨i₁, hi₁, i₂, hi₂, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
          have hsub : Finset.univ.erase j₀ ⊆ PC := by
            intro j hj
            have hjj : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            have hlt : c j ≤ m := by
              have hle := hc_le j
              have hne : j ∉ B := by rw [hj₀_eq]; simp [hjj]
              simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hne
              omega
            have hpos : 1 ≤ c j := by
              by_cases h1 : j = i₁
              · exact hcol_pos_of_row i₂ j hi₂ (h1 ▸ hi12.symm)
              · exact hcol_pos_of_row i₁ j hi₁ h1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hlt⟩
          have hcard : m + 1 ≤ PC.card := by
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
            omega
          exact (Nat.mul_le_mul_right m (by omega : m + 1 ≤ PR.card + PC.card)).trans hpartial
        · -- Case 5: `a ≥ 2, b ≥ 2`.
          obtain ⟨i₁, hi₁, i₂, hi₂, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
          obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
          have hsubR : Finset.univ \ A ⊆ PR := by
            intro i hi
            have hiA : i ∉ A := (Finset.mem_sdiff.mp hi).2
            have hlt : r i ≤ m := by
              have hle := hr_le i
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hiA
              omega
            have hpos : 1 ≤ r i := by
              by_cases h1 : i = j₁
              · exact hrow_pos_of_col i j₂ hj₂ (h1 ▸ hj12)
              · exact hrow_pos_of_col i j₁ hj₁ h1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hlt⟩
          have hsubC : Finset.univ \ B ⊆ PC := by
            intro j hj
            have hjB : j ∉ B := (Finset.mem_sdiff.mp hj).2
            have hlt : c j ≤ m := by
              have hle := hc_le j
              simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hjB
              omega
            have hpos : 1 ≤ c j := by
              by_cases h1 : j = i₁
              · exact hcol_pos_of_row i₂ j hi₂ (h1 ▸ hi12.symm)
              · exact hcol_pos_of_row i₁ j hi₁ h1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hlt⟩
          have hcomp_le : (Finset.univ \ S).card ≤
              (Finset.univ \ A).card * (Finset.univ \ B).card := by
            rw [← Finset.card_product]
            refine Finset.card_le_card_of_injOn (fun u : ArrVertex n 2 => (u.val 0, u.val 1)) ?_ ?_
            · intro u hu
              have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
              refine Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hi =>
                huS (hfull_row_mem _ hi u rfl)⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hj =>
                huS (hfull_col_mem _ hj u rfl)⟩⟩
            · intro u₁ _ u₂ _ h
              obtain ⟨h0, h1⟩ := Prod.mk.inj h
              apply Subtype.ext; funext a
              refine Fin.cases h0 (fun a' => by rw [Fin.eq_zero a']; exact h1) a
          have hcomp_ge : n * (n - 1) ≤ 2 * (Finset.univ \ S).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV]
            omega
          have hprod_ge : n * (n - 1) ≤ 2 * (PR.card * PC.card) := by
            have := Nat.mul_le_mul (Finset.card_le_card hsubR) (Finset.card_le_card hsubC)
            omega
          have hsum_ge : m + 1 ≤ PR.card + PC.card := by
            by_contra hlt
            have hle : PR.card + PC.card ≤ m := by omega
            have ham : 4 * (PR.card * PC.card) ≤ (PR.card + PC.card) ^ 2 := by nlinarith
            nlinarith
          exact (Nat.mul_le_mul_right m hsum_ge).trans hpartial

end BaseCaseTwo

section InductiveStep

/-- Distinguished-slice cross bound:
`m * |Q_{s₀}| ≤ |crossSliceBdry S| + ∑_{s ≠ s₀} |Q_s|`. -/
private lemma distinguished_slice_cross {n' k' : ℕ} (hkn : k' ≤ n')
    (S : Finset (ArrVertex (n' + 1) (k' + 1))) (s₀ : Fin (n' + 1)) :
    (n' - k') * (sliceAt0 S s₀).card ≤
      (crossSliceBdry S).card +
      ∑ s ∈ Finset.univ.erase s₀, (sliceAt0 S s).card := by
  classical
  rw [card_edgeBdry_cross]
  set m := n' - k'
  let P₀ : Finset (ArrVertex (n' + 1) k') := (sliceAt0 S s₀).image fun u => tailWord (liftSlice s₀ u)
  have hP0_card : P₀.card = (sliceAt0 S s₀).card := by
    refine Finset.card_image_of_injective _ fun u v h => ?_
    apply liftSlice_inj s₀
    apply Subtype.ext
    funext r
    refine Fin.cases rfl (fun r' => congrArg (fun x => x.val r') h) r
  have hc_pos : ∀ p ∈ P₀, 1 ≤ (tailFiber S p).card := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.card_pos.mpr ⟨liftSlice s₀ u, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hu).2, rfl⟩⟩
  have hc_le : ∀ p : ArrVertex (n' + 1) k', (tailFiber S p).card ≤ m + 1 := by
    intro p
    have hsub : tailFiber S p ⊆ tailFiber Finset.univ p :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hcard := (Finset.card_le_card hsub).trans_eq (card_tailFiber_univ p)
    omega
  have hid : ∀ p ∈ P₀,
      m ≤ (tailFiber S p).card * (m + 1 - (tailFiber S p).card) + ((tailFiber S p).card - 1) := by
    intro p hp
    have h1 := hc_pos p hp
    have h2 := hc_le p
    zify [h1, h2]
    nlinarith
  have hsumP0 : m * P₀.card ≤
      (∑ p ∈ P₀, (tailFiber S p).card * (m + 1 - (tailFiber S p).card)) +
      (∑ p ∈ P₀, ((tailFiber S p).card - 1)) := by
    rw [← Finset.sum_add_distrib]
    calc m * P₀.card = ∑ _p ∈ P₀, m := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hid
  have hcross_ge :
      ∑ p ∈ P₀, (tailFiber S p).card * (m + 1 - (tailFiber S p).card) ≤
      ∑ p : ArrVertex (n' + 1) k',
        (tailFiber S p).card * (n' + 1 - k' - (tailFiber S p).card) := by
    have hm1 : m + 1 = n' + 1 - k' := by omega
    rw [hm1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  have hrest_ge :
      (∑ p ∈ P₀, ((tailFiber S p).card - 1)) ≤
      ∑ s ∈ Finset.univ.erase s₀, (sliceAt0 S s).card := by
    have hcard_other :
        (∑ p ∈ P₀, ((tailFiber S p).card - 1)) =
        (S.filter fun w => tailWord w ∈ P₀ ∧ w.val 0 ≠ s₀).card := by
      have heq : ∀ p ∈ P₀, (tailFiber S p).card - 1 =
          ((tailFiber S p).filter fun w => w.val 0 ≠ s₀).card := by
        intro p hp
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
        have hmem : liftSlice s₀ u ∈ tailFiber S (tailWord (liftSlice s₀ u)) :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩
        have hfil : (tailFiber S (tailWord (liftSlice s₀ u))).filter (fun w => w.val 0 ≠ s₀) =
            (tailFiber S (tailWord (liftSlice s₀ u))).erase (liftSlice s₀ u) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_erase, tailFiber]
          constructor
          · rintro ⟨⟨hwS, hwt⟩, h0⟩
            refine ⟨fun heq => h0 (by rw [heq]; rfl), hwS, hwt⟩
          · rintro ⟨hne, hwS, hwt⟩
            refine ⟨⟨hwS, hwt⟩, fun h0 => hne ?_⟩
            apply Subtype.ext; funext r
            refine Fin.cases h0 (fun r' => congrArg (fun x => x.val r') hwt) r
        rw [hfil, Finset.card_erase_of_mem hmem]
      rw [Finset.sum_congr rfl heq, ← Finset.card_biUnion]
      · congr 1
        ext w
        simp [tailFiber, and_assoc, and_left_comm, and_comm]
      · intro p₁ _ p₂ _ hne
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).2)
    rw [hcard_other]
    have hsum_all := card_sliceAt0_sum S
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)] at hsum_all
    have hsub : (S.filter fun w => tailWord w ∈ P₀ ∧ w.val 0 ≠ s₀) ⊆
        S.filter fun w => w.val 0 ≠ s₀ :=
      Finset.filter_subset_filter _ (Finset.subset_refl _)
    have hnot0 : (S.filter fun w => w.val 0 ≠ s₀).card =
        ∑ s ∈ Finset.univ.erase s₀, (sliceAt0 S s).card := by
      have h0 : (S.filter fun w => w.val 0 = s₀).card = (sliceAt0 S s₀).card := by
        refine (Finset.card_bij (fun u _ => liftSlice s₀ u) ?_ ?_ ?_).symm
        · intro u hu; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩
        · intro a _ b _ h; exact liftSlice_inj s₀ h
        · intro w hw
          let p := sliceEquiv n' k' w
          have hpw := (sliceEquiv n' k').symm_apply_apply w
          have hp1 : p.1 = s₀ := (congrArg (fun z => z.val 0) hpw).trans (Finset.mem_filter.mp hw).2
          exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [← hp1, hpw]; exact (Finset.mem_filter.mp hw).1⟩, by rw [← hp1]; exact hpw⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun w => w.val 0 = s₀)
      omega
    exact (Finset.card_le_card hsub).trans_eq hnot0
  rw [hP0_card] at hsumP0
  omega

/-- Cross-edges from slice `s₀` to slice `s₁` (`s₀ ≠ s₁`). -/
noncomputable def crossPair {n' k' : ℕ} (S : Finset (ArrVertex (n' + 1) (k' + 1)))
    (s₀ s₁ : Fin (n' + 1)) : Finset (ArrVertex (n' + 1) (k' + 1) × ArrVertex (n' + 1) (k' + 1)) := by
  classical
  exact (edgeBdry S).filter fun uv => uv.1.val 0 = s₀ ∧ uv.2.val 0 = s₁

/-- Matching lower bound between a heavy slice `s₀` and a light slice `s₁`:
`(n' - 1)_{k'} ≤ |crossPair S s₀ s₁| + (|V'| - |Q_{s₀}|) + |Q_{s₁}|`. -/
private lemma crossPair_matching_ge {n' k' : ℕ} (hn' : 1 ≤ n')
    (S : Finset (ArrVertex (n' + 1) (k' + 1))) {s₀ s₁ : Fin (n' + 1)} (hs : s₀ ≠ s₁) :
    (n' - 1).descFactorial k' ≤
      (crossPair S s₀ s₁).card +
      (Fintype.card (ArrVertex n' k') - (sliceAt0 S s₀).card) +
      (sliceAt0 S s₁).card := by
  classical
  let Avoid := (Finset.univ : Finset (ArrVertex (n' + 1) k')).filter fun p =>
    (∀ r, p.val r ≠ s₀) ∧ (∀ r, p.val r ≠ s₁)
  have hAvoid_card : Avoid.card = (n' - 1).descFactorial k' := by
    rw [← card_arrVertex (n' - 1) k']
    obtain ⟨n'', rfl⟩ : ∃ n'', n' = n'' + 1 := ⟨n' - 1, by omega⟩
    let s₁' : Fin (n'' + 1) := Classical.choose (Fin.exists_succAbove_eq hs.symm)
    have hs₁' : s₀.succAbove s₁' = s₁ := Classical.choose_spec (Fin.exists_succAbove_eq hs.symm)
    let emb : Fin n'' ↪ Fin (n'' + 2) :=
      ⟨fun x => s₀.succAbove (s₁'.succAbove x),
        fun a b h => Fin.succAbove_right_injective (Fin.succAbove_right_injective h)⟩
    refine (Finset.card_bij (fun (q : ArrVertex n'' k') _ =>
      (⟨fun r => emb (q.val r), fun a b h => q.property (emb.injective h)⟩ :
        ArrVertex (n'' + 2) k')) ?_ ?_ ?_).symm
    · intro q _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => Fin.succAbove_ne s₀ _,
        fun r h => Fin.succAbove_ne s₁' (q.val r)
          (Fin.succAbove_right_injective (h.trans hs₁'.symm))⟩
    · intro a _ b _ h
      apply Subtype.ext; funext r
      exact emb.injective (congrArg (fun z => z.val r) h)
    · intro p hp
      obtain ⟨hp0, hp1⟩ := (Finset.mem_filter.mp hp).2
      have hmid : ∀ r, ∃ y : Fin (n'' + 1), s₀.succAbove y = p.val r ∧ y ≠ s₁' := fun r => by
        obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq (hp0 r)
        exact ⟨y, hy, fun heq => hp1 r (by rw [← hy, heq, hs₁'])⟩
      let qf : Fin k' → Fin n'' := fun r =>
        Classical.choose (Fin.exists_succAbove_eq (Classical.choose_spec (hmid r)).2)
      have hqf : ∀ r, emb (qf r) = p.val r := fun r => by
        dsimp only [emb, Function.Embedding.coeFn_mk]
        rw [Classical.choose_spec (Fin.exists_succAbove_eq (Classical.choose_spec (hmid r)).2)]
        exact (Classical.choose_spec (hmid r)).1
      refine ⟨⟨qf, fun a b h => p.property (by rw [← hqf a, ← hqf b, h])⟩, Finset.mem_univ _, ?_⟩
      apply Subtype.ext; funext r; exact hqf r
  let mk0 : (p : ArrVertex (n' + 1) k') → (∀ r, p.val r ≠ s₀) → ArrVertex (n' + 1) (k' + 1) :=
    fun p hp => ⟨Fin.cons s₀ p.val, by
      intro a b h
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
      · rfl
      · exact absurd h.symm (hp b')
      · exact absurd h (hp a')
      · exact congrArg Fin.succ (p.property (by simpa using h))⟩
  let mk1 : (p : ArrVertex (n' + 1) k') → (∀ r, p.val r ≠ s₁) → ArrVertex (n' + 1) (k' + 1) :=
    fun p hp => ⟨Fin.cons s₁ p.val, by
      intro a b h
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
      · rfl
      · exact absurd h.symm (hp b')
      · exact absurd h (hp a')
      · exact congrArg Fin.succ (p.property (by simpa using h))⟩
  let A_hit := Avoid.filter fun p => ∃ h0 : ∀ r, p.val r ≠ s₀, ∃ h1 : ∀ r, p.val r ≠ s₁,
    mk0 p h0 ∈ S ∧ mk1 p h1 ∉ S
  let A_miss0 := Avoid.filter fun p => ∃ h0 : ∀ r, p.val r ≠ s₀, mk0 p h0 ∉ S
  let A_in1 := Avoid.filter fun p => ∃ h1 : ∀ r, p.val r ≠ s₁, mk1 p h1 ∈ S
  have hcov : Avoid ⊆ A_hit ∪ A_miss0 ∪ A_in1 := by
    intro p hp
    obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hp).2
    by_cases hm0 : mk0 p h0 ∈ S
    · by_cases hm1 : mk1 p h1 ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1, hm1⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h0, h1, hm0, hm1⟩))
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h0, hm0⟩))
  have h1 : A_hit.card ≤ (crossPair S s₀ s₁).card := by
    rw [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn
      (fun x : {p // p ∈ A_hit} =>
        let h := (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2
        (mk0 x.1 h.1, mk1 x.1 h.2)) ?_ ?_
    · rintro ⟨p, hp⟩ _
      obtain ⟨hpA, h0, h1, hm0, hm1⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨?_, rfl, rfl⟩
      simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      refine ⟨⟨hm0, hm1⟩, adj_of_single_diff 0 hs fun r hr => ?_⟩
      obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hr; rfl
    · rintro ⟨p, hp⟩ _ ⟨q, hq⟩ _ heq
      apply Subtype.ext; apply Subtype.ext; funext r
      exact congrArg (fun w : ArrVertex (n' + 1) (k' + 1) => w.val r.succ) (Prod.mk.inj heq).1
  have h2 : A_miss0.card ≤ Fintype.card (ArrVertex n' k') - (sliceAt0 S s₀).card := by
    rw [← Finset.card_attach, ← Finset.card_univ,
      ← Finset.card_sdiff_of_subset (Finset.subset_univ (sliceAt0 S s₀))]
    refine Finset.card_le_card_of_injOn
      (fun x : {p // p ∈ A_miss0} =>
        let h0 := (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2.1
        (sliceEquiv n' k' (mk0 x.1 h0)).2) ?_ ?_
    · rintro ⟨p, hp⟩ _
      obtain ⟨hpA, h0, hm0⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => hm0 ?_⟩
      have hpw := (sliceEquiv n' k').symm_apply_apply (mk0 p h0)
      have hp1 : (sliceEquiv n' k' (mk0 p h0)).1 = s₀ := congrArg (fun z => z.val 0) hpw
      rw [← hpw, hp1]
      exact (Finset.mem_filter.mp hmem).2
    · rintro ⟨p, hp⟩ _ ⟨q, hq⟩ _ heq
      have h0p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
      have h0q := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
      have hp1 : (sliceEquiv n' k' (mk0 p h0p)).1 = s₀ :=
        congrArg (fun z => z.val 0) ((sliceEquiv n' k').symm_apply_apply (mk0 p h0p))
      have hq1 : (sliceEquiv n' k' (mk0 q h0q)).1 = s₀ :=
        congrArg (fun z => z.val 0) ((sliceEquiv n' k').symm_apply_apply (mk0 q h0q))
      have hmk := (sliceEquiv n' k').injective (Prod.ext (hp1.trans hq1.symm) heq)
      apply Subtype.ext; apply Subtype.ext; funext r
      exact congrArg (fun w : ArrVertex (n' + 1) (k' + 1) => w.val r.succ) hmk
  have h3 : A_in1.card ≤ (sliceAt0 S s₁).card := by
    rw [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn
      (fun x : {p // p ∈ A_in1} =>
        let h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2.2
        (sliceEquiv n' k' (mk1 x.1 h1)).2) ?_ ?_
    · rintro ⟨p, hp⟩ _
      obtain ⟨hpA, h1, hm1⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hpw := (sliceEquiv n' k').symm_apply_apply (mk1 p h1)
      have hp1 : (sliceEquiv n' k' (mk1 p h1)).1 = s₁ := congrArg (fun z => z.val 0) hpw
      rw [← hp1, hpw]
      exact hm1
    · rintro ⟨p, hp⟩ _ ⟨q, hq⟩ _ heq
      have h1p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
      have h1q := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2
      have hp1 : (sliceEquiv n' k' (mk1 p h1p)).1 = s₁ :=
        congrArg (fun z => z.val 0) ((sliceEquiv n' k').symm_apply_apply (mk1 p h1p))
      have hq1 : (sliceEquiv n' k' (mk1 q h1q)).1 = s₁ :=
        congrArg (fun z => z.val 0) ((sliceEquiv n' k').symm_apply_apply (mk1 q h1q))
      have hmk := (sliceEquiv n' k').injective (Prod.ext (hp1.trans hq1.symm) heq)
      apply Subtype.ext; apply Subtype.ext; funext r
      exact congrArg (fun w : ArrVertex (n' + 1) (k' + 1) => w.val r.succ) hmk
  have htot := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [hAvoid_card] at htot
  omega

/-- Main inductive lower bound for `m + 1 ≤ |S| ≤ |V| / 2`, `k ≥ 2`, `m ≥ 1`. -/
theorem edgeBdry_ge_half (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (S : Finset (ArrVertex (k + m) k))
    (hlo : m + 1 ≤ S.card) (hhalf : 2 * S.card ≤ Fintype.card (ArrVertex (k + m) k)) :
    (m + 1) * ((k - 1) * m) ≤ (edgeBdry S).card := by
  classical
  induction k with
  | zero => omega
  | succ k' ih =>
    by_cases hk2 : k' = 1
    · subst hk2
      simpa using edgeBdry_two_ge m hm S hlo hhalf
    · have hk' : 2 ≤ k' := by omega
      have hk3 : 3 ≤ k' + 1 := by omega
      set n' := k' + m
      have hne_eq : k' + 1 + m = n' + 1 := by omega
      let eV : ArrVertex (k' + 1 + m) (k' + 1) ≃ ArrVertex (n' + 1) (k' + 1) :=
        { toFun := fun u => ⟨fun r => Fin.cast hne_eq (u.val r),
            fun a b h => u.property (Fin.cast_injective hne_eq h)⟩
          invFun := fun u => ⟨fun r => Fin.cast hne_eq.symm (u.val r),
            fun a b h => u.property (Fin.cast_injective hne_eq.symm h)⟩
          left_inv := fun u => by ext r; simp
          right_inv := fun u => by ext r; simp }
      let T : Finset (ArrVertex (n' + 1) (k' + 1)) := S.map eV.toEmbedding
      have hTcard : T.card = S.card := Finset.card_map _
      have hTbdry : (edgeBdry T).card = (edgeBdry S).card := by
        refine (Finset.card_bij (fun uv _ => (eV uv.1, eV uv.2)) ?_ ?_ ?_).symm
        · intro uv huv
          simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_univ, true_and] at huv ⊢
          refine ⟨⟨Finset.mem_map_of_mem _ huv.1.1, fun h => huv.1.2 (by
            obtain ⟨x, hx, he⟩ := Finset.mem_map.mp h; exact eV.injective he ▸ hx)⟩, ?_⟩
          unfold arr_adjacent at huv ⊢
          convert huv.2 using 2; ext r; simp [eV]
        · intro a _ b _ h
          exact Prod.ext (eV.injective (Prod.mk.inj h).1) (eV.injective (Prod.mk.inj h).2)
        · rintro ⟨u, v⟩ huv
          simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_univ, true_and] at huv
          refine ⟨(eV.symm u, eV.symm v), ?_,
            Prod.ext (eV.apply_symm_apply u) (eV.apply_symm_apply v)⟩
          simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_univ, true_and]
          refine ⟨⟨by obtain ⟨x, hx, he⟩ := Finset.mem_map.mp huv.1.1; simpa [← he] using hx,
            fun h => huv.1.2 (Finset.mem_map.mpr ⟨eV.symm v, h, eV.apply_symm_apply v⟩)⟩, ?_⟩
          unfold arr_adjacent at huv ⊢
          convert huv.2 using 2; ext r; simp [eV]
      rw [← hTbdry]
      -- Shortcut 1: if `|T| ≤ k' * m`, the simple-graph bound finishes immediately.
      by_cases hmid : T.card ≤ k' * m
      · have := edgeBdry_ge_mid_simple (n := n' + 1) (k := k' + 1) (by omega) T
          (by rw [show n' + 1 - (k' + 1) = m by omega]; omega)
          (by rw [show n' + 1 - (k' + 1) = m by omega]; simpa using hmid)
        simpa [show n' + 1 - (k' + 1) = m by omega] using this
      have hT_gt_2m : 2 * m < T.card := by nlinarith
      let N' := Fintype.card (ArrVertex n' k')
      have hN' : N' = n'.descFactorial k' := card_arrVertex n' k'
      have hN'_ge_pair : n' * (n' - 1) ≤ N' := by
        rw [hN']; exact descFactorial_ge_top_two n' k' hk' (by omega)
      have hN'_ge_m : (m + k') * (m + 1) ≤ N' := by
        rw [hN', show n' = m + k' by omega]; exact descFactorial_ge_pair m k' hk'
      let q : Fin (n' + 1) → ℕ := fun s => (sliceAt0 T s).card
      let H := (Finset.univ : Finset (Fin (n' + 1))).filter fun s => N' ≤ q s + m
      let L := (Finset.univ : Finset (Fin (n' + 1))).filter fun s => q s ≤ m
      let M := (Finset.univ : Finset (Fin (n' + 1))).filter fun s => m + 1 ≤ q s ∧ q s + m < N'
      have hHLM_disj1 : Disjoint H M := by
        rw [Finset.disjoint_left]; intro s h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.2; omega
      have hHLM_disj2 : Disjoint H L := by
        rw [Finset.disjoint_left]; intro s h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
        have : 2 * m < N' := by nlinarith
        omega
      have hHLM_disj3 : Disjoint M L := by
        rw [Finset.disjoint_left]; intro s h1 h2
        have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
      have hHLM_sum : H.card + M.card + L.card = n' + 1 := by
        have hunion : H ∪ M ∪ L = Finset.univ := by
          ext s
          simp only [Finset.mem_union, H, M, L, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          omega
        rw [← Finset.card_union_of_disjoint hHLM_disj1,
          ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hHLM_disj2, hHLM_disj3⟩),
          hunion, Finset.card_univ, Fintype.card_fin]
      -- Per-slice lower bounds from IH and `edgeBdry_ge_simple`.
      have hslice_mid : ∀ s ∈ M, (m + 1) * ((k' - 1) * m) ≤ (edgeBdry (sliceAt0 T s)).card := by
        intro s hs
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
        by_cases hle : 2 * q s ≤ N'
        · exact ih hk' (sliceAt0 T s) h1 hle
        · rw [← card_edgeBdry_compl]
          have hcc : (Finset.univ \ sliceAt0 T s).card = N' - q s := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          exact ih hk' (Finset.univ \ sliceAt0 T s) (by omega) (by omega)
      have hslice_light : ∀ s ∈ L, q s * ((k' - 1) * m + 1) ≤ (edgeBdry (sliceAt0 T s)).card := by
        intro s hs
        have hqs : q s ≤ m := (Finset.mem_filter.mp hs).2
        have hsimp := edgeBdry_ge_simple (sliceAt0 T s)
        rw [show n' - k' = m by omega] at hsimp
        have : q s * ((k' - 1) * m + 1) + q s * (q s - 1) ≤ q s * (k' * m) := by
          by_cases h0 : q s = 0
          · simp [h0]
          · zify [hk', (by omega : 1 ≤ q s)] at *; nlinarith
        omega
      have hslice_heavy : ∀ s ∈ H, (N' - q s) ≤ (edgeBdry (sliceAt0 T s)).card := by
        intro s hs
        have hqs : N' ≤ q s + m := (Finset.mem_filter.mp hs).2
        rw [← card_edgeBdry_compl]
        have hcc : (Finset.univ \ sliceAt0 T s).card = N' - q s := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        have hsimp := edgeBdry_ge_simple (Finset.univ \ sliceAt0 T s)
        rw [hcc, show n' - k' = m by omega] at hsimp
        have hle : N' - q s ≤ m := by omega
        by_cases h0 : N' - q s = 0
        · simp [h0]
        · zify [hk', (by omega : 1 ≤ N' - q s)] at *
          nlinarith
      -- Shortcut 2: `H.card ≤ n' - 1` (kills all `a ≥ n - 1` branches).
      have hH_le : H.card ≤ n' - 1 := by
        by_contra hbig
        have ha : n' ≤ H.card := by omega
        have hT_lb : H.card * (N' - m) ≤ T.card := by
          rw [← card_sliceAt0_sum T]
          calc H.card * (N' - m) = ∑ _s ∈ H, (N' - m) := by simp
            _ ≤ ∑ s ∈ H, q s := Finset.sum_le_sum fun s hs => by
                have := (Finset.mem_filter.mp hs).2; omega
            _ ≤ ∑ s : Fin (n' + 1), q s :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
        have hT_ub : 2 * T.card ≤ (n' + 1) * N' := by
          rw [hTcard]
          have hcardV : Fintype.card (ArrVertex (k' + 1 + m) (k' + 1)) = (n' + 1) * N' := by
            rw [card_arrVertex, hne_eq, ← succ_mul_descFactorial, hN']
          omega
        have hsq : 2 * m < (n' - 1) * (n' - 1) := by
          have : m + 1 ≤ n' - 1 := by omega
          nlinarith
        have hN_ineq : 2 * n' * m < (n' - 1) * N' := by nlinarith
        have hmN : m ≤ N' := by nlinarith
        zify [hmN, (by omega : 1 ≤ n')] at hT_lb hT_ub hN_ineq ha
        nlinarith
      have hsplit := card_edgeBdry_eq_in_add_cross T
      have hIn := card_edgeBdry_in T
      -- Case split on `(M.card, H.card)`.
      by_cases hM2 : 2 ≤ M.card
      · -- Branch 1: `b ≥ 2`.
        have h1 : 2 * ((m + 1) * ((k' - 1) * m)) ≤ (inSliceBdry T).card := by
          rw [hIn]
          calc 2 * ((m + 1) * ((k' - 1) * m))
              ≤ M.card * ((m + 1) * ((k' - 1) * m)) := Nat.mul_le_mul_right _ hM2
            _ = ∑ _s ∈ M, (m + 1) * ((k' - 1) * m) := by simp
            _ ≤ ∑ s ∈ M, (edgeBdry (sliceAt0 T s)).card := Finset.sum_le_sum hslice_mid
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ => Nat.zero_le _
        have : (m + 1) * (k' * m) ≤ 2 * ((m + 1) * ((k' - 1) * m)) := by
          zify [hk']; nlinarith
        omega
      · by_cases hM1 : M.card = 1
        · obtain ⟨sₘ, hsₘ_eq⟩ := Finset.card_eq_one.mp hM1
          have hsₘ : sₘ ∈ M := by rw [hsₘ_eq]; simp
          by_cases hH0 : H.card = 0
          · -- Branch 2: `b = 1, a = 0`.
            have hL_all : ∀ s ∈ Finset.univ.erase sₘ, s ∈ L := by
              intro s hs
              have hne : s ≠ sₘ := (Finset.mem_erase.mp hs).1
              have hnotH : s ∉ H := by rw [Finset.card_eq_zero.mp hH0]; simp
              have hnotM : s ∉ M := by rw [hsₘ_eq]; simp [hne]
              simp only [H, M, L, Finset.mem_filter, Finset.mem_univ, true_and] at hnotH hnotM ⊢
              omega
            have hcross := distinguished_slice_cross (by omega : k' ≤ n') T sₘ
            rw [show n' - k' = m by omega] at hcross
            have hlight_sum :
                (∑ s ∈ Finset.univ.erase sₘ, q s) ≤
                ∑ s ∈ Finset.univ.erase sₘ, (edgeBdry (sliceAt0 T s)).card :=
              Finset.sum_le_sum fun s hs =>
                (Nat.le_mul_of_pos_right _ (by omega : 0 < (k' - 1) * m + 1)).trans
                  (hslice_light s (hL_all s hs))
            have hsplit_s := Finset.add_sum_erase Finset.univ
              (fun s => (edgeBdry (sliceAt0 T s)).card) (Finset.mem_univ sₘ)
            have hqm : m + 1 ≤ q sₘ := (Finset.mem_filter.mp hsₘ).2.1
            have hmid_bd := hslice_mid sₘ hsₘ
            have hmq : (m + 1) * m ≤ m * q sₘ := by nlinarith
            have hgoal : (m + 1) * (k' * m) = (m + 1) * ((k' - 1) * m) + (m + 1) * m := by
              zify [hk']; ring
            omega
          · -- Branch 3: `b = 1, a ≥ 1, d ≥ 1`.
            obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hH0)
            have hLpos : 0 < L.card := by omega
            obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp hLpos
            have hs01 : s₀ ≠ s₁ := fun h => Finset.disjoint_left.mp hHLM_disj2 hs₀ (h ▸ hs₁)
            have hsm0 : sₘ ≠ s₀ := fun h => Finset.disjoint_left.mp hHLM_disj1 (h ▸ hs₀) hsₘ
            have hsm1 : sₘ ≠ s₁ := fun h => Finset.disjoint_left.mp hHLM_disj3 hsₘ (h ▸ hs₁)
            have hmatch := crossPair_matching_ge (by omega) T hs01
            have hcr_le : (crossPair T s₀ s₁).card ≤ (crossSliceBdry T).card := by
              refine Finset.card_le_card fun uv huv => ?_
              obtain ⟨he, h1, h2⟩ := Finset.mem_filter.mp huv
              exact Finset.mem_filter.mpr ⟨he, by rw [h1, h2]; exact hs01⟩
            have h3sum : (edgeBdry (sliceAt0 T sₘ)).card + (edgeBdry (sliceAt0 T s₀)).card +
                (edgeBdry (sliceAt0 T s₁)).card ≤ (inSliceBdry T).card := by
              rw [hIn]
              have h := Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ ({sₘ, s₀, s₁} : Finset (Fin (n' + 1))))
                (f := fun s => (edgeBdry (sliceAt0 T s)).card) fun _ _ _ => Nat.zero_le _
              rw [Finset.sum_insert (by simp [hsm0, hsm1]), Finset.sum_insert (by simp [hs01]),
                Finset.sum_singleton] at h
              omega
            have hmid_bd := hslice_mid sₘ hsₘ
            have hh_bd := hslice_heavy s₀ hs₀
            have hl_bd : q s₁ ≤ (edgeBdry (sliceAt0 T s₁)).card :=
              (Nat.le_mul_of_pos_right _ (by omega : 0 < (k' - 1) * m + 1)).trans
                (hslice_light s₁ hs₁)
            have hdm := descFactorial_match_ge m (k' + 1) hk3 hm
            rw [show m + (k' + 1) - 2 = n' - 1 by omega, show k' + 1 - 1 = k' by omega] at hdm
            have hgoal : (m + 1) * (k' * m) = (m + 1) * ((k' - 1) * m) + (m + 1) * m := by
              zify [hk']; ring
            omega
        · -- `b = 0`.
          have hM0 : M.card = 0 := by omega
          by_cases hH0 : H.card = 0
          · -- Branch 6: `b = 0, a = 0`, and `2 * m < T.card`.
            have hL_all : ∀ s : Fin (n' + 1), s ∈ L := fun s => by
              have hnotH : s ∉ H := by rw [Finset.card_eq_zero.mp hH0]; simp
              have hnotM : s ∉ M := by rw [Finset.card_eq_zero.mp hM0]; simp
              simp only [H, M, L, Finset.mem_filter, Finset.mem_univ, true_and] at hnotH hnotM ⊢
              omega
            have hsum : T.card * ((k' - 1) * m + 1) ≤ (inSliceBdry T).card := by
              rw [hIn, ← card_sliceAt0_sum T, Finset.sum_mul]
              exact Finset.sum_le_sum fun s _ => hslice_light s (hL_all s)
            have hgoal : (m + 1) * (k' * m) ≤ T.card * ((k' - 1) * m + 1) := by
              zify [hk']; nlinarith
            omega
          · by_cases hH1 : H.card = 1
            · -- Branch 4: `b = 0, a = 1`.
              obtain ⟨s₀, hs₀_eq⟩ := Finset.card_eq_one.mp hH1
              have hs₀ : s₀ ∈ H := by rw [hs₀_eq]; simp
              have hL_all : ∀ s ∈ Finset.univ.erase s₀, s ∈ L := fun s hs => by
                have hne : s ≠ s₀ := (Finset.mem_erase.mp hs).1
                have hnotH : s ∉ H := by rw [hs₀_eq]; simp [hne]
                have hnotM : s ∉ M := by rw [Finset.card_eq_zero.mp hM0]; simp
                simp only [H, M, L, Finset.mem_filter, Finset.mem_univ, true_and] at hnotH hnotM ⊢
                omega
              have hcross := distinguished_slice_cross (by omega : k' ≤ n') T s₀
              rw [show n' - k' = m by omega] at hcross
              have hlight_sum :
                  (∑ s ∈ Finset.univ.erase s₀, q s) ≤ (inSliceBdry T).card := by
                rw [hIn]
                calc (∑ s ∈ Finset.univ.erase s₀, q s)
                    ≤ ∑ s ∈ Finset.univ.erase s₀, (edgeBdry (sliceAt0 T s)).card :=
                      Finset.sum_le_sum fun s hs =>
                        (Nat.le_mul_of_pos_right _ (by omega : 0 < (k' - 1) * m + 1)).trans
                          (hslice_light s (hL_all s hs))
                  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      fun _ _ _ => Nat.zero_le _
              have hqs₀ : (m + 1) * k' ≤ q s₀ := by
                have h1 : N' ≤ q s₀ + m := (Finset.mem_filter.mp hs₀).2
                nlinarith
              have hmq : (m + 1) * (k' * m) ≤ m * q s₀ := by nlinarith
              omega
            · -- Branch 5: `b = 0, a ≥ 2, d ≥ 2`.
              have hH2 : 1 < H.card := by omega
              have hL2 : 1 < L.card := by omega
              obtain ⟨s₀, hs₀, s₀', hs₀', h00⟩ := Finset.one_lt_card.mp hH2
              obtain ⟨s₁, hs₁, s₁', hs₁', h11⟩ := Finset.one_lt_card.mp hL2
              have h01 : s₀ ≠ s₁ := fun h => Finset.disjoint_left.mp hHLM_disj2 hs₀ (h ▸ hs₁)
              have h01' : s₀ ≠ s₁' := fun h => Finset.disjoint_left.mp hHLM_disj2 hs₀ (h ▸ hs₁')
              have h0'1 : s₀' ≠ s₁ := fun h => Finset.disjoint_left.mp hHLM_disj2 hs₀' (h ▸ hs₁)
              have h0'1' : s₀' ≠ s₁' := fun h => Finset.disjoint_left.mp hHLM_disj2 hs₀' (h ▸ hs₁')
              have hm1 := crossPair_matching_ge (by omega) T h01
              have hm2 := crossPair_matching_ge (by omega) T h0'1'
              have hdisj_cr : Disjoint (crossPair T s₀ s₁) (crossPair T s₀' s₁') := by
                rw [Finset.disjoint_left]; intro uv h1 h2
                exact h00 ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
              have h4sum : (edgeBdry (sliceAt0 T s₀)).card + (edgeBdry (sliceAt0 T s₀')).card +
                  (edgeBdry (sliceAt0 T s₁)).card + (edgeBdry (sliceAt0 T s₁')).card ≤
                  (inSliceBdry T).card := by
                rw [hIn]
                have h := Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.subset_univ ({s₀, s₀', s₁, s₁'} : Finset (Fin (n' + 1))))
                  (f := fun s => (edgeBdry (sliceAt0 T s)).card) fun _ _ _ => Nat.zero_le _
                rw [Finset.sum_insert (by simp [h00, h01, h01']),
                  Finset.sum_insert (by simp [h0'1, h0'1']),
                  Finset.sum_insert (by simp [h11]), Finset.sum_singleton] at h
                omega
              have hcr_sum : (crossPair T s₀ s₁).card + (crossPair T s₀' s₁').card ≤
                  (crossSliceBdry T).card := by
                rw [← Finset.card_union_of_disjoint hdisj_cr]
                refine Finset.card_le_card fun uv huv => ?_
                rcases Finset.mem_union.mp huv with h | h
                · obtain ⟨he, e1, e2⟩ := Finset.mem_filter.mp h
                  exact Finset.mem_filter.mpr ⟨he, by rw [e1, e2]; exact h01⟩
                · obtain ⟨he, e1, e2⟩ := Finset.mem_filter.mp h
                  exact Finset.mem_filter.mpr ⟨he, by rw [e1, e2]; exact h0'1'⟩
              have hh1 := hslice_heavy s₀ hs₀
              have hh2 := hslice_heavy s₀' hs₀'
              have hl1 : q s₁ ≤ (edgeBdry (sliceAt0 T s₁)).card :=
                (Nat.le_mul_of_pos_right _ (by omega : 0 < (k' - 1) * m + 1)).trans
                  (hslice_light s₁ hs₁)
              have hl2 : q s₁' ≤ (edgeBdry (sliceAt0 T s₁')).card :=
                (Nat.le_mul_of_pos_right _ (by omega : 0 < (k' - 1) * m + 1)).trans
                  (hslice_light s₁' hs₁')
              have hdm := two_mul_descFactorial_match_ge m (k' + 1) hk3 hm
              rw [show m + (k' + 1) - 2 = n' - 1 by omega, show k' + 1 - 1 = k' by omega] at hdm
              omega

/-- **Main edge-profile lower bound** for `k ≥ 2`, `m = n - k ≥ 1`, `0 ≤ h ≤ m`. -/
theorem edge_profile_lower_bound {n k h : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ n - k) (hh : h ≤ n - k)
    (S : Finset (ArrVertex n k)) (hlo : h + 1 ≤ S.card)
    (hhalf : 2 * S.card ≤ Fintype.card (ArrVertex n k)) :
    (h + 1) * (k * (n - k) - h) ≤ (edgeBdry S).card := by
  by_cases hsm : S.card ≤ n - k + 1
  · exact edgeBdry_ge_small hk hh S hlo hsm
  · set m := n - k
    have hn : n = k + m := by omega
    subst hn
    have hge := edgeBdry_ge_half k m hk (by simpa using hm) S (by omega) hhalf
    have hmono : (h + 1) * (k * m - h) ≤ (m + 1) * ((k - 1) * m) := by
      have : h ≤ m := by simpa [m] using hh
      zify [hk, (by nlinarith : h ≤ k * m)] at *
      nlinarith
    simpa [m] using hmono.trans hge

end InductiveStep

section EdgeCuts

variable {n k : ℕ}

/-- Adjacency in `A(n, k) - F` for an undirected edge-cut `F`. -/
def survivingAdj (F : Finset (Sym2 (ArrVertex n k))) (u v : ArrVertex n k) : Prop :=
  arr_adjacent u v ∧ s(u, v) ∉ F

open scoped Classical in
/-- Connected component of `x` in `A(n, k) - F`. -/
noncomputable def survivingComp (F : Finset (Sym2 (ArrVertex n k))) (x : ArrVertex n k) :
    Finset (ArrVertex n k) :=
  Finset.univ.filter fun y => Relation.ReflTransGen (survivingAdj F) x y

/-- `F` is an `h`-extra edge cut: disconnects `A(n, k)` and every component has size `≥ h + 1`. -/
def IsExtraEdgeCut (h : ℕ) (F : Finset (Sym2 (ArrVertex n k))) : Prop :=
  (∃ x y : ArrVertex n k, ¬ Relation.ReflTransGen (survivingAdj F) x y) ∧
  (∀ x : ArrVertex n k, h + 1 ≤ (survivingComp F x).card)

open scoped Classical in
/-- `F` is an `h`-restricted edge cut: disconnects `A(n, k)` and every vertex has surviving degree `≥ h`. -/
def IsRestrictedEdgeCut (h : ℕ) (F : Finset (Sym2 (ArrVertex n k))) : Prop :=
  (∃ x y : ArrVertex n k, ¬ Relation.ReflTransGen (survivingAdj F) x y) ∧
  (∀ x : ArrVertex n k, h ≤ (Finset.univ.filter (survivingAdj F x)).card)

private lemma survivingAdj_symm (F : Finset (Sym2 (ArrVertex n k))) {u v : ArrVertex n k}
    (h : survivingAdj F u v) : survivingAdj F v u :=
  ⟨arr_adjacent_symm h.1, by rwa [Sym2.eq_swap]⟩

private lemma surviving_symm (F : Finset (Sym2 (ArrVertex n k))) {x y : ArrVertex n k}
    (h : Relation.ReflTransGen (survivingAdj F) x y) :
    Relation.ReflTransGen (survivingAdj F) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact .head (survivingAdj_symm F hab) ih

open scoped Classical in
/-- Every `h`-restricted edge cut is an `h`-extra edge cut. -/
theorem restricted_is_extra {h : ℕ} {F : Finset (Sym2 (ArrVertex n k))}
    (hF : IsRestrictedEdgeCut h F) : IsExtraEdgeCut h F := by
  refine ⟨hF.1, fun x => ?_⟩
  let N := Finset.univ.filter (survivingAdj F x)
  have hxN : x ∉ N := fun hx => arr_adjacent_irrefl x (Finset.mem_filter.mp hx).2.1
  have hsub : insert x N ⊆ survivingComp F x := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyN
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .single (Finset.mem_filter.mp hyN).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hxN] at hcard
  have hdeg := hF.2 x
  omega

/-- Lower bound for every `h`-extra edge cut (`k ≥ 2`, `1 ≤ n - k`, `h ≤ n - k`). -/
theorem extraEdgeCut_card_ge {h : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ n - k) (hh : h ≤ n - k)
    {F : Finset (Sym2 (ArrVertex n k))} (hF : IsExtraEdgeCut h F) :
    (h + 1) * (k * (n - k) - h) ≤ F.card := by
  classical
  obtain ⟨⟨x, y, hxy⟩, hcomp⟩ := hF
  let C := survivingComp F x
  have hCy : survivingComp F y ⊆ Finset.univ \ C := by
    intro z hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hx => hxy ?_⟩
    exact (Finset.mem_filter.mp hx).2.trans (surviving_symm F (Finset.mem_filter.mp hz).2)
  have hC_ge : h + 1 ≤ C.card := hcomp x
  have hCc_ge : h + 1 ≤ (Finset.univ \ C).card := (hcomp y).trans (Finset.card_le_card hCy)
  let S := if 2 * C.card ≤ Fintype.card (ArrVertex n k) then C else Finset.univ \ C
  have hS_lo : h + 1 ≤ S.card := by
    dsimp only [S]; split_ifs <;> assumption
  have hS_half : 2 * S.card ≤ Fintype.card (ArrVertex n k) := by
    dsimp only [S]
    split_ifs with hle
    · exact hle
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  have hbdry_le : (edgeBdry S).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun uv => s(uv.1, uv.2)) ?_ ?_
    · rintro ⟨u, v⟩ huv
      simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at huv
      by_contra hnotF
      have hsurv : survivingAdj F u v := ⟨huv.2, hnotF⟩
      dsimp only [S] at huv
      split_ifs at huv with hle
      · exact huv.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp huv.1.1).2.trans (.single hsurv)⟩)
      · have hvC : v ∈ C := by simpa using huv.1.2
        have huC : u ∉ C := (Finset.mem_sdiff.mp huv.1.1).2
        exact huC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hvC).2.trans (.single (survivingAdj_symm F hsurv))⟩)
    · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
      have hu₁ : u₁ ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).1
      have hv₂ : v₂ ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).2).2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hu₁ hv₂
  exact (edge_profile_lower_bound hk hm hh S hS_lo hS_half).trans hbdry_le

/-- Matching lower bound for every `h`-restricted edge cut. -/
theorem restrictedEdgeCut_card_ge {h : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ n - k) (hh : h ≤ n - k)
    {F : Finset (Sym2 (ArrVertex n k))} (hF : IsRestrictedEdgeCut h F) :
    (h + 1) * (k * (n - k) - h) ≤ F.card :=
  extraEdgeCut_card_ge hk hm hh (restricted_is_extra hF)

/-- Matching upper-bound witness: an `(h + 1)`-clique inside a single coordinate-0 fiber. -/
noncomputable def fiberClique (n k h : ℕ) (hk : 2 ≤ k) (hh : h ≤ n - k) :
    Finset (ArrVertex n k) := by
  classical
  exact Finset.univ.filter fun w =>
    (∀ r : Fin k, r ≠ 0 → w.val r = ⟨r.val, by omega⟩) ∧
    (w.val 0 = ⟨0, by omega⟩ ∨ (k ≤ (w.val 0).val ∧ (w.val 0).val < k + h))

/-- The undirected edge boundary of `fiberClique`. -/
noncomputable def fiberCliqueCut (n k h : ℕ) (hk : 2 ≤ k) (hh : h ≤ n - k) :
    Finset (Sym2 (ArrVertex n k)) := by
  classical
  exact (edgeBdry (fiberClique n k h hk hh)).image fun uv => s(uv.1, uv.2)

open scoped Classical in
/-- Exact size and `h`-restricted cut validity of `fiberCliqueCut` (matching
upper bound for both `λ_h` and `λ^(h)` across all `0 ≤ h ≤ n - k`). -/
theorem fiberCliqueCut_spec (n k h : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ n - k) (hh : h ≤ n - k) :
    IsRestrictedEdgeCut h (fiberCliqueCut n k h hk hh) ∧
    (fiberCliqueCut n k h hk hh).card = (h + 1) * (k * (n - k) - h) := by
  set S := fiberClique n k h hk hh
  set F := fiberCliqueCut n k h hk hh
  have hS_card : S.card = h + 1 := by
    have hsyms : (Finset.univ.filter fun s : Fin n =>
        s = ⟨0, by omega⟩ ∨ (k ≤ s.val ∧ s.val < k + h)).card = h + 1 := by
      have hdisj : Disjoint ({⟨0, by omega⟩} : Finset (Fin n))
          (Finset.univ.filter fun s : Fin n => k ≤ s.val ∧ s.val < k + h) := by
        rw [Finset.disjoint_singleton_left]
        simp; omega
      have heq : (Finset.univ.filter fun s : Fin n =>
          s = ⟨0, by omega⟩ ∨ (k ≤ s.val ∧ s.val < k + h)) =
          {⟨0, by omega⟩} ∪ (Finset.univ.filter fun s : Fin n => k ≤ s.val ∧ s.val < k + h) := by
        ext s; simp
      rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
      have hrange : (Finset.univ.filter fun s : Fin n => k ≤ s.val ∧ s.val < k + h).card = h := by
        rw [← Fintype.card_fin h, ← Finset.card_univ]
        refine (Finset.card_bij (fun (i : Fin h) _ => (⟨k + i.val, by omega⟩ : Fin n)) ?_ ?_ ?_).symm
        · intro i _; simp; omega
        · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
        · intro s hs
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
          exact ⟨⟨s.val - k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      rw [hrange]; omega
    rw [← hsyms]
    refine Finset.card_bij (fun w _ => w.val 0) ?_ ?_ ?_
    · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.2⟩
    · intro u hu v hv h0
      apply Subtype.ext; funext r
      by_cases hr : r = 0
      · subst hr; exact h0
      · exact (Finset.mem_filter.mp hu).2.1 r hr |>.trans ((Finset.mem_filter.mp hv).2.1 r hr).symm
    · intro s hs
      have hs' := (Finset.mem_filter.mp hs).2
      let f : Fin k → Fin n := fun r => if r = 0 then s else ⟨r.val, by omega⟩
      have hfinj : Injective f := fun a b hab => by
        by_cases ha : a = 0 <;> by_cases hb : b = 0
        · exact ha.trans hb.symm
        · simp only [f, ha, hb, ite_true, ite_false] at hab
          have : s.val = b.val := congrArg Fin.val hab
          have hb0 : 0 < b.val := Fin.pos_of_ne_zero hb
          rcases hs' with rfl | ⟨h1, _⟩ <;> omega
        · simp only [f, ha, hb, ite_true, ite_false] at hab
          have : a.val = s.val := congrArg Fin.val hab
          have ha0 : 0 < a.val := Fin.pos_of_ne_zero ha
          rcases hs' with rfl | ⟨h1, _⟩ <;> omega
        · simp only [f, ha, hb, ite_false] at hab
          exact Fin.ext (congrArg Fin.val hab)
      refine ⟨⟨f, hfinj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr => by simp [f, hr],
        by simpa [f] using hs'⟩, by simp [f]⟩
  have hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → arr_adjacent u v := by
    intro u hu v hv hne
    have hrest : ∀ r : Fin k, r ≠ 0 → u.val r = v.val r := fun r hr =>
      (Finset.mem_filter.mp hu).2.1 r hr |>.trans ((Finset.mem_filter.mp hv).2.1 r hr).symm
    have h0 : u.val 0 ≠ v.val 0 := fun h0 => hne (by
      apply Subtype.ext; funext r; by_cases hr : r = 0
      · subst hr; exact h0
      · exact hrest r hr)
    exact adj_of_single_diff 0 h0 hrest
  have hF_card : F.card = (h + 1) * (k * (n - k) - h) := by
    have hinj : Set.InjOn (fun uv : ArrVertex n k × ArrVertex n k => s(uv.1, uv.2)) (edgeBdry S) := by
      rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
      have hu₁ : u₁ ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).1
      have hv₂ : v₂ ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).2).2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hu₁ hv₂
    rw [Finset.card_image_of_injOn hinj]
    have hsum : (edgeBdry S).card = ∑ u ∈ S, (nbrs u \ S).card := by
      have heq : edgeBdry S = (S.sigma fun u => nbrs u \ S).map
          ⟨fun x => (x.1, x.2), fun a b h => by cases a; cases b; cases h; rfl⟩ := by
        ext ⟨u, v⟩; simp [edgeBdry, nbrs, and_assoc, and_left_comm, and_comm]
      rw [heq, Finset.card_map, Finset.card_sigma]
    rw [hsum]
    have hpt : ∀ u ∈ S, (nbrs u \ S).card = k * (n - k) - h := by
      intro u hu
      have hinter : nbrs u ∩ S = S.erase u := by
        ext v
        simp only [Finset.mem_inter, nbrs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        constructor
        · rintro ⟨hadj, hv⟩
          exact ⟨fun h => arr_adjacent_irrefl u (h ▸ hadj), hv⟩
        · rintro ⟨hne, hv⟩
          exact ⟨hclique u hu v hv hne.symm, hv⟩
      have hsplit := Finset.card_sdiff_add_card_inter (nbrs u) S
      rw [hinter, Finset.card_erase_of_mem hu, hS_card, card_nbrs u] at hsplit
      omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, hS_card]
    rfl
  refine ⟨⟨?_, ?_⟩, hF_card⟩
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hV_gt : S.card < Fintype.card (ArrVertex n k) := by
      rw [hS_card, card_arrVertex]
      have := descFactorial_ge_top_two n k hk (by omega)
      nlinarith
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega :
      0 < (Finset.univ \ S).card)
    refine ⟨x, y, fun hreach => (Finset.mem_sdiff.mp hy).2 ?_⟩
    clear hy
    induction hreach with
    | refl => exact hx
    | @tail u v _ huv ih =>
      by_contra hvS
      exact huv.2 (Finset.mem_image.mpr ⟨(u, v), by
        simp only [edgeBdry, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        exact ⟨⟨ih, hvS⟩, huv.1⟩, rfl⟩)
  · intro w
    by_cases hwS : w ∈ S
    · have hsub : S.erase w ⊆ Finset.univ.filter (survivingAdj F w) := by
        intro v hv
        obtain ⟨hne, hvS⟩ := Finset.mem_erase.mp hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclique w hwS v hvS hne.symm, ?_⟩
        intro hmemF
        obtain ⟨⟨u₁, u₂⟩, huv, heq⟩ := Finset.mem_image.mp hmemF
        have hu₂ : u₂ ∉ S :=
          (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).2).2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu₂ hvS
        · exact hu₂ hwS
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hwS, hS_card] at hcard
      omega
    · have hsub : nbrs w \ S ⊆ Finset.univ.filter (survivingAdj F w) := by
        intro v hv
        obtain ⟨hvn, hvS⟩ := Finset.mem_sdiff.mp hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hvn).2, ?_⟩
        intro hmemF
        obtain ⟨⟨u₁, u₂⟩, huv, heq⟩ := Finset.mem_image.mp hmemF
        have hu₁ : u₁ ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hwS hu₁
        · exact hvS hu₁
      have hcard_out := Finset.card_le_card hsub
      have hsplit := Finset.card_sdiff_add_card_inter (nbrs w) S
      rw [card_nbrs w] at hsplit
      have hkm : 2 * (n - k) ≤ k * (n - k) := Nat.mul_le_mul_right _ hk
      by_cases hL : ∀ r : Fin k, r ≠ 0 → w.val r = ⟨r.val, by omega⟩
      · have hlt : h < n - k := by
          by_contra hge
          have hhm : h = n - k := by omega
          apply hwS
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, ?_⟩
          by_cases hw0 : (w.val 0).val = 0
          · exact Or.inl (Fin.ext hw0)
          · right
            refine ⟨?_, by have := (w.val 0).isLt; omega⟩
            by_contra hlt_k
            let r : Fin k := ⟨(w.val 0).val, by omega⟩
            have hr0 : r ≠ 0 := fun h0 => hw0 (congrArg Fin.val h0)
            exact hr0 (w.property ((hL r hr0).trans (Fin.ext rfl))).symm
        have hinter : (nbrs w ∩ S).card ≤ h + 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans_eq hS_card
        omega
      · rcases not_forall.mp hL with ⟨q, hq⟩
        rcases not_imp.mp hq with ⟨hq0, hwq⟩
        have hinter : (nbrs w ∩ S).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_
          obtain ⟨hn₁, hS₁⟩ := Finset.mem_inter.mp hu₁
          obtain ⟨hn₂, hS₂⟩ := Finset.mem_inter.mp hu₂
          have hq₁ : w.val q ≠ u₁.val q := by
            rw [(Finset.mem_filter.mp hS₁).2.1 q hq0]; exact hwq
          have hq₂ : w.val q ≠ u₂.val q := by
            rw [(Finset.mem_filter.mp hS₂).2.1 q hq0]; exact hwq
          have h0₁ := agree_of_adj_of_ne (Finset.mem_filter.mp hn₁).2 hq₁ 0 hq0.symm
          have h0₂ := agree_of_adj_of_ne (Finset.mem_filter.mp hn₂).2 hq₂ 0 hq0.symm
          apply Subtype.ext; funext r
          by_cases hr : r = 0
          · subst hr; exact h0₁.symm.trans h0₂
          · exact ((Finset.mem_filter.mp hS₁).2.1 r hr).trans
              ((Finset.mem_filter.mp hS₂).2.1 r hr).symm
        omega

end EdgeCuts

end Arrangement.EdgeConnectivity
