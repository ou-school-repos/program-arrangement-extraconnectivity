import Arrangement.RestrictedConnectivity

/-!
# The clique cut attaining the restricted vertex bound

`h + 1` words on one coordinate line form a clique whose neighbourhood is an
`h`-restricted vertex cut of size `(m+1)B - k(h+1)`, where `B = k + (k-1)h`.
-/

set_option autoImplicit false

namespace Arrangement.LinearSlack

open Arrangement Arrangement.ExtraConnectivity Finset

variable {n k : ℕ}

private lemma unique_roots_singleton (v : ArrVertex n k) (p : Fin k) :
    unique_roots p {v} = 1 := by
  unfold unique_roots
  rw [Finset.image_singleton, Finset.card_singleton]

/-- Every vertex of `A(n,k)` has `k(n-k)` neighbours. -/
lemma card_nbr_singleton (v : ArrVertex n k) (hnk : k ≤ n) :
    (nbr {v}).card = k * (n - k) := by
  classical
  have hX : cross_collisions ({v} : Finset (ArrVertex n k)) = 0 :=
    cross_collisions_eq_zero_of_clique _ (fun x hx y hy hxy =>
      absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy)
  have hU : sum_unique_roots ({v} : Finset (ArrVertex n k)) = k := by
    rw [sum_unique_roots_eq_sum]
    simp [unique_roots_singleton]
  have hid := score_identity ({v} : Finset (ArrVertex n k)) (Finset.card_singleton v) hnk
  rw [← card_nbr, hX, hU, one_mul, Nat.sub_self, mul_zero, add_zero, add_zero] at hid
  exact hid

/-- Two vertices that are neither equal nor adjacent have at most `2` common
neighbours. -/
lemma card_common_nbrs_le (v c : ArrVertex n k) (hne : v ≠ c) (hna : ¬ arr_adjacent v c) :
    (Finset.univ.filter (fun z => arr_adjacent v z ∧ arr_adjacent c z)).card ≤ 2 := by
  classical
  set D := Finset.univ.filter (fun r : Fin k => v.val r ≠ c.val r) with hD
  have hD0 : D.card ≠ 0 := by
    intro h0
    apply hne
    apply Subtype.ext
    funext r
    by_contra hr
    have : r ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
    rw [Finset.card_eq_zero.mp h0] at this
    simp at this
  have hD1 : D.card ≠ 1 := fun h1 => hna h1
  -- Each common neighbour changes exactly the coordinates `p`, `q` of `D`.
  have key : ∀ z, arr_adjacent v z → arr_adjacent c z → D.card = 2 ∧
      ∃ p ∈ D, (∀ r, r ≠ p → z.val r = v.val r) ∧ z.val p = c.val p := by
    intro z hvz hcz
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hvz
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcz
    have hzv : ∀ r, r ≠ p → z.val r = v.val r := by
      intro r hr
      by_contra h
      have : r ∈ Finset.univ.filter (fun r : Fin k => v.val r ≠ z.val r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm h⟩
      rw [hp, Finset.mem_singleton] at this
      exact hr this
    have hzc : ∀ r, r ≠ q → z.val r = c.val r := by
      intro r hr
      by_contra h
      have : r ∈ Finset.univ.filter (fun r : Fin k => c.val r ≠ z.val r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm h⟩
      rw [hq, Finset.mem_singleton] at this
      exact hr this
    have hsub : D ⊆ {p, q} := by
      intro r hr
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra h
      rw [not_or] at h
      exact (Finset.mem_filter.mp hr).2 ((hzv r h.1).symm.trans (hzc r h.2))
    have h2 : D.card = 2 := by
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    have heq : D = {p, q} :=
      Finset.eq_of_subset_of_card_le hsub (Finset.card_le_two.trans h2.ge)
    have hpq : p ≠ q := by
      intro h
      rw [heq, h] at h2
      simp at h2
    refine ⟨h2, p, ?_, hzv, hzc p hpq⟩
    rw [heq]
    exact Finset.mem_insert_self _ _
  by_cases h2 : D.card = 2
  · have hsub : Finset.univ.filter (fun z => arr_adjacent v z ∧ arr_adjacent c z) ⊆
        D.biUnion (fun p => Finset.univ.filter
          (fun z : ArrVertex n k => (∀ r, r ≠ p → z.val r = v.val r) ∧ z.val p = c.val p)) := by
      intro z hz
      obtain ⟨hvz, hcz⟩ := (Finset.mem_filter.mp hz).2
      obtain ⟨-, p, hp, hz'⟩ := key z hvz hcz
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => 1) (fun p _ => ?_)).trans (by simp [h2])
    refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
    obtain ⟨har, hap⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hbr, hbp⟩ := (Finset.mem_filter.mp hb).2
    apply Subtype.ext
    funext r
    by_cases hr : r = p
    · rw [hr, hap, hbp]
    · rw [har r hr, hbr r hr]
  · have hempty : Finset.univ.filter (fun z => arr_adjacent v z ∧ arr_adjacent c z) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z _ h
      exact h2 (key z h.1 h.2).1
    simp [hempty]

/-- The clique cut: size, minimum degree on both sides, and a vertex left over. -/
theorem restricted_clique_cut {m : ℕ} (j h : ℕ) (hh : h ≤ m) (hdeg : 3 * h + 2 ≤ (j + 3) * m) :
    ∃ A : Finset (ArrVertex (m + j + 3) (j + 3)),
      A.card = h + 1 ∧
      (∀ x ∈ A, h ≤ (A.filter (fun z => arr_adjacent x z)).card) ∧
      (nbr A).card + (j + 3) * (h + 1) = (m + 1) * ((j + 3) + (j + 2) * h) ∧
      (∃ v, v ∉ A ∧ v ∉ nbr A) ∧
      (∀ v, v ∉ A → v ∉ nbr A →
        h ≤ (Finset.univ.filter (fun z => arr_adjacent v z ∧ z ∉ nbr A)).card) := by
  classical
  set A : Finset (ArrVertex (m + j + 3) (j + 3)) := Finset.univ.filter fun w =>
    (∀ r : Fin (j + 3), r ≠ 0 → w.val r = ⟨r.val, by omega⟩) ∧
    (w.val 0 = ⟨0, by omega⟩ ∨ (j + 3 ≤ (w.val 0).val ∧ (w.val 0).val < j + 3 + h)) with hA
  have hmem : ∀ w ∈ A, ∀ r : Fin (j + 3), r ≠ 0 → w.val r = ⟨r.val, by omega⟩ :=
    fun w hw => (Finset.mem_filter.mp hw).2.1
  have hagree : ∀ u ∈ A, ∀ v ∈ A, ∀ r : Fin (j + 3), r ≠ 0 → u.val r = v.val r :=
    fun u hu v hv r hr => (hmem u hu r hr).trans (hmem v hv r hr).symm
  have hzero : ∀ u ∈ A, ∀ v ∈ A, u.val 0 = v.val 0 → u = v := by
    intro u hu v hv h0
    apply Subtype.ext
    funext r
    by_cases hr : r = 0
    · rw [hr]; exact h0
    · exact hagree u hu v hv r hr
  have hcl : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → arr_adjacent u v := fun u hu v hv hne =>
    adjacent_of_agree_off 0 hne (hagree u hu v hv)
  have hcard : A.card = h + 1 := by
    have hsyms : (Finset.univ.filter fun s : Fin (m + j + 3) =>
        s = ⟨0, by omega⟩ ∨ (j + 3 ≤ s.val ∧ s.val < j + 3 + h)).card = h + 1 := by
      have hdisj : Disjoint ({⟨0, by omega⟩} : Finset (Fin (m + j + 3)))
          (Finset.univ.filter fun s => j + 3 ≤ s.val ∧ s.val < j + 3 + h) := by
        rw [Finset.disjoint_singleton_left]
        simp
      have heq : (Finset.univ.filter fun s : Fin (m + j + 3) =>
          s = ⟨0, by omega⟩ ∨ (j + 3 ≤ s.val ∧ s.val < j + 3 + h)) =
          {⟨0, by omega⟩} ∪ (Finset.univ.filter fun s => j + 3 ≤ s.val ∧ s.val < j + 3 + h) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton]
      have hrange : (Finset.univ.filter fun s : Fin (m + j + 3) =>
          j + 3 ≤ s.val ∧ s.val < j + 3 + h).card = h := by
        have himg : (Finset.univ.filter fun s : Fin (m + j + 3) =>
            j + 3 ≤ s.val ∧ s.val < j + 3 + h) =
            Finset.univ.image (fun i : Fin h => (⟨j + 3 + i.val, by omega⟩ : Fin (m + j + 3))) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨⟨s.val - (j + 3), by omega⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨i, rfl⟩
            dsimp; omega
        rw [himg, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
        intro a b hab
        have := congrArg Fin.val hab
        exact Fin.ext (by dsimp at this; omega)
      rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hrange]
      omega
    rw [← hsyms]
    refine Finset.card_bij (fun w _ => w.val 0) ?_ (fun u hu v hv h0 => hzero u hu v hv h0) ?_
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.2⟩
    · intro s hs
      have hs' := (Finset.mem_filter.mp hs).2
      have hsr : ∀ r : Fin (j + 3), r ≠ 0 → s.val ≠ r.val := by
        intro r hr
        have hr0 : r.val ≠ 0 := fun h0 => hr (Fin.ext h0)
        rcases hs' with rfl | ⟨h1, _⟩
        · exact Ne.symm hr0
        · have := r.isLt; omega
      let f : Fin (j + 3) → Fin (m + j + 3) := fun r => if r = 0 then s else ⟨r.val, by omega⟩
      have hfinj : Function.Injective f := by
        intro a b hab
        by_cases ha : a = 0 <;> by_cases hb : b = 0
        · exact ha.trans hb.symm
        · simp only [f, ite_eq_left ha, ite_eq_right hb] at hab
          exact absurd (congrArg Fin.val hab) (hsr b hb)
        · simp only [f, ite_eq_right ha, ite_eq_left hb] at hab
          exact absurd (congrArg Fin.val hab).symm (hsr a ha)
        · simp only [f, ite_eq_right ha, ite_eq_right hb] at hab
          exact Fin.ext (Fin.mk.inj hab)
      have hf0 : f 0 = s := ite_eq_left rfl
      refine ⟨⟨f, hfinj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr => ite_eq_right hr,
        ?_⟩, hf0⟩
      change f 0 = _ ∨ _ ≤ (f 0).val ∧ (f 0).val < _
      rw [hf0]
      exact hs'
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hindeg : ∀ x ∈ A, h ≤ (A.filter (fun z => arr_adjacent x z)).card := by
    intro x hx
    have hsub : A.erase x ⊆ A.filter (fun z => arr_adjacent x z) := by
      intro z hz
      obtain ⟨hzx, hzA⟩ := Finset.mem_erase.mp hz
      exact Finset.mem_filter.mpr ⟨hzA, hcl x hx z hzA (Ne.symm hzx)⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx] at this
    omega
  have hU : sum_unique_roots A = (j + 3) + (j + 2) * h := by
    have h0 : unique_roots 0 A = 1 := by
      unfold unique_roots
      obtain ⟨x, hx⟩ := hAne
      refine Finset.card_eq_one.mpr ⟨drop_pos x 0, ?_⟩
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨Finset.mem_image_of_mem _ hx, fun d hd => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
      funext q
      exact hagree y hy x hx q.1 q.2
    have hs : ∀ i : Fin (j + 2), unique_roots i.succ A = h + 1 := by
      intro i
      unfold unique_roots
      rw [Finset.card_image_of_injOn, hcard]
      intro u hu v hv huv
      exact hzero u hu v hv (congrFun huv ⟨0, (Fin.succ_ne_zero i).symm⟩)
    rw [sum_unique_roots_eq_sum, Fin.sum_univ_succ, h0, Finset.sum_congr rfl (fun i _ => hs i),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hsize : (nbr A).card + (j + 3) * (h + 1) = (m + 1) * ((j + 3) + (j + 2) * h) := by
    have hUR := sum_unique_roots_le_rk A.card A rfl
    have hid := score_identity A rfl (show j + 3 ≤ m + j + 3 by omega)
    rw [show m + j + 3 - (j + 3) = m by omega, ← card_nbr,
      cross_collisions_eq_zero_of_clique A hcl] at hid
    rw [← hU, ← hcard]
    zify [hUR] at hid ⊢
    linear_combination hid
  -- A word with coordinates `1` and `2` exchanged is at distance two from the clique.
  have hfar : ∃ v, v ∉ A ∧ v ∉ nbr A := by
    let σ : Equiv.Perm (Fin (j + 3)) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
    let v : ArrVertex (m + j + 3) (j + 3) :=
      ⟨fun r => ⟨(σ r).val, by have := (σ r).isLt; omega⟩, fun a b hab =>
        σ.injective (Fin.ext (Fin.mk.inj hab))⟩
    have h1 : (⟨1, by omega⟩ : Fin (j + 3)) ≠ 0 := by
      intro h; simpa using congrArg Fin.val h
    have h2 : (⟨2, by omega⟩ : Fin (j + 3)) ≠ 0 := by
      intro h; simpa using congrArg Fin.val h
    have hd : ∀ u ∈ A, v.val ⟨1, by omega⟩ ≠ u.val ⟨1, by omega⟩ ∧
        v.val ⟨2, by omega⟩ ≠ u.val ⟨2, by omega⟩ := by
      intro u hu
      rw [hmem u hu _ h1, hmem u hu _ h2]
      constructor
      · intro h
        have := congrArg Fin.val h
        simp [v, σ, Equiv.swap_apply_left] at this
      · intro h
        have := congrArg Fin.val h
        simp [v, σ, Equiv.swap_apply_right] at this
    refine ⟨v, fun hv => (hd v hv).1 rfl, fun hv => ?_⟩
    obtain ⟨-, u, hu, hadj⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hadj
    have hm1 : (⟨1, by omega⟩ : Fin (j + 3)) ∈
        Finset.univ.filter (fun r => u.val r ≠ v.val r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm (hd u hu).1⟩
    have hm2 : (⟨2, by omega⟩ : Fin (j + 3)) ∈
        Finset.univ.filter (fun r => u.val r ≠ v.val r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm (hd u hu).2⟩
    rw [hp, Finset.mem_singleton] at hm1 hm2
    have := congrArg Fin.val (hm1.trans hm2.symm)
    simp at this
  refine ⟨A, hcard, hindeg, hsize, hfar, fun v hvA hvN => ?_⟩
  have hbad : (Finset.univ.filter (fun z => arr_adjacent v z ∧ z ∈ nbr A)).card ≤
      2 * (h + 1) := by
    have hsub : Finset.univ.filter (fun z => arr_adjacent v z ∧ z ∈ nbr A) ⊆
        A.biUnion (fun c => Finset.univ.filter
          (fun z => arr_adjacent v z ∧ arr_adjacent c z)) := by
      intro z hz
      obtain ⟨hvz, hzN⟩ := (Finset.mem_filter.mp hz).2
      obtain ⟨-, c, hc, hcz⟩ := (Finset.mem_filter.mp hzN).2
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz, hcz⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => 2) (fun c hc => ?_)).trans
      (by simp [hcard, Nat.mul_comm])
    refine card_common_nbrs_le v c (fun h => hvA (h ▸ hc)) (fun hadj => hvN ?_)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA, c, hc, ?_⟩
    have hsym : Finset.univ.filter (fun r => c.val r ≠ v.val r) =
        Finset.univ.filter (fun r => v.val r ≠ c.val r) :=
      Finset.filter_congr (fun _ _ => ne_comm)
    unfold arr_adjacent at hadj ⊢
    rw [hsym]
    exact hadj
  have hall : (Finset.univ.filter (fun z => arr_adjacent v z)).card = (j + 3) * m := by
    have hs : Finset.univ.filter (fun z => arr_adjacent v z) = nbr {v} := by
      ext z
      unfold nbr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        exists_eq_left]
      constructor
      · intro hz
        refine ⟨fun h => ?_, hz⟩
        rw [h] at hz
        simp [arr_adjacent] at hz
      · exact fun hz => hz.2
    rw [hs, card_nbr_singleton v (by omega), show m + j + 3 - (j + 3) = m by omega]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun z => arr_adjacent v z)) (fun z => z ∈ nbr A)
  rw [Finset.filter_filter, Finset.filter_filter, hall] at hsplit
  omega

end Arrangement.LinearSlack
