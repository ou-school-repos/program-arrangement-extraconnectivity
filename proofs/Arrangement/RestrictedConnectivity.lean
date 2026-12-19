import Arrangement.ExtraThreshold
import Arrangement.RestrictedRootGap

/-!
# Restricted vertex boundary at polynomial slack

With `k = j + 3`, `B = k + (k-1)h` and `Q` any bound on the linear-slack size
cap, a set of at most half the vertices of `A(m+k, k)` with minimum degree at
least `h` has `(m+1)B - k(h+1) ≤ |∂_V A|`.  This is the lower-bound half of the
formula for `κ^(h)`; the clique cut attaining it is not proved here.
-/

set_option autoImplicit false

namespace Arrangement.LinearSlack

open Arrangement Arrangement.ExtraConnectivity Finset

variable {n k : ℕ}

/-- A member of `A` with `d` neighbours in `A` forces `k + (k-1)d` roots. -/
lemma degree_root_bound (A : Finset (ArrVertex n k)) (x : ArrVertex n k) (hx : x ∈ A) :
    k + (k - 1) * (A.filter (fun z => arr_adjacent x z)).card ≤ sum_unique_roots A := by
  classical
  set N := A.filter (fun z => arr_adjacent x z) with hN
  have hnb : ∀ z ∈ N, (Finset.univ.filter (fun q : Fin k => x.val q ≠ z.val q)).card = 1 :=
    fun z hz => (Finset.mem_filter.mp hz).2
  have hcoord : ∀ p : Fin k,
      (N.filter (fun z => z.val p = x.val p)).card + 1 ≤ unique_roots p A := by
    intro p
    set M := N.filter (fun z => z.val p = x.val p) with hM
    have hxM : x ∉ M := by
      intro hxm
      have h1 := hnb x (Finset.mem_filter.mp hxm).1
      simp at h1
    have hinj : Set.InjOn (fun v : ArrVertex n k => drop_pos v p) ↑(insert x M) := by
      intro a ha b hb hab
      have hap : a.val p = x.val p := by
        rcases Finset.mem_insert.mp ha with rfl | ha
        · rfl
        · exact (Finset.mem_filter.mp ha).2
      have hbp : b.val p = x.val p := by
        rcases Finset.mem_insert.mp hb with rfl | hb
        · rfl
        · exact (Finset.mem_filter.mp hb).2
      apply Subtype.ext
      funext q
      by_cases hq : q = p
      · rw [hq, hap, hbp]
      · exact congrFun hab ⟨q, hq⟩
    have hcard : ((insert x M).image (fun v => drop_pos v p)).card = M.card + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_insert_of_notMem hxM]
    have hsub : (insert x M).image (fun v => drop_pos v p) ⊆
        A.image (fun v => drop_pos v p) := by
      apply Finset.image_subset_image
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hx
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
    unfold unique_roots
    rw [← hcard]
    exact Finset.card_le_card hsub
  have hagree : ∑ p : Fin k, (N.filter (fun z => z.val p = x.val p)).card =
      N.card * (k - 1) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hz : ∀ z ∈ N, (∑ p : Fin k, if z.val p = x.val p then 1 else 0) = k - 1 := by
      intro z hz
      rw [← Finset.card_filter]
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k))) (fun p => z.val p = x.val p)
      have hflip : Finset.univ.filter (fun p : Fin k => ¬ z.val p = x.val p) =
          Finset.univ.filter (fun p : Fin k => x.val p ≠ z.val p) := by
        ext p
        simp [eq_comm]
      rw [hflip, hnb z hz, Finset.card_univ, Fintype.card_fin] at hsplit
      omega
    rw [Finset.sum_congr rfl hz, Finset.sum_const, smul_eq_mul]
  have htotal := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
    (fun p _ => hcoord p)
  rw [Finset.sum_add_distrib, hagree, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at htotal
  rw [sum_unique_roots_eq_sum, Nat.mul_comm (k - 1), Nat.add_comm]
  exact htotal

/-- A clique has no cross-collisions: no exterior vertex is reached along two
coordinates. -/
lemma cross_collisions_eq_zero_of_clique (A : Finset (ArrVertex n k))
    (hcl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → arr_adjacent x y) :
    cross_collisions A = 0 := by
  classical
  rw [cross_collisions_eq_sum]
  refine Finset.sum_eq_zero (fun w _ => ?_)
  suffices h : mult A w ≤ 1 by omega
  unfold mult
  refine Finset.card_le_one.mpr (fun p hp q hq => ?_)
  by_contra hpq
  simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  obtain ⟨hwA, u, hu, hdu⟩ := hp
  obtain ⟨-, v, hv, hdv⟩ := hq
  have hup : ∀ r, r ≠ p → w.val r = u.val r := fun r hr => congrFun hdu ⟨r, hr⟩
  have hvq : ∀ r, r ≠ q → w.val r = v.val r := fun r hr => congrFun hdv ⟨r, hr⟩
  have hwp : w.val p ≠ u.val p := by
    intro h
    have : w = u := by
      apply Subtype.ext
      funext r
      by_cases hr : r = p
      · rw [hr]; exact h
      · exact hup r hr
    exact hwA (this ▸ hu)
  have hwq : w.val q ≠ v.val q := by
    intro h
    have : w = v := by
      apply Subtype.ext
      funext r
      by_cases hr : r = q
      · rw [hr]; exact h
      · exact hvq r hr
    exact hwA (this ▸ hv)
  have huv : u ≠ v := by
    intro h
    exact hwp (by rw [h]; exact hvq p hpq)
  have hadj := hcl u hu v hv huv
  have hp_mem : p ∈ Finset.univ.filter (fun r : Fin k => u.val r ≠ v.val r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hwp ((hvq p hpq).trans h.symm)⟩
  have hq_mem : q ∈ Finset.univ.filter (fun r : Fin k => u.val r ≠ v.val r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun h => hwq ((hup q (Ne.symm hpq)).trans h)⟩
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hadj
  rw [hc, Finset.mem_singleton] at hp_mem hq_mem
  exact hpq (hp_mem.trans hq_mem.symm)

/-- Lower bound for the boundary of a set with minimum degree `h`. -/
theorem restricted_nbr_card_ge {m : ℕ} (j h Q : ℕ)
    (hm : 10 * ((j + 3) + (j + 2) * h) ≤ m)
    (hQ : ∀ q : ℕ, 3 * q ^ (j + 2) ≤ 2 ^ (j + 1) * ((j + 3) + (j + 2) * h) ^ (j + 3) → q ≤ Q)
    (hQm : Q * (((j + 3) + (j + 2) * h) + (j + 2)) ≤ m)
    (A : Finset (ArrVertex (m + j + 3) (j + 3)))
    (hne : A.Nonempty)
    (hhalf : 2 * A.card ≤ Fintype.card (ArrVertex (m + j + 3) (j + 3)))
    (hdeg : ∀ x ∈ A, h ≤ (A.filter (fun z => arr_adjacent x z)).card) :
    (m + 1) * ((j + 3) + (j + 2) * h) ≤ (nbr A).card + (j + 3) * (h + 1) := by
  classical
  set B := (j + 3) + (j + 2) * h with hBdef
  by_contra hcon
  have hlt : (nbr A).card < (m + 1) * B := by omega
  have hF : 10 * (nbr A).card < (m + 1) * m := by
    calc 10 * (nbr A).card < 10 * ((m + 1) * B) := by omega
      _ = (m + 1) * (10 * B) := by ring
      _ ≤ (m + 1) * m := Nat.mul_le_mul_left _ hm
  have hcap := size_cap (m := m) (j + 1) (nbr A).card hF A hhalf le_rfl
  have hRQ : A.card ≤ Q := by
    apply hQ
    have hpow : (nbr A).card ^ (j + 3) ≤ (m + 1) ^ (j + 3) * B ^ (j + 3) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (Nat.le_of_lt hlt) _
    have h' : (m + 1) ^ (j + 3) * (3 * A.card ^ (j + 2)) ≤
        (m + 1) ^ (j + 3) * (2 ^ (j + 1) * B ^ (j + 3)) := by
      calc (m + 1) ^ (j + 3) * (3 * A.card ^ (j + 2))
          = 3 * (m + 1) ^ (j + 3) * A.card ^ (j + 2) := by ring
        _ ≤ 2 ^ (j + 1) * (nbr A).card ^ (j + 3) := hcap
        _ ≤ 2 ^ (j + 1) * ((m + 1) ^ (j + 3) * B ^ (j + 3)) := Nat.mul_le_mul_left _ hpow
        _ = (m + 1) ^ (j + 3) * (2 ^ (j + 1) * B ^ (j + 3)) := by ring
    exact Nat.le_of_mul_le_mul_left h' (by positivity)
  have hRm : A.card ≤ m :=
    le_trans hRQ (le_trans (Nat.le_mul_of_pos_right Q (by omega)) hQm)
  have hUR := sum_unique_roots_le_rk A.card A rfl
  obtain ⟨x0, hx0⟩ := hne
  have hkU : j + 3 ≤ sum_unique_roots A :=
    le_trans (Nat.le_add_right _ _) (degree_root_bound A x0 hx0)
  have hid := score_identity A rfl (show j + 3 ≤ m + j + 3 by omega)
  rw [show m + j + 3 - (j + 3) = m by omega, ← card_nbr] at hid
  -- `(nbr A).card + (j+3)R + X = (m+1)U`
  have hsum : (nbr A).card + cross_collisions A + (j + 3) * A.card =
      (m + 1) * sum_unique_roots A := by
    zify [hUR] at hid ⊢
    linear_combination hid
  by_cases hU : B + (j + 1) ≤ sum_unique_roots A
  · have hX := collision_volume_bound A ⟨x0, hx0⟩
    rw [show j + 3 - 1 = j + 2 by omega] at hX
    have hX' : cross_collisions A ≤ A.card * (sum_unique_roots A - (j + 3)) := by
      refine Nat.le_of_mul_le_mul_left (le_trans hX ?_) (show 0 < j + 3 by omega)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    apply hcon
    have hQB : Q * (B + (j + 1)) ≤ m := le_trans (Nat.mul_le_mul_left _ (by omega)) hQm
    zify [hkU] at hX' hsum hU hRQ hRm hQB ⊢
    have h1 := mul_le_mul_of_nonneg_left hU
      (show (0 : ℤ) ≤ (m : ℤ) + 1 - (A.card : ℤ) by omega)
    have h2 := mul_le_mul_of_nonneg_right hRQ
      (show (0 : ℤ) ≤ (B : ℤ) + ((j : ℤ) + 1) by positivity)
    have h3 : (m : ℤ) ≤ ((m : ℤ) + 1) * ((j : ℤ) + 1) := by
      nlinarith [show (0 : ℤ) ≤ (j : ℤ) by positivity, show (0 : ℤ) ≤ (m : ℤ) by positivity]
    have h4 : (0 : ℤ) ≤ ((j : ℤ) + 3) * ((h : ℤ) + 1) := by positivity
    nlinarith
  · have hcl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → arr_adjacent x y := by
      intro x hx y hy hxy
      by_contra hna
      have hgap := root_gap_of_nonadjacent A x y h hx hy hxy hna (hdeg x hx)
      rw [show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega] at hgap
      omega
    have hfull : A.filter (fun z => arr_adjacent x0 z) = A.erase x0 := by
      ext z
      rw [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hz, hadj⟩
        refine ⟨fun hzx => ?_, hz⟩
        rw [hzx] at hadj
        simp [arr_adjacent] at hadj
      · rintro ⟨hzx, hz⟩
        exact ⟨hz, hcl x0 hx0 z hz (Ne.symm hzx)⟩
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨x0, hx0⟩
    have hlow : h + 1 ≤ A.card := by
      have := hdeg x0 hx0
      rw [hfull, Finset.card_erase_of_mem hx0] at this
      omega
    have hR : A.card = h + 1 := by
      by_contra hR
      have hd := degree_root_bound A x0 hx0
      rw [hfull, Finset.card_erase_of_mem hx0, show j + 3 - 1 = j + 2 by omega] at hd
      have hmono : (j + 2) * (h + 1) ≤ (j + 2) * (A.card - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmono
      omega
    have hBU : B ≤ sum_unique_roots A := by
      have hd := degree_root_bound A x0 hx0
      rw [show j + 3 - 1 = j + 2 by omega] at hd
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hdeg x0 hx0)) _) hd
    have hmul := Nat.mul_le_mul_left (m + 1) hBU
    rw [cross_collisions_eq_zero_of_clique A hcl, hR] at hsum
    omega

end Arrangement.LinearSlack
