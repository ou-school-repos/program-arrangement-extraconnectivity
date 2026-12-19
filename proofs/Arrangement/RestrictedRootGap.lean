import Arrangement.KappaSizeCap

/-!
# Root gap for non-clique sets

`U(K_{h+1}) = k + (k−1)h`.  If `S` has a vertex `x` with at least `h` neighbours
in `S` and also a vertex `y` not adjacent to `x`, then `S` has at least `k − 2`
more roots than that.
-/

namespace Arrangement.ExtraConnectivity

open Arrangement Arrangement.StarCut Finset

variable {n k : ℕ}

theorem root_gap_of_nonadjacent (S : Finset (ArrVertex n k)) (x y : ArrVertex n k) (h : ℕ)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (hna : ¬ arr_adjacent x y)
    (hdeg : h ≤ (S.filter (fun z => arr_adjacent x z)).card) :
    k + (k - 1) * h + (k - 2) ≤ sum_unique_roots S := by
  classical
  set N := S.filter (fun z => arr_adjacent x z) with hN
  set D := Finset.univ.filter (fun q : Fin k => x.val q ≠ y.val q) with hD
  -- Coordinates where the root of `y` may coincide with a root of the star.
  set C := Finset.univ.filter (fun p : Fin k => p ∈ D ∧ D.card = 2) with hC
  have hD0 : D.card ≠ 0 := by
    intro h0
    apply hne
    apply Subtype.ext
    funext q
    by_contra hq
    have : q ∈ D := by simp [hD, hq]
    rw [Finset.card_eq_zero.mp h0] at this
    simp at this
  have hD1 : D.card ≠ 1 := fun h1 => hna h1
  have hCcard : C.card ≤ 2 := by
    by_cases h2 : D.card = 2
    · have : C ⊆ D := fun p hp => (Finset.mem_filter.mp hp).2.1
      exact h2 ▸ Finset.card_le_card this
    · have : C = ∅ := by
        rw [hC, Finset.filter_eq_empty_iff]
        exact fun p _ hp => h2 hp.2
      simp [this]
  -- The differing set of a neighbour of `x` is a singleton.
  have hnb : ∀ z ∈ N, (Finset.univ.filter (fun q : Fin k => x.val q ≠ z.val q)).card = 1 :=
    fun z hz => (Finset.mem_filter.mp hz).2
  have hcoord : ∀ p : Fin k,
      (N.filter (fun z => z.val p = x.val p)).card + 1 + (if p ∈ C then 0 else 1) ≤
        unique_roots p S := by
    intro p
    set M := N.filter (fun z => z.val p = x.val p) with hM
    have hxM : x ∉ M := by
      intro hxm
      have hxN : x ∈ N := (Finset.mem_filter.mp hxm).1
      have h1 := hnb x hxN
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
        S.image (fun v => drop_pos v p) := by
      apply Finset.image_subset_image
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hx
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
    unfold unique_roots
    by_cases hp : p ∈ C
    · rw [ite_eq_left hp, Nat.add_zero, ← hcard]
      exact Finset.card_le_card hsub
    · rw [ite_eq_right hp]
      have hnew : drop_pos y p ∉ (insert x M).image (fun v => drop_pos v p) := by
        intro hmem
        obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hmem
        set Dz := Finset.univ.filter (fun q : Fin k => x.val q ≠ z.val q) with hDz
        have hDzcard : Dz.card ≤ 1 := by
          rcases Finset.mem_insert.mp hz with hzx | hz
          · have : Dz = ∅ := by
              rw [hDz, hzx, Finset.filter_eq_empty_iff]
              exact fun q _ hq => hq rfl
            simp [this]
          · exact (hnb z (Finset.mem_filter.mp hz).1).le
        have hsubD : D ⊆ insert p Dz := by
          intro q hq
          by_cases hqp : q = p
          · exact Finset.mem_insert.mpr (Or.inl hqp)
          · apply Finset.mem_insert.mpr
            right
            have hzq : z.val q = y.val q := congrFun hzy ⟨q, hqp⟩
            have hxy : x.val q ≠ y.val q := (Finset.mem_filter.mp hq).2
            simp [hDz, hzq, hxy]
        have h2 : D.card = 2 := by
          have := (Finset.card_le_card hsubD).trans (Finset.card_insert_le p Dz)
          omega
        have hpD : p ∈ D := by
          by_contra hpD
          have : D ⊆ Dz := by
            intro q hq
            rcases Finset.mem_insert.mp (hsubD hq) with rfl | hq'
            · exact absurd hq hpD
            · exact hq'
          have := Finset.card_le_card this
          omega
        exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpD, h2⟩)
      have hsub' : insert (drop_pos y p) ((insert x M).image (fun v => drop_pos v p)) ⊆
          S.image (fun v => drop_pos v p) :=
        Finset.insert_subset (Finset.mem_image_of_mem _ hy) hsub
      have := Finset.card_le_card hsub'
      rw [Finset.card_insert_of_notMem hnew, hcard] at this
      exact this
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
  have hnew : k - 2 + k ≤ ∑ p : Fin k, (1 + (if p ∈ C then 0 else 1)) := by
    rw [Finset.sum_add_distrib]
    have hcompl : ∑ p : Fin k, (if p ∈ C then 0 else 1) = k - C.card := by
      have : ∑ p : Fin k, (if p ∈ C then 0 else 1) = (Finset.univ \ C).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.filter_notMem_eq_sdiff, Finset.sum_filter]
        exact Finset.sum_congr rfl (fun p _ => by by_cases hp : p ∈ C <;> simp [hp])
      rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ,
        Fintype.card_fin]
    rw [hcompl]
    simp
    omega
  have htotal := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
    (fun p _ => hcoord p)
  rw [sum_unique_roots_eq_sum]
  simp_rw [Nat.add_assoc] at htotal
  rw [Finset.sum_add_distrib, hagree] at htotal
  have hmul : (k - 1) * h ≤ N.card * (k - 1) := by
    rw [Nat.mul_comm N.card]
    exact Nat.mul_le_mul_left _ hdeg
  omega

end Arrangement.ExtraConnectivity
