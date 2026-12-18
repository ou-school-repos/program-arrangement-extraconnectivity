import Arrangement.DefectCollisionHull

/-!
# The square-volume slope threshold for `k = 2`

The two coordinate projections turn cross-collisions into a rectangle count.
This gives an exact square-volume slope threshold without enumerating the
intermediate defect values.
-/

namespace Arrangement

open Finset

private abbrev p0 : Fin 2 := 0
private abbrev p1 : Fin 2 := 1

private def mkVertex2 {n : ℕ} (x y : Fin n) (hxy : x ≠ y) : ArrVertex n 2 :=
  ⟨fun r => if r.1 = 0 then x else y, by
    intro a b hab
    apply Fin.ext
    have ha : a.1 < 2 := a.2
    have hb : b.1 < 2 := b.2
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · omega
    · simp [ha0, hb0] at hab
      exact False.elim (hxy hab)
    · simp [ha0, hb0] at hab
      exact False.elim (hxy hab.symm)
    · omega⟩

/-- In `A(n,2)`, the two projection rectangles control collisions and volume:
`4X + 4|W| ≤ (sum of the two projection sizes)^2`. -/
theorem four_mul_collisions_add_card_le_sq_roots_k2 {n : ℕ}
    (W : Finset (ArrVertex n 2)) :
    4 * cross_collisions W + 4 * W.card ≤
      sum_unique_roots W * sum_unique_roots W := by
  classical
  have hp01 : p0 ≠ p1 := by decide
  have huniv2 : (Finset.univ : Finset (Fin 2)) = {p0, p1} := by decide
  let P0 : Finset (Fin n) := W.image (fun v => v.1 p0)
  let P1 : Finset (Fin n) := W.image (fun v => v.1 p1)
  have hdrop0 : ∀ u v : ArrVertex n 2,
      drop_pos u p0 = drop_pos v p0 ↔ u.1 p1 = v.1 p1 := by
    intro u v
    constructor
    · intro hd
      exact congrFun hd ⟨p1, hp01.symm⟩
    · intro h1
      funext ⟨r, hr⟩
      have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h)
      have hr1 : r = p1 := Fin.ext (by dsimp [p0, p1]; omega)
      subst hr1
      exact h1
  have hdrop1 : ∀ u v : ArrVertex n 2,
      drop_pos u p1 = drop_pos v p1 ↔ u.1 p0 = v.1 p0 := by
    intro u v
    constructor
    · intro hd
      exact congrFun hd ⟨p0, hp01⟩
    · intro h0
      funext ⟨r, hr⟩
      have hr1 : r.1 ≠ 1 := fun h => hr (Fin.ext h)
      have hr0 : r = p0 := Fin.ext (by dsimp [p0, p1]; omega)
      subst hr0
      exact h0
  have hur0 : unique_roots p0 W = P1.card := by
    unfold unique_roots
    let eval1 : ({x : Fin 2 // x ≠ p0} → Fin n) → Fin n :=
      fun g => g ⟨p1, hp01.symm⟩
    have hinj : Function.Injective eval1 := by
      intro g₁ g₂ heq
      funext ⟨r, hr⟩
      have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h)
      have hsub : (⟨r, hr⟩ : {x : Fin 2 // x ≠ p0}) = ⟨p1, hp01.symm⟩ :=
        Subtype.ext (Fin.ext (by dsimp [p0, p1]; omega))
      rw [hsub]
      exact heq
    have himg : (W.image (fun v => drop_pos v p0)).image eval1 = P1 := by
      rw [Finset.image_image]
      rfl
    rw [← himg, Finset.card_image_of_injective _ hinj]
  have hur1 : unique_roots p1 W = P0.card := by
    unfold unique_roots
    let eval0 : ({x : Fin 2 // x ≠ p1} → Fin n) → Fin n :=
      fun g => g ⟨p0, hp01⟩
    have hinj : Function.Injective eval0 := by
      intro g₁ g₂ heq
      funext ⟨r, hr⟩
      have hr1 : r.1 ≠ 1 := fun h => hr (Fin.ext h)
      have hsub : (⟨r, hr⟩ : {x : Fin 2 // x ≠ p1}) = ⟨p0, hp01⟩ :=
        Subtype.ext (Fin.ext (by dsimp [p0, p1]; omega))
      rw [hsub]
      exact heq
    have himg : (W.image (fun v => drop_pos v p1)).image eval0 = P0 := by
      rw [Finset.image_image]
      rfl
    rw [← himg, Finset.card_image_of_injective _ hinj]
  have hroots : sum_unique_roots W = P0.card + P1.card := by
    have hsum : sum_unique_roots W = ∑ p : Fin 2, unique_roots p W := by
      simp [sum_unique_roots, Finset.sum]
    rw [hsum]
    change ∑ p ∈ (Finset.univ : Finset (Fin 2)), unique_roots p W = _
    rw [huniv2, Finset.sum_pair hp01, hur0, hur1, Nat.add_comm]
  have hXeq : cross_collisions W =
      (coord_boundary W p0 ∩ coord_boundary W p1).card := by
    have htot : total_coord_edges W =
        (coord_boundary W p0).card + (coord_boundary W p1).card := by
      unfold total_coord_edges
      rw [huniv2, Finset.sum_pair hp01]
    have hext : external_neighbors W =
        (coord_boundary W p0 ∪ coord_boundary W p1).card := by
      rw [external_neighbors_eq_coord_union, huniv2]
      simp
    have hunion := Finset.card_union_add_card_inter
      (coord_boundary W p0) (coord_boundary W p1)
    unfold cross_collisions
    omega
  let Grid : Finset (ArrVertex n 2) :=
    Finset.univ.filter (fun w => w.1 p0 ∈ P0 ∧ w.1 p1 ∈ P1)
  have hinter_eq : coord_boundary W p0 ∩ coord_boundary W p1 = Grid \ W := by
    ext w
    simp only [Finset.mem_inter, coord_boundary, Grid, P0, P1,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hwW, v, hv, hdv⟩, ⟨-, u, hu, hdu⟩⟩
      exact ⟨⟨⟨u, hu, ((hdrop1 w u).1 hdu).symm⟩,
              ⟨v, hv, ((hdrop0 w v).1 hdv).symm⟩⟩, hwW⟩
    · rintro ⟨⟨⟨u, hu, hu0⟩, ⟨v, hv, hv1⟩⟩, hwW⟩
      exact ⟨⟨hwW, v, hv, (hdrop0 w v).2 hv1.symm⟩,
             ⟨hwW, u, hu, (hdrop1 w u).2 hu0.symm⟩⟩
  have hWsub : W ⊆ Grid := by
    intro v hv
    simp only [Grid, P0, P1, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.mem_image_of_mem _ hv, Finset.mem_image_of_mem _ hv⟩
  have hGrid_le : Grid.card ≤ P0.card * P1.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun w => (w.1 p0, w.1 p1)) ?_ ?_
    · intro w hw
      have h := (Finset.mem_filter.mp hw).2
      exact Finset.mem_product.mpr h
    · intro w₁ _ w₂ _ heq
      apply Subtype.ext
      funext r
      have hr : r.1 < 2 := r.2
      by_cases hr0 : r.1 = 0
      · have : r = p0 := Fin.ext hr0
        subst this
        exact congrArg Prod.fst heq
      · have : r = p1 := Fin.ext (by dsimp [p0, p1]; omega)
        subst this
        exact congrArg Prod.snd heq
  have hXW : cross_collisions W + W.card ≤ P0.card * P1.card := by
    rw [hXeq, hinter_eq]
    have hsd := Finset.card_sdiff_add_card_eq_card hWsub
    omega
  rw [hroots]
  nlinarith [hXW, sq_nonneg ((P0.card : ℤ) - (P1.card : ℤ))]

private lemma a_sq_root_lower {a : ℕ} (ha : 2 ≤ a) :
    2 * a ≤ 2 * a * a - a * a := by
  have hsub : 2 * a * a - a * a = a * a := by
    have h : 2 * a * a = a * a + a * a := by ring
    omega
  rw [hsub]
  calc 2 * a = a * 2 := Nat.mul_comm 2 a
    _ ≤ a * a := Nat.mul_le_mul_left a ha

/-- **Exact top defect at `k = 2` square volume.** For `a ≥ 2`,
the maximum defect is `2a² − 2a`. -/
theorem maxRealizedDefect_two_sq {a : ℕ} (ha : 2 ≤ a) :
    maxRealizedDefect 2 (a * a) = 2 * (a * a) - 2 * a := by
  classical
  set R := a * a
  have hp01 : p0 ≠ p1 := by decide
  have huniv2 : (Finset.univ : Finset (Fin 2)) = {p0, p1} := by decide
  let boxV : Fin a × Fin a → ArrVertex (2 * R) 2 := fun ij =>
    mkVertex2
      ⟨2 * ij.1.1, by
        have : ij.1.1 < a := ij.1.2
        have hle : a ≤ R := Nat.le_mul_self a
        dsimp [R]
        omega⟩
      ⟨2 * ij.2.1 + 1, by
        have : ij.2.1 < a := ij.2.2
        have hle : a ≤ R := Nat.le_mul_self a
        dsimp [R]
        omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have hbox_inj : Function.Injective boxV := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have h0 := congrArg Fin.val (congrFun (congrArg Subtype.val heq) p0)
    have h1 := congrArg Fin.val (congrFun (congrArg Subtype.val heq) p1)
    apply Prod.ext <;> apply Fin.ext
    · simp [boxV, mkVertex2] at h0
      omega
    · simp [boxV, mkVertex2] at h1
      omega
  let B : Finset (ArrVertex (2 * R) 2) := Finset.univ.image boxV
  have hBcard : B.card = R := by
    dsimp [B, R]
    rw [Finset.card_image_of_injective _ hbox_inj,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hBroots : sum_unique_roots B ≤ 2 * a := by
    have hsum : sum_unique_roots B = ∑ p : Fin 2, unique_roots p B := by
      simp [sum_unique_roots, Finset.sum]
    have hur0 : unique_roots p0 B ≤ a := by
      unfold unique_roots
      let f0 : Fin a → ({x : Fin 2 // x ≠ p0} → Fin (2 * R)) :=
        fun j _ => ⟨2 * j.1 + 1, by
          have hj := j.2
          have hle : a ≤ R := Nat.le_mul_self a
          dsimp [R]
          omega⟩
      have hsub : B.image (fun v => drop_pos v p0) ⊆ Finset.univ.image f0 := by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.mp hv
        refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
        funext ⟨r, hr⟩
        apply Fin.ext
        have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h)
        dsimp [f0, drop_pos, boxV, mkVertex2]
        simp [hr0]
      exact (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by simp))
    have hur1 : unique_roots p1 B ≤ a := by
      unfold unique_roots
      let f1 : Fin a → ({x : Fin 2 // x ≠ p1} → Fin (2 * R)) :=
        fun i _ => ⟨2 * i.1, by
          have hi := i.2
          have hle : a ≤ R := Nat.le_mul_self a
          dsimp [R]
          omega⟩
      have hsub : B.image (fun v => drop_pos v p1) ⊆ Finset.univ.image f1 := by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.mp hv
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        funext ⟨r, hr⟩
        have hr1 : r.1 ≠ 1 := fun h => hr (Fin.ext h)
        have hr0 : r.1 = 0 := by have := r.2; omega
        dsimp [f1, drop_pos, boxV, mkVertex2]
        simp [hr0]
      exact (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by simp))
    rw [hsum]
    change ∑ p ∈ (Finset.univ : Finset (Fin 2)), unique_roots p B ≤ _
    rw [huniv2, Finset.sum_pair hp01]
    omega
  have hU_lower : ∀ W : Finset (ArrVertex (2 * R) 2), W.card = R →
      2 * a ≤ sum_unique_roots W := by
    intro W hW
    have h4 := four_mul_collisions_add_card_le_sq_roots_k2 W
    rw [hW] at h4
    dsimp [R] at h4 ⊢
    nlinarith
  have hDmax_eq : maxRealizedDefect 2 R = 2 * R - 2 * a := by
    apply le_antisymm
    · unfold maxRealizedDefect
      rw [Finset.sup_le_iff]
      intro W hW
      have hWcard : W.card = R := (Finset.mem_filter.mp hW).2
      have hU := hU_lower W hWcard
      unfold DefectVal
      omega
    · have hDB : 2 * R - 2 * a ≤ DefectVal R B := by
        unfold DefectVal
        omega
      exact le_trans hDB (maxRealizedDefect_upper B hBcard)
  simpa [R] using hDmax_eq

/-- **Exact maximum-defect collision count at `k = 2` square volume.** For
`a ≥ 2`, no `R`-set of defect `2a² − 2a` has any external cross-collision. -/
theorem collisionMax_two_sq {a : ℕ} (ha : 2 ≤ a) :
    collisionMax 2 (a * a) (2 * (a * a) - 2 * a) = 0 := by
  classical
  set R := a * a
  have hDmax_eq : maxRealizedDefect 2 R = 2 * R - 2 * a := by
    simpa [R] using maxRealizedDefect_two_sq ha
  have hXmax_eq : collisionMax 2 R (maxRealizedDefect 2 R) = 0 := by
    rw [hDmax_eq]
    unfold collisionMax
    apply Nat.eq_zero_of_le_zero
    rw [Finset.sup_le_iff]
    intro W hW
    have ⟨hWcard, hWdef⟩ := (Finset.mem_filter.mp hW).2
    have hUrk := sum_unique_roots_le_rk R W hWcard
    have hUrk' : sum_unique_roots W ≤ 2 * R := by
      simpa [Nat.mul_comm] using hUrk
    have haR : a ≤ R := Nat.le_mul_self a
    have hU : sum_unique_roots W = 2 * a := by
      unfold DefectVal at hWdef
      omega
    have h4 := four_mul_collisions_add_card_le_sq_roots_k2 W
    rw [hWcard, hU] at h4
    dsimp [R] at h4
    nlinarith
  have hX : collisionMax 2 R (2 * R - 2 * a) = 0 := by
    rw [← hDmax_eq]
    exact hXmax_eq
  simpa [R] using hX

/-- **Exact square-volume slope threshold at `k = 2`.** -/
theorem slopeThreshold_two_sq {a : ℕ} (ha : 2 ≤ a) :
    slopeThreshold 2 (a * a) = a * (a + 1) / 2 := by
  classical
  set R := a * a
  have hDmax_eq : maxRealizedDefect 2 R = 2 * R - 2 * a := by
    simpa [R] using maxRealizedDefect_two_sq ha
  have hXmax_eq : collisionMax 2 R (maxRealizedDefect 2 R) = 0 := by
    rw [hDmax_eq]
    simpa [R] using collisionMax_two_sq ha
  have hU_lower : ∀ W : Finset (ArrVertex (2 * R) 2), W.card = R →
      2 * a ≤ sum_unique_roots W := by
    intro W hW
    have h4 := four_mul_collisions_add_card_le_sq_roots_k2 W
    rw [hW] at h4
    dsimp [R] at h4 ⊢
    nlinarith
  set μ := a * (a + 1) / 2
  have h2μ : 2 * μ = a * (a + 1) := by
    dsimp [μ]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self a)
  apply le_antisymm
  · apply slopeThreshold_min
    intro d hd hlt
    have hXmax' : collisionMax 2 R (2 * R - 2 * a) = 0 := by
      rw [← hDmax_eq]
      exact hXmax_eq
    rw [hDmax_eq] at hlt
    rw [hDmax_eq, hXmax', Nat.zero_add]
    obtain ⟨W, hWcard, hWdef, hWX⟩ := feasibleDefect_of_mem_collisionMax hd
    rw [← hWX]
    set U := sum_unique_roots W
    have hUupper : U ≤ 2 * R := by
      simpa [U, Nat.mul_comm] using sum_unique_roots_le_rk R W hWcard
    have hUlower : 2 * a ≤ U := hU_lower W hWcard
    have hd_eq : d = 2 * R - U := by
      unfold DefectVal at hWdef
      omega
    set Δ := 2 * R - 2 * a - d
    have hUeq : U = 2 * a + Δ := by omega
    have h4 := four_mul_collisions_add_card_le_sq_roots_k2 W
    rw [hWcard] at h4
    have hUsum : U + 2 * a ≤ 2 * (a * (a + 1)) := by
      dsimp [R] at hUupper
      nlinarith
    have hmul : Δ * (U + 2 * a) ≤ Δ * (2 * (a * (a + 1))) :=
      Nat.mul_le_mul_left Δ hUsum
    have hsq : U * U = 4 * R + Δ * (U + 2 * a) := by
      dsimp [R]
      rw [hUeq]
      ring
    have h4μ : Δ * (2 * (a * (a + 1))) = 4 * (μ * Δ) := by
      rw [← h2μ]
      ring
    have hXle : 4 * cross_collisions W ≤ 4 * (μ * Δ) := by
      have h4' : 4 * cross_collisions W + 4 * R ≤ 4 * R + 4 * (μ * Δ) := by
        calc 4 * cross_collisions W + 4 * R
            ≤ U * U := h4
          _ = 4 * R + Δ * (U + 2 * a) := hsq
          _ ≤ 4 * R + Δ * (2 * (a * (a + 1))) :=
                Nat.add_le_add_left hmul _
          _ = 4 * R + 4 * (μ * Δ) := by rw [h4μ]
      omega
    exact Nat.le_of_mul_le_mul_left hXle (by decide : 0 < 4)
  · have hdiag := charging_le_top_add_slopeThreshold_mul
      (k := 2) (R := R) (by decide)
    rw [hXmax_eq, hDmax_eq, Nat.zero_add] at hdiag
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
    have hpos : 0 < 2 * R - 2 * (m + 2) := by
      apply Nat.sub_pos_of_lt
      dsimp [R]
      have h2 : 1 < m + 2 := by omega
      calc 2 * (m + 2) = 2 * (m + 2) * 1 := by ring
        _ < 2 * (m + 2) * (m + 2) :=
            Nat.mul_lt_mul_of_pos_left h2 (by omega)
        _ = 2 * ((m + 2) * (m + 2)) := by ring
    have hident : R * R - R = μ * (2 * R - 2 * (m + 2)) := by
      have h1 : 2 * R - 2 * (m + 2) = 2 * ((m + 2) * (m + 1)) := by
        dsimp [R]
        have : 2 * ((m + 2) * (m + 2)) =
            2 * ((m + 2) * (m + 1)) + 2 * (m + 2) := by ring
        omega
      have h2 : μ * (2 * ((m + 2) * (m + 1))) = R * R - R := by
        have hlhs : μ * (2 * ((m + 2) * (m + 1))) =
            (2 * μ) * ((m + 2) * (m + 1)) := by ring
        rw [hlhs, h2μ]
        dsimp [R]
        have : (m + 2) * (m + 2 + 1) * ((m + 2) * (m + 1)) +
            (m + 2) * (m + 2) =
            ((m + 2) * (m + 2)) * ((m + 2) * (m + 2)) := by ring
        omega
      rw [h1, h2]
    rw [hident] at hdiag
    exact Nat.le_of_mul_le_mul_right hdiag hpos

end Arrangement
