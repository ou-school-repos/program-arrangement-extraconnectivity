import Arrangement.HullK2

/-!
# Exact rectangle counting for `k = 2`

For `W ⊆ A(n,2)` with coordinate projections `P0`, `P1`:
`Σ_p |π_p W| = |P0| + |P1|` and `X(W) + |W|` equals the number of off-diagonal
cells of the rectangle `P0 × P1`.  This is the exact (not just inequality)
form behind the `k = 2` hull.
-/

namespace Arrangement

open Finset

private abbrev p0 : Fin 2 := 0
private abbrev p1 : Fin 2 := 1

theorem k2_roots_and_grid {n : ℕ} (W : Finset (ArrVertex n 2)) :
    sum_unique_roots W =
      (W.image (fun v => v.1 (0 : Fin 2))).card + (W.image (fun v => v.1 (1 : Fin 2))).card ∧
    cross_collisions W + W.card =
      (Finset.univ.filter (fun w : ArrVertex n 2 =>
        w.1 (0 : Fin 2) ∈ W.image (fun v => v.1 (0 : Fin 2)) ∧
        w.1 (1 : Fin 2) ∈ W.image (fun v => v.1 (1 : Fin 2)))).card := by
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
  refine ⟨?_, ?_⟩
  · rw [hroots]
  · rw [hXeq, hinter_eq]
    have hsd := Finset.card_sdiff_add_card_eq_card hWsub
    omega

end Arrangement
