import Arrangement.DefectCollisionHull

/-!
# Additivity of defect and collisions for symbol-disjoint sets (`k ≥ 3`)

For `k ≥ 3`, two subsets of `A(n,k)` using disjoint symbol alphabets have
disjoint vertices, disjoint coordinate roots, and disjoint coordinate
boundaries in every pair of coordinates.  Hence the root total, the defect,
and the cross-collision count are all additive on their union.

This is the exact max-plus component-additivity statement behind the finite
defect–collision hull for `k ≥ 3`.  (For `k = 2` the statement fails: two
symbol-disjoint diagonal-like pieces can cross-collide through two
coordinates, which is why the frozen hull auditor uses `--raw` for `k = 2`.)
-/

namespace Arrangement

open Finset

private lemma exists_fin_ne_ne {k : ℕ} (hk : 3 ≤ k) (p q : Fin k) :
    ∃ r : Fin k, r ≠ p ∧ r ≠ q := by
  classical
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin k)) ⊆ ({p, q} : Finset (Fin k)) := by
    intro r _
    by_cases hrp : r = p
    · simp [hrp]
    · have hrq : r = q := h r hrp
      simp [hrq]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have h2 : ({p, q} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
  omega

private lemma no_shared_symbol {n k : ℕ} {V1 V2 : Finset (ArrVertex n k)}
    (hdisj : Disjoint (usedSymbols V1) (usedSymbols V2))
    {v1 v2 : ArrVertex n k} (hv1 : v1 ∈ V1) (hv2 : v2 ∈ V2) (r : Fin k)
    (h : v1.1 r = v2.1 r) : False := by
  have h1 : v1.1 r ∈ usedSymbols V1 := by
    rw [mem_usedSymbols]
    exact ⟨v1, hv1, r, rfl⟩
  have h2 : v2.1 r ∈ usedSymbols V2 := by
    rw [mem_usedSymbols]
    exact ⟨v2, hv2, r, rfl⟩
  rw [h] at h1
  exact (Finset.disjoint_left.mp hdisj) h1 h2

private lemma coord_boundary_disjoint_cross {n k : ℕ} (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hdisj : Disjoint (usedSymbols V1) (usedSymbols V2))
    (p q : Fin k) : Disjoint (coord_boundary V1 p) (coord_boundary V2 q) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
  obtain ⟨-, v1, hv1, hdrop1⟩ := hw1
  obtain ⟨-, v2, hv2, hdrop2⟩ := hw2
  obtain ⟨r, hrp, hrq⟩ := exists_fin_ne_ne hk p q
  have e1 : w.1 r = v1.1 r := by
    have := congrFun hdrop1 ⟨r, hrp⟩
    simpa [drop_pos] using this
  have e2 : w.1 r = v2.1 r := by
    have := congrFun hdrop2 ⟨r, hrq⟩
    simpa [drop_pos] using this
  exact no_shared_symbol hdisj hv1 hv2 r (e1.symm.trans e2)

private lemma coord_boundary_union_eq {n k : ℕ} (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hdisj : Disjoint (usedSymbols V1) (usedSymbols V2)) (p : Fin k) :
    coord_boundary (V1 ∪ V2) p =
      coord_boundary V1 p ∪ coord_boundary V2 p := by
  classical
  ext w
  simp only [coord_boundary, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨hwU, v, hvU, hdrop⟩
    have hw1 : w ∉ V1 := fun h => hwU (Or.inl h)
    have hw2 : w ∉ V2 := fun h => hwU (Or.inr h)
    rcases hvU with hv1 | hv2
    · exact Or.inl ⟨hw1, v, hv1, hdrop⟩
    · exact Or.inr ⟨hw2, v, hv2, hdrop⟩
  · rintro (⟨hw1, v1, hv1, hdrop⟩ | ⟨hw2, v2, hv2, hdrop⟩)
    · have hw2 : w ∉ V2 := by
        intro hwv2
        obtain ⟨r, hrp, -⟩ := exists_fin_ne_ne hk p p
        have e : w.1 r = v1.1 r := by
          have := congrFun hdrop ⟨r, hrp⟩
          simpa [drop_pos] using this
        exact no_shared_symbol hdisj hv1 hwv2 r e.symm
      exact ⟨fun h => by
        rcases h with h1 | h2
        · exact hw1 h1
        · exact hw2 h2, v1, Or.inl hv1, hdrop⟩
    · have hw1 : w ∉ V1 := by
        intro hwv1
        obtain ⟨r, hrp, -⟩ := exists_fin_ne_ne hk p p
        have e : w.1 r = v2.1 r := by
          have := congrFun hdrop ⟨r, hrp⟩
          simpa [drop_pos] using this
        exact no_shared_symbol hdisj hwv1 hv2 r e
      exact ⟨fun h => by
        rcases h with h1 | h2
        · exact hw1 h1
        · exact hw2 h2, v2, Or.inr hv2, hdrop⟩

private lemma unique_roots_union_eq {n k : ℕ} (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hdisj : Disjoint (usedSymbols V1) (usedSymbols V2)) (p : Fin k) :
    unique_roots p (V1 ∪ V2) = unique_roots p V1 + unique_roots p V2 := by
  classical
  unfold unique_roots
  rw [Finset.image_union]
  rw [Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  rcases Finset.mem_image.mp hr1 with ⟨v1, hv1, hv1r⟩
  rcases Finset.mem_image.mp hr2 with ⟨v2, hv2, hv2r⟩
  obtain ⟨q, hqp, -⟩ := exists_fin_ne_ne hk p p
  have e : v1.1 q = v2.1 q := by
    have h1 := congrFun (hv1r.trans hv2r.symm) ⟨q, hqp⟩
    simpa [drop_pos] using h1
  exact no_shared_symbol hdisj hv1 hv2 q e

private lemma sum_unique_roots_union_eq {n k : ℕ} (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hdisj : Disjoint (usedSymbols V1) (usedSymbols V2)) :
    sum_unique_roots (V1 ∪ V2) =
      sum_unique_roots V1 + sum_unique_roots V2 := by
  have hsum : ∀ V : Finset (ArrVertex n k),
      sum_unique_roots V = ∑ p : Fin k, unique_roots p V := by
    intro V
    simp [sum_unique_roots, Finset.sum]
  rw [hsum, hsum, hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  exact unique_roots_union_eq hk hdisj p

private lemma total_coord_edges_union_eq {n k : ℕ} (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hdisj : Disjoint (usedSymbols V1) (usedSymbols V2)) :
    total_coord_edges (V1 ∪ V2) =
      total_coord_edges V1 + total_coord_edges V2 := by
  unfold total_coord_edges
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [coord_boundary_union_eq hk hdisj p,
    Finset.card_union_of_disjoint (coord_boundary_disjoint_cross hk hdisj p p)]

private lemma mult_union_eq {n k : ℕ} (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hdisj : Disjoint (usedSymbols V1) (usedSymbols V2)) (w : ArrVertex n k) :
    mult (V1 ∪ V2) w = mult V1 w + mult V2 w := by
  classical
  unfold mult
  have hset : (Finset.univ.filter
      (fun p => w ∈ coord_boundary (V1 ∪ V2) p)) =
      (Finset.univ.filter (fun p => w ∈ coord_boundary V1 p)) ∪
        (Finset.univ.filter (fun p => w ∈ coord_boundary V2 p)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      coord_boundary_union_eq hk hdisj p]

  rw [hset, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
  exact (Finset.disjoint_left.mp
    (coord_boundary_disjoint_cross hk hdisj p p)) hp1 hp2

private lemma mult_not_both_pos {n k : ℕ} (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hdisj : Disjoint (usedSymbols V1) (usedSymbols V2)) (w : ArrVertex n k) :
    mult V1 w = 0 ∨ mult V2 w = 0 := by
  classical
  by_contra h
  push Not at h
  have hpos1 : 0 < mult V1 w := Nat.pos_of_ne_zero h.1
  have hpos2 : 0 < mult V2 w := Nat.pos_of_ne_zero h.2
  unfold mult at hpos1 hpos2
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos1
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  exact (Finset.disjoint_left.mp
    (coord_boundary_disjoint_cross hk hdisj p q)) hp hq

private lemma cross_collisions_union_eq {n k : ℕ} (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hdisj : Disjoint (usedSymbols V1) (usedSymbols V2)) :
    cross_collisions (V1 ∪ V2) = cross_collisions V1 + cross_collisions V2 := by
  rw [cross_collisions_eq_sum, cross_collisions_eq_sum, cross_collisions_eq_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [mult_union_eq hk hdisj w]
  rcases mult_not_both_pos hk hdisj w with h | h
  · rw [h]
    simp
  · rw [h]
    simp

/-- **Symbol-disjoint additivity (`k ≥ 3`).**  If two subsets of `A(n,k)` use
disjoint symbol alphabets, then their union has additive root total, additive
cross-collision count, and additive defect. -/
theorem symbol_disjoint_additive {n k : ℕ} (hk : 3 ≤ k)
    {V1 V2 : Finset (ArrVertex n k)}
    (hdisj : Disjoint (usedSymbols V1) (usedSymbols V2)) :
    sum_unique_roots (V1 ∪ V2) =
        sum_unique_roots V1 + sum_unique_roots V2 ∧
      cross_collisions (V1 ∪ V2) =
        cross_collisions V1 + cross_collisions V2 ∧
      (V1 ∪ V2).card = V1.card + V2.card ∧
      DefectVal (V1.card + V2.card) (V1 ∪ V2) =
        DefectVal V1.card V1 + DefectVal V2.card V2 := by
  have hVdisj : Disjoint V1 V2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    let r : Fin k := ⟨0, by omega⟩
    have h1 : v.1 r ∈ usedSymbols V1 := by
      rw [mem_usedSymbols]; exact ⟨v, hv1, r, rfl⟩
    have h2 : v.1 r ∈ usedSymbols V2 := by
      rw [mem_usedSymbols]; exact ⟨v, hv2, r, rfl⟩
    exact (Finset.disjoint_left.mp hdisj) h1 h2
  have hcard : (V1 ∪ V2).card = V1.card + V2.card :=
    Finset.card_union_of_disjoint hVdisj
  have hroots := sum_unique_roots_union_eq hk hdisj
  have hcross := cross_collisions_union_eq hk hdisj
  refine ⟨hroots, hcross, hcard, ?_⟩
  unfold DefectVal
  rw [hroots]
  have hmul : (V1.card + V2.card) * k = V1.card * k + V2.card * k :=
    Nat.add_mul _ _ _
  rw [hmul]
  have hUle1 := sum_unique_roots_le_rk V1.card V1 rfl
  have hUle2 := sum_unique_roots_le_rk V2.card V2 rfl
  omega

end Arrangement
