import Arrangement.EdgeSmallProfile
import Arrangement.RootedLayerGraph
import Arrangement.RootedLayerShadow3

set_option autoImplicit false

/-!
# Outside-root layer-one line-mates in `A(9,4)`

Let `r` be a root outside a set `Q` of words in `A(9,4)`.  The neighbours of
`r` split into four coordinate lines of five vertices each.  If `d_p` of the
vertices on line `p` lie in `Q`, then every other vertex on that line is an
external boundary neighbour of `Q`; in particular an occupied line contributes
`5 - d_p` layer-one boundary vertices.

These line-mates are disjoint across the four coordinates and all lie in the
external boundary of `Q`, giving the first-layer bonus used by the rooted
outside-pool bound.
-/

namespace Arrangement.A105Outside

open Finset

/-- The coordinate line through `r` in coordinate `p`. -/
def lineThrough (r : ArrVertex 9 4) (p : Fin 4) : Finset (ArrVertex 9 4) :=
  Finset.univ.filter fun v => ∀ q : Fin 4, q ≠ p → v.val q = r.val q

@[simp] lemma mem_lineThrough (r : ArrVertex 9 4) (p : Fin 4)
    (v : ArrVertex 9 4) :
    v ∈ lineThrough r p ↔ ∀ q : Fin 4, q ≠ p → v.val q = r.val q := by
  simp [lineThrough]

/-- The external vertex boundary of `Q` in `A(9,4)`. -/
def edgeBoundary (Q : Finset (ArrVertex 9 4)) : Finset (ArrVertex 9 4) :=
  Finset.univ.filter fun w => w ∉ Q ∧ ∃ u ∈ Q, arr_adjacent u w

lemma lineThrough_card (r : ArrVertex 9 4) (p : Fin 4) :
    (lineThrough r p).card = 6 := by
  have hk : 4 ≤ 9 := by omega
  have hupper : (lineThrough r p).card ≤ 6 := by
    have h := EdgeSmall.card_line_le (T := Finset.univ) (k := 4) (n := 9) p r hk
    simpa [lineThrough] using h
  let syms : Finset (Fin 9) :=
    Finset.univ.filter fun z => ∀ q : Fin 4, q ≠ p → r.val q ≠ z
  have hsymcard : syms.card = 6 := by
    change (Finset.univ.filter fun z : Fin 9 =>
      ∀ q : Fin 4, q ≠ p → r.val q ≠ z).card = 6
    have hset : (Finset.univ.filter fun z : Fin 9 =>
        ∀ q : Fin 4, q ≠ p → r.val q ≠ z) =
        Finset.univ \ ((Finset.univ.erase p).image r.val) := by
      ext z
      rw [mem_sdiff, mem_image]
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hz hmem
        rcases hmem with ⟨q, hq, hqz⟩
        exact hz q (by simpa using hq) hqz
      · intro hz q hq hqz
        exact hz ⟨q, by simpa using hq, hqz⟩
    have himg : (((Finset.univ.erase p : Finset (Fin 4)).image r.val)).card = 3 := by
      rw [Finset.card_image_of_injective _ r.property]
      simp
    rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, himg]
  have hlower : syms.card ≤ (lineThrough r p).card := by
    let F : Fin 9 → ArrVertex 9 4 := fun z =>
      if hz : ∀ q : Fin 4, q ≠ p → r.val q ≠ z then setCoord r p z hz else r
    refine Finset.card_le_card_of_injOn F ?_ ?_
    · intro z hz
      have hz' : ∀ q : Fin 4, q ≠ p → r.val q ≠ z := by
        simpa [syms] using hz
      have hF : F z = setCoord r p z hz' := dite_eq_left hz'
      rw [Finset.mem_coe, hF, mem_lineThrough]
      intro q hq
      rw [setCoord_val]
      simp [hq]
    · intro a ha b hb hab
      have ha' : ∀ q : Fin 4, q ≠ p → r.val q ≠ a := by
        simpa [syms] using ha
      have hb' : ∀ q : Fin 4, q ≠ p → r.val q ≠ b := by
        simpa [syms] using hb
      have hFa : F a = setCoord r p a ha' := dite_eq_left ha'
      have hFb : F b = setCoord r p b hb' := dite_eq_left hb'
      rw [hFa, hFb] at hab
      have hval := congrArg (fun v : ArrVertex 9 4 => v.val p) hab
      simpa [setCoord_val] using hval
  omega

lemma lineThrough_sdiff_card (r : ArrVertex 9 4) (p : Fin 4) :
    (lineThrough r p \ {r}).card = 5 := by
  have hr : r ∈ lineThrough r p := by
    rw [mem_lineThrough]
    intro q _
    rfl
  rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hr, lineThrough_card]

/-- **Outside-root layer-one line-mates.**  Let `d_p` be the number of points
of `Q` on the coordinate line through `r` in direction `p`, excluding `r`.
Every occupied line contributes `5 - d_p` external boundary vertices, and the
four lines are disjoint outside `r`. -/
theorem outside_root_layer_one_line_mates (r : ArrVertex 9 4)
    (Q : Finset (ArrVertex 9 4)) :
    (∑ p : Fin 4,
      if 0 < (Q ∩ (lineThrough r p \ {r})).card then
        5 - (Q ∩ (lineThrough r p \ {r})).card
      else 0)
      ≤ (edgeBoundary Q).card := by
  classical
  let L : Fin 4 → Finset (ArrVertex 9 4) := fun p => lineThrough r p \ {r}
  let d : Fin 4 → ℕ := fun p => (Q ∩ L p).card
  let B : Fin 4 → Finset (ArrVertex 9 4) := fun p =>
    if 0 < d p then L p \ Q else ∅
  have hLcard : ∀ p, (L p).card = 5 := lineThrough_sdiff_card r
  have hdiff : ∀ p, (L p \ Q).card = 5 - d p := by
    intro p
    have hsum := Finset.card_sdiff_add_card_inter (L p) Q
    have hcard : (L p).card = 5 := hLcard p
    have hinter : (L p ∩ Q).card = d p := by
      simp [d, Finset.inter_comm]
    have hle : d p ≤ 5 := by
      rw [← hcard]
      exact Finset.card_le_card Finset.inter_subset_right
    omega
  have hBsub : ∀ p, B p ⊆ edgeBoundary Q := by
    intro p x hx
    by_cases hd : 0 < d p
    · have hxLQ : x ∈ L p \ Q := by
        simpa [B, hd] using hx
      have hxL : x ∈ L p := (Finset.mem_sdiff.mp hxLQ).1
      have hxQ' : x ∉ Q := (Finset.mem_sdiff.mp hxLQ).2
      have hxLine : x ∈ lineThrough r p := (Finset.mem_sdiff.mp hxL).1
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hd
      have huQ : u ∈ Q := (Finset.mem_inter.mp hu).1
      have huL : u ∈ L p := (Finset.mem_inter.mp hu).2
      have huLine : u ∈ lineThrough r p := (Finset.mem_sdiff.mp huL).1
      have hux : arr_adjacent u x := by
        unfold arr_adjacent
        have hfilter : (Finset.univ.filter fun q : Fin 4 =>
            u.val q ≠ x.val q) = {p} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · intro hne
            by_contra hqp
            exact hne ((mem_lineThrough r p u).mp huLine q hqp |>.trans
              ((mem_lineThrough r p x).mp hxLine q hqp).symm)
          · intro hqp
            subst q
            intro heq
            have huxeq : u = x := by
              apply Subtype.ext
              funext q
              by_cases hq : q = p
              · subst q
                exact heq
              · exact ((mem_lineThrough r p u).mp huLine q hq).trans
                  ((mem_lineThrough r p x).mp hxLine q hq).symm
            exact hxQ' (by rwa [huxeq] at huQ)
        rw [hfilter]
        simp
      rw [edgeBoundary, mem_filter]
      refine ⟨mem_univ _, hxQ', u, huQ, hux⟩
    · simp [B, hd] at hx
  have hpair : ∀ p ∈ (Finset.univ : Finset (Fin 4)),
      ∀ p' ∈ (Finset.univ : Finset (Fin 4)), p ≠ p' → Disjoint (B p) (B p') := by
    intro p _ p' _ hpp'
    rw [Finset.disjoint_left]
    intro x hxp hxp'
    by_cases hdp : 0 < d p
    · have hxpLQ : x ∈ L p \ Q := by simpa [B, hdp] using hxp
      by_cases hdp' : 0 < d p'
      · have hxp'LQ : x ∈ L p' \ Q := by simpa [B, hdp'] using hxp'
        have hxL : x ∈ L p := (Finset.mem_sdiff.mp hxpLQ).1
        have hxL' : x ∈ L p' := (Finset.mem_sdiff.mp hxp'LQ).1
        have hxLine : x ∈ lineThrough r p := (Finset.mem_sdiff.mp hxL).1
        have hxLine' : x ∈ lineThrough r p' := (Finset.mem_sdiff.mp hxL').1
        have hxNeR : x ≠ r := by
          have := (Finset.mem_sdiff.mp hxL).2
          simpa using this
        apply hxNeR
        apply Subtype.ext
        funext q
        by_cases hq : q = p
        · subst q
          exact (mem_lineThrough r p' x).mp hxLine' p hpp'
        · exact (mem_lineThrough r p x).mp hxLine q hq
      · simp [B, hdp'] at hxp'
    · simp [B, hdp] at hxp
  have hsumB : (∑ p : Fin 4, (B p).card) =
      ∑ p : Fin 4, if 0 < d p then 5 - d p else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hd : 0 < d p
    · simp [B, hd, hdiff p]
    · simp [B, hd]
  calc
    (∑ p : Fin 4,
        if 0 < (Q ∩ (lineThrough r p \ {r})).card then
          5 - (Q ∩ (lineThrough r p \ {r})).card
        else 0)
        = ∑ p : Fin 4, (B p).card := hsumB.symm
    _ = (Finset.univ.biUnion B).card := by
      rw [Finset.card_biUnion hpair]
    _ ≤ (edgeBoundary Q).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hx
      exact hBsub p hxp

/-- **Layer-three boundary Bonferroni bound.**  For any `Q` and root `w` in
`A(9,4)`, if `t₂` points of `Q` lie at Hamming distance two from `w` and `t₃`
at distance three, then the layer-three external boundary of `Q` has at least
`10 t₂ - C(t₂,2) - t₃` points.  This is the boundary form of `shadow3`. -/
theorem boundary_layer3_ge (w : ArrVertex 9 4) (Q : Finset (ArrVertex 9 4)) :
    (let L2 := Finset.univ.filter fun y : ArrVertex 9 4 => dd w y = 2
     let L3 := Finset.univ.filter fun z : ArrVertex 9 4 => dd w z = 3
     10 * (Q ∩ L2).card - Nat.choose (Q ∩ L2).card 2 - (Q ∩ L3).card
       ≤ (edgeBoundary Q ∩ L3).card) := by
  classical
  let L2 : Finset (ArrVertex 9 4) :=
    Finset.univ.filter fun y => dd w y = 2
  let L3 : Finset (ArrVertex 9 4) :=
    Finset.univ.filter fun z => dd w z = 3
  let Y : Finset (ArrVertex 9 4) := Q ∩ L2
  let U : Finset (ArrVertex 9 4) := Y.biUnion (N3 w)
  have hY : ∀ y ∈ Y, dd w y = 2 := by
    intro y hy
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
  have hshadow := shadow3 w Y hY
  have hUsub : U ⊆ (Q ∩ L3) ∪ (edgeBoundary Q ∩ L3) := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.mp hz
    have hyQ : y ∈ Q := (Finset.mem_inter.mp hy).1
    have hzN3 : z ∈ N3 w y := hzy
    have hzN3' := (Finset.mem_filter.mp hzN3).2
    have hddz : dd w z = 3 := hzN3'.2
    have hzL3 : z ∈ L3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hddz⟩
    by_cases hzQ : z ∈ Q
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzQ, hzL3⟩)
    · have hzAdj : arr_adjacent y z := hzN3'.1
      have hzb : z ∈ edgeBoundary Q := by
        rw [edgeBoundary, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hzQ, y, hyQ, hzAdj⟩
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzb, hzL3⟩)
  have hUcard : U.card ≤ (Q ∩ L3).card + (edgeBoundary Q ∩ L3).card := by
    calc
      U.card ≤ ((Q ∩ L3) ∪ (edgeBoundary Q ∩ L3)).card :=
        Finset.card_le_card hUsub
      _ ≤ (Q ∩ L3).card + (edgeBoundary Q ∩ L3).card :=
        Finset.card_union_le _ _
  have h10 : Y.card * 10 ≤ U.card + Y.card.choose 2 := by
    simpa using hshadow
  change 10 * Y.card - Y.card.choose 2 - (Q ∩ L3).card
      ≤ (edgeBoundary Q ∩ L3).card
  omega

end Arrangement.A105Outside
