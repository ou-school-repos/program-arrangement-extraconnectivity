import Arrangement.BaseConnectivity
import Arrangement.EdgeNextWindow
import Arrangement.HullK2Rect
import Arrangement.SliceBasic
import Arrangement.StarCut

/-!
# A full line forces the zero-slack boundary (`k = 3`)

If `S ⊆ A(m+3,3)` has at most half of the vertices and contains a full line
(all words agreeing with one word off one coordinate), then `|∂S| ≥ 2m(m+1)`, which is the
value `(2h+3)m - h` of the restricted target at `h = m`.

Take the last coordinate (the others follow by swapping) and slice along it, `c y` being the number of words of `S` over
`y ∈ A(m+3,2)` and `L_t = {c ≥ t}`. Then `|∂S| ≥ Σ_{t=2}^{m+1} |∂L_t|`, and each
`L_t` is nonempty. Either every `|∂L_t| ≥ κ(A(m+3,2)) = 2(m+1)`, or some
`L_t` with its boundary is everything, so the projection of `S` is large.
-/

set_option autoImplicit false

namespace Arrangement.FullLine

open Arrangement Arrangement.ExtraConnectivity Arrangement.StarCut Finset
open scoped Classical

noncomputable section

/-- A nonempty set of `A(n,2)` with fewer than `κ = 2(n-2)` neighbors dominates
the whole graph. -/
lemma cover_of_boundary_lt {m : ℕ} (L : Finset (ArrVertex (m + 3) 2))
    (hne : L.Nonempty) (hlt : (boundary L).card < 2 * (m + 1)) :
    ∀ z, z ∈ L ∨ z ∈ boundary L := by
  classical
  intro z
  by_contra hz
  push Not at hz
  obtain ⟨hzL, hzB⟩ := hz
  obtain ⟨x, hx⟩ := hne
  have hxB : x ∉ boundary L := by
    simp only [boundary, mem_filter, mem_univ, true_and, not_and]
    exact fun h => absurd hx h
  -- a walk from `x` avoiding the boundary never leaves `L`
  have hstay : ∀ y, ReachIn (univ \ boundary L) x y → y ∈ L := by
    intro y hy
    induction hy with
    | refl => exact hx
    | @tail b c _ hbc ih =>
      obtain ⟨_, hc, hadj⟩ := hbc
      by_contra hcL
      exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨mem_univ _, hcL, b, ih, hadj⟩)
  have hcut : IsGExtraCut (boundary L) 0 := by
    refine ⟨⟨x, mem_sdiff.mpr ⟨mem_univ _, hxB⟩, z,
      mem_sdiff.mpr ⟨mem_univ _, hzB⟩, fun h => hzL (hstay z h)⟩, ?_⟩
    intro v hv
    refine card_pos.mpr ⟨v, ?_⟩
    unfold componentIn
    exact mem_filter.mpr ⟨hv, Relation.ReflTransGen.refl⟩
  have hG : 0 + 1 ≤ G (m + 3) := by
    have : 4 ≤ (m + 3) * (m + 3) := by nlinarith
    unfold G; omega
  have hk := kappa_le_of_isGExtraCut hcut
  rw [kappa_two_formula (by omega) hG] at hk
  have hk' := ENat.natCast_le_natCast.mp hk
  have hs : sStar (0 + 1) = 2 := by
    refine le_antisymm (sStar_min (by norm_num)) ?_
    by_contra h
    have h1 := sStar_spec (0 + 1)
    have h2 : sStar (0 + 1) ≤ 1 := by omega
    have := Nat.mul_le_mul h2 h2
    omega
  have h2 : rectBoundary (m + 3) 2 = 2 * (m + 1) := by
    simp only [rectBoundary, G]; omega
  have h3 : 2 * (m + 1) ≤ rectBoundary (m + 3) (m + 3) := by
    have hle : 2 * G (m + 3) + 2 * (m + 1) ≤ (m + 3 - 1) * (m + 3) := by
      have h4 : 4 * G (m + 3) ≤ (m + 3) * (m + 3) := by unfold G; omega
      rw [show m + 3 - 1 = m + 2 by omega]
      nlinarith [Nat.le_mul_self m]
    unfold rectBoundary; omega
  rw [hs, h2] at hk'
  have := (le_min le_rfl h3).trans hk'
  omega

section

variable {n : ℕ}

/-- The words over a two-letter prefix. -/
def line (y : ArrVertex n 2) : Finset (ArrVertex n 3) :=
  univ.filter (fun v => projLast v = y)

lemma mem_line {y : ArrVertex n 2} {v : ArrVertex n 3} : v ∈ line y ↔ projLast v = y := by
  simp [line]

lemma projLast_appendLast (w : ArrVertex n 2) (s : Fin n) (hs : Avoids s w) :
    projLast (appendLast w s hs) = w := by
  apply Subtype.ext
  funext i
  simp [projLast, appendLast]

lemma lastSym_appendLast (w : ArrVertex n 2) (s : Fin n) (hs : Avoids s w) :
    lastSym (appendLast w s hs) = s := by
  simp only [lastSym, appendLast]
  exact Fin.lastCases_last ..

lemma avoids_lastSym (v : ArrVertex n 3) : Avoids (lastSym v) (projLast v) := by
  intro i h
  have := v.2 (show v.1 i.castSucc = v.1 (Fin.last 2) from h)
  exact absurd this (Fin.castSucc_lt_last i).ne

lemma appendLast_projLast (v : ArrVertex n 3) :
    appendLast (projLast v) (lastSym v) (avoids_lastSym v) = v := by
  apply Subtype.ext
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp only [appendLast, lastSym]
    exact Fin.lastCases_last ..
  | cast j => simp [appendLast, projLast]

/-- Two words of one line are equal or adjacent. -/
lemma adjacent_of_mem_line {y : ArrVertex n 2} {u v : ArrVertex n 3}
    (hu : u ∈ line y) (hv : v ∈ line y) (huv : u ≠ v) : arr_adjacent u v := by
  apply adjacent_of_agree_off (Fin.last 2) huv
  intro r hr
  induction r using Fin.lastCases with
  | last => exact absurd rfl hr
  | cast j =>
    have h : projLast u = projLast v := (mem_line.mp hu).trans (mem_line.mp hv).symm
    exact congrFun (congrArg Subtype.val h) j

lemma card_avoiding (y : ArrVertex n 2) :
    (univ.filter (fun s => Avoids s y)).card = n - 2 := by
  have h : univ.filter (fun s => Avoids s y) = univ \ univ.image y.1 := by
    ext s; simp [Avoids]
  rw [h, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ y.2]
  simp

lemma card_line (y : ArrVertex n 2) : (line y).card = n - 2 := by
  rw [← card_avoiding y]
  refine card_bij (fun v _ => lastSym v) ?_ ?_ ?_
  · intro v hv
    exact mem_filter.mpr ⟨mem_univ _, mem_line.mp hv ▸ avoids_lastSym v⟩
  · intro u hu v hv h
    rw [← appendLast_projLast u, ← appendLast_projLast v]
    have hp : projLast u = projLast v := (mem_line.mp hu).trans (mem_line.mp hv).symm
    simp only [hp, h]
  · intro s hs
    have hs' := (mem_filter.mp hs).2
    exact ⟨appendLast y s hs', mem_line.mpr (projLast_appendLast _ _ _),
      lastSym_appendLast _ _ _⟩

variable (S : Finset (ArrVertex n 3))

/-- Number of words of `S` on the line over `y`. -/
def mult (y : ArrVertex n 2) : ℕ := (line y ∩ S).card

/-- The level set `{mult ≥ t}`. -/
def level (t : ℕ) : Finset (ArrVertex n 2) := univ.filter (fun y => t ≤ mult S y)

lemma sum_mult : ∑ y, mult S y = S.card := by
  rw [card_eq_sum_card_fiberwise (f := projLast) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun y _ => congrArg card ?_
  ext v; simp [line, and_comm]

lemma sum_fiber_boundary :
    ∑ y, (line y ∩ boundary S).card = (boundary S).card := by
  exact sum_mult (boundary S)

/-- On an occupied line every word outside `S` is a neighbor of `S`. -/
lemma vertical_le (y : ArrVertex n 2) (hy : 0 < mult S y) :
    (n - 2) - mult S y ≤ (line y ∩ boundary S).card := by
  obtain ⟨u, hu⟩ := card_pos.mp hy
  rw [mem_inter] at hu
  have hsub : line y \ S ⊆ line y ∩ boundary S := by
    intro v hv
    rw [mem_sdiff] at hv
    refine mem_inter.mpr ⟨hv.1, mem_filter.mpr ⟨mem_univ _, hv.2, u, hu.2, ?_⟩⟩
    exact adjacent_of_mem_line hu.1 hv.1 (fun h => hv.2 (h ▸ hu.2))
  have h1 := card_le_card hsub
  have h2 := card_sdiff_add_card_inter (line y) S
  rw [card_line] at h2
  unfold mult
  omega

/-- The level sets whose boundary contains `y` are charged to distinct words of
the boundary of `S` over `y`. -/
lemma levels_le_fiber (y : ArrVertex n 2) :
    ((Icc 2 (n - 2)).filter (fun t => y ∈ boundary (level S t))).card ≤
      (line y ∩ boundary S).card := by
  classical
  set T := (Icc 2 (n - 2)).filter (fun t => y ∈ boundary (level S t)) with hT
  rcases T.eq_empty_or_nonempty with h0 | hne
  · simp [h0]
  have hmem := T.max'_mem hne
  set t := T.max' hne with ht
  rw [hT, mem_filter, mem_Icc] at hmem
  obtain ⟨⟨_, htn⟩, hb⟩ := hmem
  obtain ⟨_, hyL, x, hx, hadj⟩ := mem_filter.mp hb
  have hcx : t ≤ mult S x := (mem_filter.mp hx).2
  have hcy : mult S y < t := by
    by_contra h
    exact hyL (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  have hsub : T ⊆ Icc (max (mult S y) 1 + 1) t := by
    intro s hs
    have hst : s ≤ t := T.le_max' s hs
    rw [hT, mem_filter, mem_Icc] at hs
    have hys : mult S y < s := by
      by_contra h
      exact (mem_filter.mp hs.2).2.1 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    rw [mem_Icc]; omega
  have hcard := card_le_card hsub
  rw [Nat.card_Icc] at hcard
  by_cases h0 : mult S y = 0
  swap
  · have hv := vertical_le S y (Nat.pos_of_ne_zero h0)
    have hxn : mult S x ≤ n - 2 := card_line x ▸ card_le_card inter_subset_left
    omega
  -- empty line: move the symbols of `x` across to `y`
  obtain ⟨p, hp⟩ := card_eq_one.mp hadj
  have hoff : ∀ r, r ≠ p → x.1 r = y.1 r := by
    intro r hr
    by_contra hxy
    have : r ∈ ({p} : Finset (Fin 2)) := hp ▸ mem_filter.mpr ⟨mem_univ _, hxy⟩
    exact hr (mem_singleton.mp this)
  set Sx := (line x ∩ S).image lastSym with hSx
  have hSxcard : Sx.card = mult S x := by
    refine card_image_of_injOn fun u hu v hv h => ?_
    rw [← appendLast_projLast u, ← appendLast_projLast v]
    have hp' : projLast u = projLast v :=
      (mem_line.mp (mem_inter.mp hu).1).trans (mem_line.mp (mem_inter.mp hv).1).symm
    simp only [hp', h]
  have hav : ∀ s ∈ Sx.erase (y.1 p), Avoids s x ∧ Avoids s y := by
    intro s hs
    obtain ⟨hne', hs⟩ := mem_erase.mp hs
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
    have hax : Avoids (lastSym u) x := mem_line.mp (mem_inter.mp hu).1 ▸ avoids_lastSym u
    refine ⟨hax, fun r h => ?_⟩
    by_cases hr : r = p
    · exact hne' (h.symm.trans (by rw [hr]))
    · exact hax r ((hoff r hr).trans h)
  have hinj : (Sx.erase (y.1 p)).card ≤ (line y ∩ boundary S).card := by
    have himg : (line y ∩ boundary S).image lastSym ⊇ Sx.erase (y.1 p) := by
      intro s hs
      obtain ⟨hax, hay⟩ := hav s hs
      obtain ⟨u, hu, hus⟩ := mem_image.mp (mem_erase.mp hs).2
      obtain ⟨hux, huS⟩ := mem_inter.mp hu
      have hu' : u = appendLast x s hax := by
        rw [← appendLast_projLast u]
        simp only [mem_line.mp hux, hus]
      set v := appendLast y s hay with hv
      have hvline : v ∈ line y := mem_line.mpr (projLast_appendLast _ _ _)
      have hvS : v ∉ S := by
        intro h
        have : 0 < mult S y := card_pos.mpr ⟨v, mem_inter.mpr ⟨hvline, h⟩⟩
        omega
      have huv : arr_adjacent u v := by
        refine adjacent_of_agree_off p.castSucc (fun h => hvS (h ▸ huS)) fun r hr => ?_
        rw [hu', hv]
        induction r using Fin.lastCases with
        | last =>
          simp only [appendLast]
          have hlast : ∀ (z : ArrVertex n 2) (h : Avoids s z),
              (appendLast z s h).1 (Fin.last 2) = s := fun z h => lastSym_appendLast z s h
          exact (hlast x hax).trans (hlast y hay).symm
        | cast j =>
          have hj : j ≠ p := fun h => hr (by rw [h])
          simpa [appendLast] using hoff j hj
      exact mem_image.mpr ⟨v, mem_inter.mpr ⟨hvline,
        mem_filter.mpr ⟨mem_univ _, hvS, u, huS, huv⟩⟩, lastSym_appendLast _ _ _⟩
    exact (card_le_card himg).trans card_image_le
  have := pred_card_le_card_erase (a := y.1 p) (s := Sx)
  omega

end

/-- **A full line forces the zero-slack boundary.** -/
theorem full_line_boundary {m : ℕ} (S : Finset (ArrVertex (m + 3) 3))
    (hhalf : 2 * S.card ≤ Fintype.card (ArrVertex (m + 3) 3))
    (w : ArrVertex (m + 3) 2) (hw : line w ⊆ S) :
    2 * m * (m + 1) ≤ (boundary S).card := by
  classical
  have hn : m + 3 - 2 = m + 1 := by omega
  have hwmult : mult S w = m + 1 := by
    unfold mult
    rw [inter_eq_left.mpr hw, card_line, hn]
  by_cases hA : ∀ t ∈ Icc 2 (m + 1), 2 * (m + 1) ≤ (boundary (level S t)).card
  · have hcount : ∑ t ∈ Icc 2 (m + 1), (boundary (level S t)).card =
        ∑ y, ((Icc 2 (m + 1)).filter (fun t => y ∈ boundary (level S t))).card := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← card_filter, filter_univ_mem]
    have hsum : ∑ y, ((Icc 2 (m + 1)).filter (fun t => y ∈ boundary (level S t))).card
        ≤ (boundary S).card := by
      rw [← sum_fiber_boundary S]
      refine sum_le_sum fun y _ => ?_
      have := levels_le_fiber S y
      rwa [hn] at this
    have hlow := card_nsmul_le_sum (Icc 2 (m + 1))
      (fun t => (boundary (level S t)).card) (2 * (m + 1)) hA
    rw [Nat.card_Icc, smul_eq_mul, show m + 1 + 1 - 2 = m by omega] at hlow
    calc 2 * m * (m + 1) = m * (2 * (m + 1)) := by ring
      _ ≤ _ := hlow.trans (hcount.le.trans hsum)
  · push Not at hA
    obtain ⟨t, ht, hlt⟩ := hA
    rw [mem_Icc] at ht
    have hcover := cover_of_boundary_lt (level S t)
      ⟨w, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩ hlt
    set P := univ.filter (fun y => 0 < mult S y) with hP
    have hΩ : Fintype.card (ArrVertex (m + 3) 2) = (m + 3) * (m + 2) := by
      rw [card_arrVertex_eq]
      simp [Nat.descFactorial_succ]
      ring
    have hPbig : (m + 3) * (m + 2) ≤ P.card + (2 * m + 1) := by
      have h1 : (univ : Finset (ArrVertex (m + 3) 2)) ⊆
          level S t ∪ boundary (level S t) := fun z _ => mem_union.mpr (hcover z)
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      have h3 : (level S t).card ≤ P.card := by
        refine card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _, ?_⟩
        have := (mem_filter.mp hy).2
        omega
      rw [card_univ, hΩ] at h2
      omega
    have hR : ∑ y ∈ P, mult S y = S.card := by
      rw [← sum_mult S, hP]
      exact sum_filter_of_ne fun y _ h => Nat.pos_of_ne_zero h
    have hvert : (m + 1) * P.card ≤ (boundary S).card + S.card := by
      have h1 : ∀ y ∈ P, m + 1 ≤ (line y ∩ boundary S).card + mult S y := by
        intro y hy
        have := vertical_le S y (mem_filter.mp hy).2
        omega
      have h2 := sum_le_sum h1
      rw [sum_const, smul_eq_mul, sum_add_distrib, hR] at h2
      have h3 : ∑ y ∈ P, (line y ∩ boundary S).card ≤ (boundary S).card :=
        (sum_le_sum_of_subset (subset_univ P)).trans (sum_fiber_boundary S).le
      rw [mul_comm]
      omega
    have hV : Fintype.card (ArrVertex (m + 3) 3) = (m + 3) * (m + 2) * (m + 1) := by
      rw [card_arrVertex_eq]
      simp [Nat.descFactorial_succ]
      ring
    rw [hV] at hhalf
    have hbig := Nat.mul_le_mul_left (m + 1) hPbig
    have hsq : 8 * m + 2 ≤ (m + 3) * (m + 2) := by
      rcases Nat.lt_or_ge m 3 with h | h
      · interval_cases m <;> norm_num
      · nlinarith
    have := Nat.mul_le_mul_left (m + 1) hsq
    nlinarith

/-- **A full line in any coordinate** forces the zero-slack boundary. -/
theorem full_line_boundary_coord {m : ℕ} (S : Finset (ArrVertex (m + 3) 3))
    (hhalf : 2 * S.card ≤ Fintype.card (ArrVertex (m + 3) 3))
    (p : Fin 3) (w : ArrVertex (m + 3) 3)
    (hw : ∀ v : ArrVertex (m + 3) 3, (∀ r, r ≠ p → v.1 r = w.1 r) → v ∈ S) :
    2 * m * (m + 1) ≤ (boundary S).card := by
  classical
  set e : Fin 3 ≃ Fin 3 := Equiv.swap p (Fin.last 2) with he
  set S' := S.map (permEmb e) with hS'
  have hline : line (projLast (permEmb e w)) ⊆ S' := by
    intro v hv
    refine mem_map.mpr ⟨permEmb e.symm v, hw _ fun r hr => ?_, permEmb_surj e v⟩
    have hr' : e.symm r ≠ Fin.last 2 := fun h => hr (by
      have := congrArg e h
      rwa [e.apply_symm_apply, he, Equiv.swap_apply_right] at this)
    obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hr'
    have h := congrFun (congrArg Subtype.val (mem_line.mp hv)) j
    have h' : v.1 j.castSucc = w.1 (e j.castSucc) := h
    rw [hj, e.apply_symm_apply] at h'
    exact h'
  have hbd : boundary S' = (boundary S).map (permEmb e) := by
    ext v
    obtain ⟨v, rfl⟩ : ∃ a, permEmb e a = v := ⟨_, permEmb_surj e v⟩
    rw [mem_map' (permEmb e)]
    simp only [boundary, mem_filter, mem_univ, true_and, hS', mem_map' (permEmb e)]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨u, hu, h⟩
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
      exact ⟨a, ha, (Arrangement.EdgeConnectivity.permEmb_adj e _ _).mp h⟩
    · rintro ⟨a, ha, h⟩
      exact ⟨permEmb e a, (mem_map' _).mpr ha,
        (Arrangement.EdgeConnectivity.permEmb_adj e _ _).mpr h⟩
  have h := full_line_boundary S' (by rwa [hS', card_map]) _ hline
  rwa [hbd, card_map] at h

end

end Arrangement.FullLine
