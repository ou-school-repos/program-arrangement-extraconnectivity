import Arrangement.A105SizeCap
import Arrangement.A105ProfileClosureResearch
import Arrangement.HullK2Kappa
import Arrangement.FiberCascadeResearch

/-!
# Unconditional finite heavy/light slice cascade

This module formalizes the three-level fault-resilience cascade
`A(7,2) -> A(8,3) -> A(9,4) -> A(10,5)`.  The terminal theorem bounds the
remainder outside a giant component in `A(10,5)` by `60` for every fault set
of size at most `297`.
-/

namespace Arrangement.Cascade

open Arrangement
open Arrangement.ExtraConnectivity
open Arrangement.StarCut
open Finset

noncomputable section
open Classical

variable {n k m : ℕ}

/-! ## Complement of a component -/

/-- The remainder set outside the component of `z`. -/
def remSet (F : Finset (ArrVertex n k)) (z : ArrVertex n k) : Finset (ArrVertex n k) :=
  (Finset.univ \ F) \ componentIn (Finset.univ \ F) z

lemma remSet_subset (F : Finset (ArrVertex n k)) (z : ArrVertex n k) :
    remSet F z ⊆ Finset.univ \ F :=
  Finset.sdiff_subset

lemma remSet_closed {F : Finset (ArrVertex n k)} {z : ArrVertex n k} :
    ∀ v ∈ remSet F z, ∀ w, arr_adjacent v w → w ∈ remSet F z ∨ w ∈ F := by
  intro v hv w hadj
  have hvT : v ∈ Finset.univ \ F := (Finset.mem_sdiff.mp hv).1
  have hvC : v ∉ componentIn (Finset.univ \ F) z := (Finset.mem_sdiff.mp hv).2
  by_cases hwF : w ∈ F
  · exact Or.inr hwF
  · left
    have hwT : w ∈ Finset.univ \ F := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact hwF
    have hwC : w ∉ componentIn (Finset.univ \ F) z := by
      intro hwcomp
      have hreach := (Finset.mem_filter.mp hwcomp).2
      have hvreach : ReachIn (Finset.univ \ F) z v :=
        hreach.trans (ReachIn.single hwT hvT (Arrangement.arr_adjacent_symm hadj))
      exact hvC (Finset.mem_filter.mpr ⟨hvT, hvreach⟩)
    exact Finset.mem_sdiff.mpr ⟨hwT, hwC⟩

lemma remSet_external_neighbors_le {F : Finset (ArrVertex n k)} {z : ArrVertex n k} :
    external_neighbors (remSet F z) ≤ F.card := by
  classical
  unfold external_neighbors
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨hwR, v, hvR, hadj⟩ := hw
  by_cases hwF : w ∈ F
  · exact hwF
  · exfalso
    rcases remSet_closed v hvR w hadj with h | h
    · exact hwR h
    · exact hwF h

/-! ## Slice lifting and correspondence with `A(m,k)` -/

/-- The lift of a word in `A(m,k)` to the last-coordinate slice `s` of
`A(m+1,k+1)`. -/
def liftSlice {m k : ℕ} (s : Fin (m + 1)) (v : ArrVertex m k) :
    ArrVertex (m + 1) (k + 1) :=
  appendLast (addWord s v) s (addWord_avoids s v)

lemma liftSlice_lastSym {m k : ℕ} (s : Fin (m + 1)) (v : ArrVertex m k) :
    lastSym (liftSlice s v) = s := by
  simp [liftSlice, lastSym_appendLast]

lemma liftSlice_projLast {m k : ℕ} (s : Fin (m + 1)) (v : ArrVertex m k) :
    projLast (liftSlice s v) = addWord s v := by
  simp [liftSlice, projLast_appendLast]

lemma liftSlice_injective {m k : ℕ} (s : Fin (m + 1)) :
    Function.Injective (liftSlice (k := k) s) := by
  intro u v h
  have h1 := congrArg projLast h
  rw [liftSlice_projLast, liftSlice_projLast] at h1
  apply Subtype.ext
  funext i
  have h2 := congrFun (congrArg Subtype.val h1) i
  simp only [addWord] at h2
  exact addSym_injective s h2

lemma arr_adjacent_liftSlice_iff {m k : ℕ} (s : Fin (m + 1))
    (u v : ArrVertex m k) :
    arr_adjacent (liftSlice s u) (liftSlice s v) ↔ arr_adjacent u v := by
  constructor
  · intro h
    have hl : lastSym (liftSlice s u) = lastSym (liftSlice s v) := by
      rw [liftSlice_lastSym, liftSlice_lastSym]
    have hp := arr_adjacent_projLast_of_lastSym_eq hl h
    rw [liftSlice_projLast, liftSlice_projLast] at hp
    have hiff := arr_adjacent_avoidEquiv s (addWord s u) (addWord s v)
      (addWord_avoids s u) (addWord_avoids s v)
    have := hiff.mpr hp
    simpa using this
  · intro h
    have hiff := arr_adjacent_avoidEquiv s (addWord s u) (addWord s v)
      (addWord_avoids s u) (addWord_avoids s v)
    have hp : arr_adjacent (addWord s u) (addWord s v) := by
      apply hiff.mp
      simpa using h
    exact arr_adjacent_appendLast (addWord_avoids s u) (addWord_avoids s v) hp

lemma projLast_avoids_lastSym {n k : ℕ} (v : ArrVertex n (k + 1)) :
    Avoids (lastSym v) (projLast v) :=
  avoids_iff_appendLast_projLast v

lemma liftSlice_removeWord_projLast {m k : ℕ} (s : Fin (m + 1))
    (x : ArrVertex (m + 1) (k + 1)) (hx : lastSym x = s) :
    liftSlice s (removeWord s (projLast x) (by
      rw [← hx]; exact projLast_avoids_lastSym x)) = x := by
  classical
  let hw : Avoids s (projLast x) := by rw [← hx]; exact projLast_avoids_lastSym x
  apply eq_of_projLast_eq_of_lastSym_eq
  · rw [liftSlice_projLast]
    exact addWord_removeWord s (projLast x) hw
  · rw [liftSlice_lastSym, hx]

lemma mem_liftSlice_image_iff {m k : ℕ} (s : Fin (m + 1))
    (x : ArrVertex (m + 1) (k + 1)) :
    x ∈ (Finset.univ : Finset (ArrVertex m k)).image (liftSlice s) ↔
      lastSym x = s := by
  constructor
  · intro hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hx
    exact liftSlice_lastSym s v
  · intro hx
    refine Finset.mem_image.mpr ⟨removeWord s (projLast x) ?_, Finset.mem_univ _, ?_⟩
    · rw [← hx]; exact projLast_avoids_lastSym x
    · exact liftSlice_removeWord_projLast s x hx

/-- Slice faults in `A(m,k)` corresponding to the last-coordinate slice `s`. -/
def sliceFaultSet {m k : ℕ} (s : Fin (m + 1))
    (F : Finset (ArrVertex (m + 1) (k + 1))) : Finset (ArrVertex m k) :=
  Finset.univ.filter (fun v => liftSlice s v ∈ F)

lemma sliceFaultSet_card {m k : ℕ} (s : Fin (m + 1))
    (F : Finset (ArrVertex (m + 1) (k + 1))) :
    (sliceFaultSet s F).card = (F.filter (fun v => lastSym v = s)).card := by
  classical
  refine Finset.card_bij (fun v _ => liftSlice s v) ?_ ?_ ?_
  · intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    rw [Finset.mem_filter]
    exact ⟨hv', liftSlice_lastSym s v⟩
  · intro u _ v _ h
    exact liftSlice_injective s h
  · intro w hw
    have hw' := Finset.mem_filter.mp hw
    have hlast : lastSym w = s := hw'.2
    let v := removeWord s (projLast w) (by
      rw [← hlast]; exact projLast_avoids_lastSym w)
    refine ⟨v, ?_, ?_⟩
    · simp only [sliceFaultSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have := liftSlice_removeWord_projLast s w hlast
      simpa [v, this] using hw'.1
    · exact liftSlice_removeWord_projLast s w hlast

/-- Lift of a reachable set stays reachable in the ambient slice. -/
lemma reach_liftSlice {m k : ℕ} (s : Fin (m + 1))
    {T : Finset (ArrVertex m k)} {a b : ArrVertex m k}
    (h : ReachIn T a b) :
    ReachIn ((T.image (liftSlice s)) : Finset (ArrVertex (m + 1) (k + 1)))
      (liftSlice s a) (liftSlice s b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨hb, hc, hadj⟩ := hbc
    exact ih.tail ⟨Finset.mem_image_of_mem _ hb, Finset.mem_image_of_mem _ hc,
      (arr_adjacent_liftSlice_iff s _ _).mpr hadj⟩

/-! ## Heavy-slice projection counting -/

/-- Every prefix projection in the heavy part of a closed survivor set has at
least `|L| - k` extensions into the light slices, all contained in
`F_L ∪ C_L`. -/
lemma light_extension_count_generic {m k : ℕ}
    (F C : Finset (ArrVertex (m + 1) (k + 1)))
    (hclosed : ∀ v ∈ C, ∀ w, arr_adjacent v w → w ∈ C ∨ w ∈ F)
    (H L : Finset (Fin (m + 1))) (hdisj : Disjoint H L)
    (d0 : ArrVertex (m + 1) (k + 1)) :
    let C_H := C.filter (fun v => lastSym v ∈ H)
    let P_H := C_H.image projLast
    let F_L := F.filter (fun v => lastSym v ∈ L)
    let C_L := C.filter (fun v => lastSym v ∈ L)
    P_H.card * (L.card - k) ≤ F_L.card + C_L.card := by
  classical
  intro C_H P_H F_L C_L
  let S := P_H.sigma (fun q => L \ wordSymbols q)
  have hScard : P_H.card * (L.card - k) ≤ S.card := by
    rw [Finset.card_sigma]
    calc
      P_H.card * (L.card - k) = ∑ _q ∈ P_H, (L.card - k) := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ q ∈ P_H, (L \ wordSymbols q).card := by
        apply Finset.sum_le_sum
        intro q _
        rw [Finset.card_sdiff]
        have hle : (wordSymbols q ∩ L).card ≤ k := by
          calc
            (wordSymbols q ∩ L).card ≤ (wordSymbols q).card :=
              Finset.card_le_card Finset.inter_subset_left
            _ = k := card_wordSymbols q
        omega
  let f : (Σ _q : ArrVertex (m + 1) k, Fin (m + 1)) →
      ArrVertex (m + 1) (k + 1) := fun x =>
    if h : Avoids x.2 x.1 then appendLast x.1 x.2 h else d0
  have hf_avoid : ∀ x ∈ S, Avoids x.2 x.1 := by
    intro x hx
    obtain ⟨q, t⟩ := x
    have hx2 := (Finset.mem_sigma.mp hx).2
    have ht : t ∈ L \ wordSymbols q := hx2
    have hnot : t ∉ wordSymbols q := (Finset.mem_sdiff.mp ht).2
    intro i hi
    apply hnot
    rw [mem_wordSymbols]
    exact ⟨i, hi⟩
  have hf_mem : ∀ x ∈ S, f x ∈ F_L ∪ C_L := by
    intro x hx
    obtain ⟨q, t⟩ := x
    have hx1 : q ∈ P_H := (Finset.mem_sigma.mp hx).1
    have hx2 : t ∈ L \ wordSymbols q := (Finset.mem_sigma.mp hx).2
    have htL : t ∈ L := (Finset.mem_sdiff.mp hx2).1
    have havoid : Avoids t q := hf_avoid ⟨q, t⟩ hx
    have hfx : f ⟨q, t⟩ = appendLast q t havoid := by simp [f, havoid]
    obtain ⟨v, hvCH, hvq⟩ := Finset.mem_image.mp hx1
    have hvC : v ∈ C := (Finset.mem_filter.mp hvCH).1
    have hvH : lastSym v ∈ H := (Finset.mem_filter.mp hvCH).2
    have hne : lastSym v ≠ t := fun h => Finset.disjoint_left.mp hdisj hvH (h ▸ htL)
    have hadj : arr_adjacent v (f ⟨q, t⟩) := by
      rw [hfx]
      apply arr_adjacent_of_projLast_eq_of_lastSym_ne
      · simp [hvq]
      · simpa using hne
    rcases hclosed v hvC (f ⟨q, t⟩) hadj with hC | hF
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨hC, ?_⟩
      rw [hfx, lastSym_appendLast]
      exact htL
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨hF, ?_⟩
      rw [hfx, lastSym_appendLast]
      exact htL
  have hfinj : Set.InjOn f (S : Set (Σ _q : ArrVertex (m + 1) k, Fin (m + 1))) := by
    intro x hx y hy h
    obtain ⟨q, t⟩ := x
    obtain ⟨q', t'⟩ := y
    have ha : Avoids t q := hf_avoid ⟨q, t⟩ hx
    have ha' : Avoids t' q' := hf_avoid ⟨q', t'⟩ hy
    have hfx : f ⟨q, t⟩ = appendLast q t ha := by simp [f, ha]
    have hfy : f ⟨q', t'⟩ = appendLast q' t' ha' := by simp [f, ha']
    rw [hfx, hfy] at h
    have hq : q = q' := by
      have := congrArg projLast h
      simpa using this
    have ht : t = t' := by
      have := congrArg lastSym h
      simpa using this
    subst hq; subst ht; rfl
  have hSle : S.card ≤ (F_L ∪ C_L).card := by
    apply Finset.card_le_card_of_injOn f hf_mem hfinj
  have hunion_le : (F_L ∪ C_L).card ≤ F_L.card + C_L.card :=
    Finset.card_union_le _ _
  exact hScard.trans (hSle.trans hunion_le)

/-! ## Cross-slice bridge between ceiling giants -/

lemma addWord_injective {m k : ℕ} (s : Fin (m + 1)) :
    Function.Injective (fun v : ArrVertex m k => addWord s v) := by
  intro u v h
  apply Subtype.ext
  funext i
  have := congrFun (congrArg Subtype.val h) i
  simp only [addWord] at this
  exact addSym_injective s this

/-- If the total number of fault/remainder prefixes in two slices is smaller
than the number of words avoiding both symbols, their ceiling giants are
connected in the ambient fault graph. -/
lemma slices_giants_reach {m k : ℕ}
    (F : Finset (ArrVertex (m + 1) (k + 1)))
    (s t : Fin (m + 1)) (hst : s ≠ t)
    (zs zt : ArrVertex m k)
    (_hzs : zs ∈ Finset.univ \ sliceFaultSet s F)
    (_hzt : zt ∈ Finset.univ \ sliceFaultSet t F)
    (hbound :
      (F.filter (fun v => lastSym v = s)).card +
        (remSet (sliceFaultSet s F) zs).card +
        (F.filter (fun v => lastSym v = t)).card +
        (remSet (sliceFaultSet t F) zt).card
      < (m - 1).descFactorial k) :
    ReachIn (Finset.univ \ F) (liftSlice s zs) (liftSlice t zt) := by
  classical
  let Bs : Finset (ArrVertex (m + 1) k) :=
    (F.filter (fun v => lastSym v = s)).image projLast ∪
      (remSet (sliceFaultSet s F) zs).image (fun v => addWord s v)
  let Bt : Finset (ArrVertex (m + 1) k) :=
    (F.filter (fun v => lastSym v = t)).image projLast ∪
      (remSet (sliceFaultSet t F) zt).image (fun v => addWord t v)
  have hBs : Bs.card ≤ (F.filter (fun v => lastSym v = s)).card +
      (remSet (sliceFaultSet s F) zs).card := by
    have h1 := Finset.card_union_le
      ((F.filter (fun v => lastSym v = s)).image projLast)
      ((remSet (sliceFaultSet s F) zs).image (fun v => addWord s v))
    have h2 : ((F.filter (fun v => lastSym v = s)).image projLast).card ≤
        (F.filter (fun v => lastSym v = s)).card := Finset.card_image_le
    have h3 : ((remSet (sliceFaultSet s F) zs).image (fun v => addWord s v)).card ≤
        (remSet (sliceFaultSet s F) zs).card := Finset.card_image_le
    dsimp only [Bs]
    omega
  have hBt : Bt.card ≤ (F.filter (fun v => lastSym v = t)).card +
      (remSet (sliceFaultSet t F) zt).card := by
    have h1 := Finset.card_union_le
      ((F.filter (fun v => lastSym v = t)).image projLast)
      ((remSet (sliceFaultSet t F) zt).image (fun v => addWord t v))
    have h2 : ((F.filter (fun v => lastSym v = t)).image projLast).card ≤
        (F.filter (fun v => lastSym v = t)).card := Finset.card_image_le
    have h3 : ((remSet (sliceFaultSet t F) zt).image (fun v => addWord t v)).card ≤
        (remSet (sliceFaultSet t F) zt).card := Finset.card_image_le
    dsimp only [Bt]
    omega
  have hBcard : (Bs ∪ Bt).card < (m + 1 - 2).descFactorial k := by
    have h1 := Finset.card_union_le Bs Bt
    have h2 : m + 1 - 2 = m - 1 := by omega
    rw [h2]
    omega
  obtain ⟨w, hws, hwt, hwB⟩ := exists_avoiding_two_not_mem s t hst (Bs ∪ Bt) hBcard
  have hwBs : w ∉ Bs := fun h => hwB (Finset.mem_union_left _ h)
  have hwBt : w ∉ Bt := fun h => hwB (Finset.mem_union_right _ h)
  let xs : ArrVertex (m + 1) (k + 1) := appendLast w s hws
  let xt : ArrVertex (m + 1) (k + 1) := appendLast w t hwt
  let vs : ArrVertex m k := removeWord s w hws
  let vt : ArrVertex m k := removeWord t w hwt
  have hxs_lift : liftSlice s vs = xs := by
    apply eq_of_projLast_eq_of_lastSym_eq
    · rw [liftSlice_projLast, show vs = removeWord s w hws from rfl,
        addWord_removeWord, projLast_appendLast]
    · rw [liftSlice_lastSym, lastSym_appendLast]
  have hxt_lift : liftSlice t vt = xt := by
    apply eq_of_projLast_eq_of_lastSym_eq
    · rw [liftSlice_projLast, show vt = removeWord t w hwt from rfl,
        addWord_removeWord, projLast_appendLast]
    · rw [liftSlice_lastSym, lastSym_appendLast]
  have hxs_notF : xs ∉ F := by
    intro hxF
    apply hwBs
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨xs, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hxF, lastSym_appendLast w s hws⟩
    · exact projLast_appendLast w s hws
  have hxt_notF : xt ∉ F := by
    intro hxF
    apply hwBt
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨xt, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hxF, lastSym_appendLast w t hwt⟩
    · exact projLast_appendLast w t hwt
  have hvs_notFault : vs ∉ sliceFaultSet s F := by
    intro hv
    apply hxs_notF
    have hv' := (Finset.mem_filter.mp hv).2
    rw [hxs_lift] at hv'
    exact hv'
  have hvt_notFault : vt ∉ sliceFaultSet t F := by
    intro hv
    apply hxt_notF
    have hv' := (Finset.mem_filter.mp hv).2
    rw [hxt_lift] at hv'
    exact hv'
  have hvs_notRem : vs ∉ remSet (sliceFaultSet s F) zs := by
    intro hvr
    apply hwBs
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨vs, hvr, ?_⟩
    have : addWord s (removeWord s w hws) = w := addWord_removeWord s w hws
    simp [vs]
  have hvt_notRem : vt ∉ remSet (sliceFaultSet t F) zt := by
    intro hvr
    apply hwBt
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨vt, hvr, ?_⟩
    have : addWord t (removeWord t w hwt) = w := addWord_removeWord t w hwt
    simp [vt]
  have hvsT : vs ∈ Finset.univ \ sliceFaultSet s F := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact hvs_notFault
  have hvtT : vt ∈ Finset.univ \ sliceFaultSet t F := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact hvt_notFault
  have hvsC : vs ∈ componentIn (Finset.univ \ sliceFaultSet s F) zs := by
    by_contra hnot
    exact hvs_notRem (Finset.mem_sdiff.mpr ⟨hvsT, hnot⟩)
  have hvtC : vt ∈ componentIn (Finset.univ \ sliceFaultSet t F) zt := by
    by_contra hnot
    exact hvt_notRem (Finset.mem_sdiff.mpr ⟨hvtT, hnot⟩)
  have himg_s : (Finset.univ \ sliceFaultSet s F).image (liftSlice s) ⊆
      Finset.univ \ F := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    have hv' := (Finset.mem_sdiff.mp hv).2
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv' ⊢
    intro hxF
    exact hv' (by simp [sliceFaultSet, hxF])
  have himg_t : (Finset.univ \ sliceFaultSet t F).image (liftSlice t) ⊆
      Finset.univ \ F := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    have hv' := (Finset.mem_sdiff.mp hv).2
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv' ⊢
    intro hxF
    exact hv' (by simp [sliceFaultSet, hxF])
  have hreach_s : ReachIn (Finset.univ \ F) (liftSlice s zs) xs := by
    have h := reach_liftSlice s (Finset.mem_filter.mp hvsC).2
    have h' := ReachIn.mono himg_s h
    rw [hxs_lift] at h'
    exact h'
  have hreach_t : ReachIn (Finset.univ \ F) (liftSlice t zt) xt := by
    have h := reach_liftSlice t (Finset.mem_filter.mp hvtC).2
    have h' := ReachIn.mono himg_t h
    rw [hxt_lift] at h'
    exact h'
  have hxsT : xs ∈ Finset.univ \ F := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; exact hxs_notF
  have hxtT : xt ∈ Finset.univ \ F := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; exact hxt_notF
  have hne : xs ≠ xt := by
    intro heq
    have := congrArg lastSym heq
    simp only [xs, xt, lastSym_appendLast] at this
    exact hst this
  have hadj : arr_adjacent xs xt := by
    apply adjacent_of_agree_off (Fin.last k) hne
    intro r hr
    induction r using Fin.lastCases with
    | last => exact absurd rfl hr
    | cast i => simp [xs, xt, appendLast]
  have hstep : ReachIn (Finset.univ \ F) xs xt :=
    ReachIn.single hxsT hxtT hadj
  exact hreach_s.trans (hstep.trans (ReachIn.symm hreach_t))

lemma rem_slice_subset_of_reach {m k : ℕ}
    (F : Finset (ArrVertex (m + 1) (k + 1)))
    (s : Fin (m + 1)) (zs : ArrVertex m k) (z0 : ArrVertex (m + 1) (k + 1))
    (hreach : ReachIn (Finset.univ \ F) z0 (liftSlice s zs))
    {x : ArrVertex (m + 1) (k + 1)}
    (hx : x ∈ remSet F z0) (hxs : lastSym x = s) :
    x ∈ (remSet (sliceFaultSet s F) zs).image (liftSlice s) := by
  classical
  have hxT : x ∈ Finset.univ \ F := remSet_subset F z0 hx
  have hxF : x ∉ F := (Finset.mem_sdiff.mp hxT).2
  let hws : Avoids s (projLast x) := by
    rw [← hxs]; exact projLast_avoids_lastSym x
  let v : ArrVertex m k := removeWord s (projLast x) hws
  have hlift : liftSlice s v = x := by
    exact liftSlice_removeWord_projLast s x hxs
  have hv_notFault : v ∉ sliceFaultSet s F := by
    intro hv
    have : liftSlice s v ∈ F := (Finset.mem_filter.mp hv).2
    rw [hlift] at this
    exact hxF this
  have hvT : v ∈ Finset.univ \ sliceFaultSet s F := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact hv_notFault
  have hv_notC : v ∉ componentIn (Finset.univ \ sliceFaultSet s F) zs := by
    intro hvC
    have hreach_slice : ReachIn (Finset.univ \ sliceFaultSet s F) zs v :=
      (Finset.mem_filter.mp hvC).2
    have himg_sub : (Finset.univ \ sliceFaultSet s F).image (liftSlice s) ⊆
        Finset.univ \ F := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      have hw' := (Finset.mem_sdiff.mp hw).2
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hw' ⊢
      intro hyF
      exact hw' (by simp [sliceFaultSet, hyF])
    have hreach_amb : ReachIn (Finset.univ \ F) (liftSlice s zs) x := by
      have h := ReachIn.mono himg_sub (reach_liftSlice s hreach_slice)
      rw [hlift] at h
      exact h
    have hz0x : ReachIn (Finset.univ \ F) z0 x := hreach.trans hreach_amb
    have hxC : x ∈ componentIn (Finset.univ \ F) z0 :=
      Finset.mem_filter.mpr ⟨hxT, hz0x⟩
    exact (Finset.mem_sdiff.mp hx).2 hxC
  have hvRem : v ∈ remSet (sliceFaultSet s F) zs :=
    Finset.mem_sdiff.mpr ⟨hvT, hv_notC⟩
  exact Finset.mem_image.mpr ⟨v, hvRem, hlift⟩

/-- Merge the ceiling giants of all light slices.  Given a lower-level
remainder ratio `a * |R| ≤ b * |F|`, the ambient remainder's light part obeys
the same ratio. -/
lemma light_slices_merged {m k : ℕ}
    (F : Finset (ArrVertex (m + 1) (k + 1)))
    (H L : Finset (Fin (m + 1))) (_hdisj : Disjoint H L)
    (B_low rmax a b : ℕ)
    (hdata : ∀ G : Finset (ArrVertex m k), G.card ≤ B_low →
      ∃ z ∈ Finset.univ \ G,
        (remSet G z).card ≤ rmax ∧ a * (remSet G z).card ≤ b * G.card)
    (hlight : ∀ s ∈ L, (F.filter (fun v => lastSym v = s)).card ≤ B_low)
    (hcross : ∀ s ∈ L, ∀ t ∈ L, s ≠ t →
      (F.filter (fun v => lastSym v = s)).card + rmax +
        (F.filter (fun v => lastSym v = t)).card + rmax
      < (m - 1).descFactorial k)
    (hLne : L.Nonempty) :
    ∃ z0 ∈ Finset.univ \ F,
      a * ((remSet F z0).filter (fun v => lastSym v ∈ L)).card
        ≤ b * (F.filter (fun v => lastSym v ∈ L)).card := by
  classical
  obtain ⟨s0, hs0⟩ := hLne
  have hex : ∀ s : Fin (m + 1), s ∈ L → ∃ z : ArrVertex m k,
      z ∈ Finset.univ \ sliceFaultSet s F ∧
      (remSet (sliceFaultSet s F) z).card ≤ rmax ∧
      a * (remSet (sliceFaultSet s F) z).card
        ≤ b * (F.filter (fun v => lastSym v = s)).card := by
    intro s hs
    have hcard : (sliceFaultSet s F).card ≤ B_low := by
      rw [sliceFaultSet_card]
      exact hlight s hs
    obtain ⟨z, hz, hzr, hzratio⟩ := hdata (sliceFaultSet s F) hcard
    rw [sliceFaultSet_card] at hzratio
    exact ⟨z, hz, hzr, hzratio⟩
  let zf : Fin (m + 1) → ArrVertex m k := fun s =>
    if hs : s ∈ L then Classical.choose (hex s hs) else Classical.choose (hex s0 hs0)
  have hz_prop : ∀ s (hs : s ∈ L),
      zf s ∈ Finset.univ \ sliceFaultSet s F ∧
      (remSet (sliceFaultSet s F) (zf s)).card ≤ rmax ∧
      a * (remSet (sliceFaultSet s F) (zf s)).card
        ≤ b * (F.filter (fun v => lastSym v = s)).card := by
    intro s hs
    have hspec := Classical.choose_spec (hex s hs)
    simpa [zf, hs] using hspec
  have hz_s : ∀ s (hs : s ∈ L), zf s ∈ Finset.univ \ sliceFaultSet s F :=
    fun s hs => (hz_prop s hs).1
  have hrem_le : ∀ s (hs : s ∈ L), (remSet (sliceFaultSet s F) (zf s)).card ≤ rmax :=
    fun s hs => (hz_prop s hs).2.1
  have hrem_ratio : ∀ s (hs : s ∈ L),
      a * (remSet (sliceFaultSet s F) (zf s)).card
        ≤ b * (F.filter (fun v => lastSym v = s)).card :=
    fun s hs => (hz_prop s hs).2.2
  let z0 : ArrVertex (m + 1) (k + 1) := liftSlice s0 (zf s0)
  have hz0_notF : z0 ∉ F := by
    intro hF
    have hmem : zf s0 ∈ sliceFaultSet s0 F := by
      simp only [sliceFaultSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hF
    exact (Finset.mem_sdiff.mp (hz_s s0 hs0)).2 hmem
  have hz0T : z0 ∈ Finset.univ \ F := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact hz0_notF
  refine ⟨z0, hz0T, ?_⟩
  have hreach_all : ∀ s (hs : s ∈ L),
      ReachIn (Finset.univ \ F) z0 (liftSlice s (zf s)) := by
    intro s hs
    by_cases hss0 : s = s0
    · subst hss0
      simp only [z0]
      exact Relation.ReflTransGen.refl
    · have hbound := hcross s0 hs0 s hs (Ne.symm hss0)
      have h1 := hrem_le s0 hs0
      have h2 := hrem_le s hs
      have hbound' :
          (F.filter (fun v => lastSym v = s0)).card +
            (remSet (sliceFaultSet s0 F) (zf s0)).card +
            (F.filter (fun v => lastSym v = s)).card +
            (remSet (sliceFaultSet s F) (zf s)).card
          < (m - 1).descFactorial k := by omega
      have h := slices_giants_reach F s0 s (Ne.symm hss0)
        (zf s0) (zf s) (hz_s s0 hs0) (hz_s s hs) hbound'
      simpa [z0] using h
  have hsubset : ∀ s (hs : s ∈ L),
      (remSet F z0).filter (fun v => lastSym v = s) ⊆
        (remSet (sliceFaultSet s F) (zf s)).image (liftSlice s) := by
    intro s hs x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxR, hxs⟩ := hx
    exact rem_slice_subset_of_reach F s (zf s) z0 (hreach_all s hs) hxR hxs
  let C := remSet F z0
  let CL := C.filter (fun v => lastSym v ∈ L)
  have hCLcard : CL.card = ∑ s ∈ L, (C.filter (fun v => lastSym v = s)).card := by
    dsimp [CL]
    exact card_filter_lastSym_mem C L
  have hterm : ∀ s (hs : s ∈ L),
      (C.filter (fun v => lastSym v = s)).card
        ≤ (remSet (sliceFaultSet s F) (zf s)).card := by
    intro s hs
    have hsub : C.filter (fun v => lastSym v = s) ⊆
        (remSet (sliceFaultSet s F) (zf s)).image (liftSlice s) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxR, hxs⟩ := hx
      have hxL : x ∈ (remSet F z0).filter (fun v => lastSym v = s) :=
        Finset.mem_filter.mpr ⟨hxR, hxs⟩
      exact hsubset s hs hxL
    calc
      (C.filter (fun v => lastSym v = s)).card
          ≤ ((remSet (sliceFaultSet s F) (zf s)).image (liftSlice s)).card :=
            Finset.card_le_card hsub
      _ = (remSet (sliceFaultSet s F) (zf s)).card :=
            Finset.card_image_of_injective _ (liftSlice_injective s)
  have hsum_le : CL.card ≤ ∑ s ∈ L, (remSet (sliceFaultSet s F) (zf s)).card := by
    rw [hCLcard]
    apply Finset.sum_le_sum
    intro s hs
    exact hterm s hs
  have hsum_ratio : a * (∑ s ∈ L, (remSet (sliceFaultSet s F) (zf s)).card)
      ≤ b * (F.filter (fun v => lastSym v ∈ L)).card := by
    have h1 : a * (∑ s ∈ L, (remSet (sliceFaultSet s F) (zf s)).card)
        = ∑ s ∈ L, a * (remSet (sliceFaultSet s F) (zf s)).card := by
      rw [Finset.mul_sum]
    rw [h1]
    have h2 : ∑ s ∈ L, a * (remSet (sliceFaultSet s F) (zf s)).card
        ≤ ∑ s ∈ L, b * (F.filter (fun v => lastSym v = s)).card := by
      apply Finset.sum_le_sum
      intro s hs
      exact hrem_ratio s hs
    have h3 : ∑ s ∈ L, b * (F.filter (fun v => lastSym v = s)).card
        = b * ∑ s ∈ L, (F.filter (fun v => lastSym v = s)).card := by
      rw [Finset.mul_sum]
    have h4 : ∑ s ∈ L, b * (F.filter (fun v => lastSym v = s)).card
        = b * (F.filter (fun v => lastSym v ∈ L)).card := by
      rw [h3]
      congr 1
      exact (card_filter_lastSym_mem F L).symm
    exact h2.trans_eq h4
  calc
    a * CL.card ≤ a * (∑ s ∈ L, (remSet (sliceFaultSet s F) (zf s)).card) :=
      Nat.mul_le_mul_left a hsum_le
    _ ≤ b * (F.filter (fun v => lastSym v ∈ L)).card := hsum_ratio

/-! ## Heavy-part counting and arithmetic caps -/

/-- The heavy part of a closed set is controlled by its projection count and
the number of heavy symbols. -/
lemma heavy_part_card_le {n k : ℕ} (C : Finset (ArrVertex n (k + 1)))
    (H : Finset (Fin n)) :
    (C.filter (fun v => lastSym v ∈ H)).card
      ≤ H.card * ((C.filter (fun v => lastSym v ∈ H)).image projLast).card := by
  classical
  let CH := C.filter (fun v => lastSym v ∈ H)
  let P := CH.image projLast
  have hinj : Set.InjOn (fun v : ArrVertex n (k + 1) => (projLast v, lastSym v))
      (CH : Set (ArrVertex n (k + 1))) := by
    intro u _ v _ h
    simp only [Prod.mk.injEq] at h
    exact eq_of_projLast_eq_of_lastSym_eq h.1 h.2
  have hsub : CH.image (fun v => (projLast v, lastSym v)) ⊆ P ×ˢ H := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    have hv' := Finset.mem_filter.mp hv
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hv, hv'.2⟩
  calc
    CH.card = (CH.image (fun v => (projLast v, lastSym v))).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (P ×ˢ H).card := Finset.card_le_card hsub
    _ = H.card * P.card := by rw [Finset.card_product]; ring

/-- The heavy fault slices contain at least `T` faults each. -/
lemma heavy_fault_lower {n k : ℕ} (F : Finset (ArrVertex n (k + 1))) (T : ℕ)
    (H : Finset (Fin n))
    (hH : ∀ s ∈ H, T ≤ (F.filter (fun v => lastSym v = s)).card) :
    H.card * T ≤ (F.filter (fun v => lastSym v ∈ H)).card := by
  classical
  let FH := F.filter (fun v => lastSym v ∈ H)
  have h1 : FH.card = ∑ s ∈ H, (FH.filter (fun v => lastSym v = s)).card :=
    Finset.card_eq_sum_card_fiberwise (f := lastSym)
      (fun x hx => (Finset.mem_filter.mp hx).2)
  have h2 : ∀ s ∈ H, FH.filter (fun v => lastSym v = s) =
      F.filter (fun v => lastSym v = s) := by
    intro s hs; ext v; simp only [FH, Finset.mem_filter]
    constructor
    · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, b ▸ hs⟩, b⟩
  rw [h1]
  calc
    H.card * T = H.card • T := by simp
    _ ≤ ∑ s ∈ H, (F.filter (fun v => lastSym v = s)).card :=
      Finset.card_nsmul_le_sum H _ T (fun s hs => hH s hs)
    _ = ∑ s ∈ H, (FH.filter (fun v => lastSym v = s)).card := by
      apply Finset.sum_congr rfl
      intro s hs; rw [h2 s hs]

/-- Arithmetic cap for the `A(8,3)` step. -/
lemma arith_83 (h p ch cl fl : ℕ)
    (hh : h ≤ 2) (hfl : 14 * h + fl ≤ 35) (hcl : 10 * cl ≤ fl)
    (hp : (6 - h) * p ≤ fl + cl) (hch : ch ≤ h * p) :
    ch + cl ≤ 6 := by
  interval_cases h <;> omega

/-- Arithmetic cap for the `A(9,4)` step. -/
lemma arith_94 (h p ch cl fl : ℕ)
    (hh : h ≤ 2) (hfl : 36 * h + fl ≤ 106) (hcl : 32 * cl ≤ 3 * fl)
    (hp : (6 - h) * p ≤ fl + cl) (hch : ch ≤ h * p) :
    ch + cl ≤ 21 := by
  interval_cases h <;> omega

/-- Arithmetic cap for the `A(10,5)` step. -/
lemma arith_105 (h p ch cl fl : ℕ)
    (hh : h ≤ 2) (hfl : 107 * h + fl ≤ 297) (hcl : 10 * cl ≤ fl)
    (hp : (6 - h) * p ≤ fl + cl) (hch : ch ≤ h * p) :
    ch + cl ≤ 60 := by
  interval_cases h <;> omega

lemma phi72_ge14 {r : ℕ} (hr2 : 2 ≤ r) (hr12 : r ≤ 12) : 14 ≤ phi72 r := by
  interval_cases r <;> simp [phi72]

/-- `A(7,2)` ceiling data: every fault set of size at most `13` leaves a
component whose complement has size at most `1`, and `10 |R| ≤ |F|`. -/
lemma a72_cascade_data :
    ∀ F : Finset (ArrVertex 7 2), F.card ≤ 13 →
      ∃ z ∈ Finset.univ \ F,
        (remSet F z).card ≤ 1 ∧ 10 * (remSet F z).card ≤ 1 * F.card := by
  classical
  intro F hF
  let T := Finset.univ \ F
  have hTc : T.card = 42 - F.card := by
    have hc : (Finset.univ : Finset (ArrVertex 7 2)).card = 42 := by decide
    rw [show T = Finset.univ \ F from rfl,
      Finset.card_sdiff_of_subset (Finset.subset_univ F), hc]
  have hTypos : 0 < T.card := by omega
  obtain ⟨z0, hz0T⟩ := Finset.card_pos.mp hTypos
  obtain ⟨z, hzT, hzmax⟩ :=
    Finset.exists_max_image T (fun x => (componentIn T x).card) ⟨z0, hz0T⟩
  let C := componentIn T z
  let R := remSet F z
  have hRT : R = T \ C := rfl
  have hzF : z ∉ F := (Finset.mem_sdiff.mp hzT).2
  have hC_nonempty : C.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hzT, Relation.ReflTransGen.refl⟩⟩
  -- every other component has size one
  have hOtherComp : ∀ d ∈ T, componentIn T d ≠ C → (componentIn T d).card = 1 := by
    intro d hdT hdne
    let D := componentIn T d
    have hdD : d ∈ D := Finset.mem_filter.mpr ⟨hdT, Relation.ReflTransGen.refl⟩
    have hDdisj : Disjoint C D := by
      rw [Finset.disjoint_left]
      intro v hvC hvD
      have hzv : ReachIn T z v := (Finset.mem_filter.mp hvC).2
      have hdv : ReachIn T d v := (Finset.mem_filter.mp hvD).2
      have hzd : ReachIn T z d := hzv.trans (ReachIn.symm hdv)
      have hdC : d ∈ C := Finset.mem_filter.mpr ⟨hdT, hzd⟩
      have hDC : D ⊆ C := by
        intro w hwD
        have hdw : ReachIn T d w := (Finset.mem_filter.mp hwD).2
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwD).1, hzd.trans hdw⟩
      have hCD : C ⊆ D := by
        intro w hwC
        have hzw : ReachIn T z w := (Finset.mem_filter.mp hwC).2
        have hdDmem : d ∈ D := hdD
        have hdreach : ReachIn T d d := Relation.ReflTransGen.refl
        -- d reaches z by symmetry of z reaches d, then z reaches w
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwC).1,
          (ReachIn.symm hzd).trans hzw⟩
      exact hdne (Finset.Subset.antisymm hDC hCD)
    have hna : ∀ v ∈ C, ∀ w ∈ D, ¬ arr_adjacent v w := by
      intro v hv w hw hadj
      have hvT : v ∈ T := (Finset.mem_filter.mp hv).1
      have hwT : w ∈ T := (Finset.mem_filter.mp hw).1
      have hzv : ReachIn T z v := (Finset.mem_filter.mp hv).2
      have hzw : ReachIn T z w := hzv.tail ⟨hvT, hwT, hadj⟩
      have hwC : w ∈ C := Finset.mem_filter.mpr ⟨hwT, hzw⟩
      exact (Finset.disjoint_left.mp hDdisj) hwC hw
    obtain ⟨hd0, hd1⟩ := k2_disjoint_projections C D hDdisj hna
    have hu0C : (C.image (fun v : ArrVertex 7 2 => v.1 (0 : Fin 2))).card +
        (D.image (fun v : ArrVertex 7 2 => v.1 (0 : Fin 2))).card ≤ 7 := by
      have h := Finset.card_union_of_disjoint hd0
      have hle : ((C.image (fun v : ArrVertex 7 2 => v.1 (0 : Fin 2))) ∪
          (D.image (fun v : ArrVertex 7 2 => v.1 (0 : Fin 2)))).card ≤ 7 := by
        have := Finset.card_le_univ
          ((C.image (fun v : ArrVertex 7 2 => v.1 (0 : Fin 2))) ∪
            (D.image (fun v : ArrVertex 7 2 => v.1 (0 : Fin 2))))
        simpa using this
      omega
    have hu1C : (C.image (fun v : ArrVertex 7 2 => v.1 (1 : Fin 2))).card +
        (D.image (fun v : ArrVertex 7 2 => v.1 (1 : Fin 2))).card ≤ 7 := by
      have h := Finset.card_union_of_disjoint hd1
      have hle : ((C.image (fun v : ArrVertex 7 2 => v.1 (1 : Fin 2))) ∪
          (D.image (fun v : ArrVertex 7 2 => v.1 (1 : Fin 2)))).card ≤ 7 := by
        have := Finset.card_le_univ
          ((C.image (fun v : ArrVertex 7 2 => v.1 (1 : Fin 2))) ∪
            (D.image (fun v : ArrVertex 7 2 => v.1 (1 : Fin 2))))
        simpa using this
      omega
    let UC := (C.image (fun v : ArrVertex 7 2 => v.1 (0 : Fin 2))).card +
      (C.image (fun v : ArrVertex 7 2 => v.1 (1 : Fin 2))).card
    let UD := (D.image (fun v : ArrVertex 7 2 => v.1 (0 : Fin 2))).card +
      (D.image (fun v : ArrVertex 7 2 => v.1 (1 : Fin 2))).card
    have htot : UC + UD ≤ 14 := by
      dsimp only [UC, UD]; omega
    have hDleC : D.card ≤ C.card := hzmax d hdT
    have hDle12 : D.card ≤ 12 := by
      have hcase : UD ≤ 7 ∨ UC ≤ 7 := by omega
      rcases hcase with hUD | hUC
      · have h := k2_card_le_G_of_total D hUD
        have hG : G 7 = 12 := by norm_num [G]
        omega
      · have h := k2_card_le_G_of_total C hUC
        have hG : G 7 = 12 := by norm_num [G]
        omega
    have hDpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨d, hdD⟩
    change D.card = 1
    by_contra hne
    have hge2 : 2 ≤ D.card := by omega
    have hprof := phi72_ge14 hge2 hDle12
    have hsound := phi72_sound D.card (by omega)
    have hbnd : boundary D ⊆ F := boundary_component_subset_cut F hdT
    have hprof_le : boundary_profile D.card 7 2 ≤ F.card := by
      calc boundary_profile D.card 7 2 ≤ external_neighbors D := boundary_profile_le D rfl
        _ = (boundary D).card := (card_boundary D).symm
        _ ≤ F.card := Finset.card_le_card hbnd
    omega
  -- the remainder has at most one vertex
  have hRle1 : R.card ≤ 1 := by
    by_contra hnot
    have hR2 : 2 ≤ R.card := by omega
    obtain ⟨d1, hd1, d2, hd2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
    have hd1R : d1 ∈ R := hd1
    have hd2R : d2 ∈ R := hd2
    have hd1T : d1 ∈ T := (Finset.mem_sdiff.mp hd1R).1
    have hd2T : d2 ∈ T := (Finset.mem_sdiff.mp hd2R).1
    have hd1notC : d1 ∉ C := (Finset.mem_sdiff.mp hd1R).2
    have hd2notC : d2 ∉ C := (Finset.mem_sdiff.mp hd2R).2
    have hcomp1 : (componentIn T d1).card = 1 :=
      hOtherComp d1 hd1T (by intro h; exact hd1notC (h ▸ Finset.mem_filter.mpr
        ⟨hd1T, Relation.ReflTransGen.refl⟩))
    have hcomp2 : (componentIn T d2).card = 1 :=
      hOtherComp d2 hd2T (by intro h; exact hd2notC (h ▸ Finset.mem_filter.mpr
        ⟨hd2T, Relation.ReflTransGen.refl⟩))
    let U : Finset (ArrVertex 7 2) := {d1, d2}
    have hUcard : U.card = 2 := Finset.card_pair hne
    have hUbd : boundary U ⊆ F := by
      intro w hw
      simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨hwU, u, huU, hadj⟩ := hw
      have huT : u ∈ T := by
        have : u = d1 ∨ u = d2 := by
          simpa [U] using huU
        rcases this with rfl | rfl
        · exact hd1T
        · exact hd2T
      by_contra hwF
      have hwT : w ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwF⟩
      have hcompu :
          (componentIn T u).card = 1 := by
        have hcu : u = d1 ∨ u = d2 := by simpa [U] using huU
        rcases hcu with rfl | rfl
        · exact hcomp1
        · exact hcomp2
      have hwcomp : w ∈ componentIn T u := by
        obtain ⟨huT', huu⟩ := Finset.mem_filter.mp (Finset.mem_filter.mpr
          ⟨huT, Relation.ReflTransGen.refl⟩ : u ∈ componentIn T u)
        exact Finset.mem_filter.mpr ⟨hwT, ReachIn.single huT hwT hadj⟩
      have huw_ne : u ≠ w := by
        intro h; exact hwU (h ▸ huU)
      have htwice : 2 ≤ (componentIn T u).card := by
        have hsub : ({u, w} : Finset (ArrVertex 7 2)) ⊆ componentIn T u := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨huT, Relation.ReflTransGen.refl⟩
          · exact hwcomp
        have hcard2 : ({u, w} : Finset (ArrVertex 7 2)).card = 2 :=
          Finset.card_pair huw_ne
        have := Finset.card_le_card hsub
        omega
      omega
    have hprof2 : 14 ≤ boundary_profile 2 7 2 := by
      have h := phi72_sound 2 (by norm_num)
      simpa [phi72] using h
    have hprof_le : boundary_profile 2 7 2 ≤ F.card := by
      calc boundary_profile 2 7 2 ≤ external_neighbors U :=
            boundary_profile_le (R := 2) U hUcard
        _ = (boundary U).card := (card_boundary U).symm
        _ ≤ F.card := Finset.card_le_card hUbd
    omega
  refine ⟨z, hzT, hRle1, ?_⟩
  have hratio : 10 * R.card ≤ 1 * F.card := by
    by_cases hR0 : R.card = 0
    · simp [hR0]
    · have hR1 : R.card = 1 := by omega
      have hprof1 : 10 ≤ boundary_profile 1 7 2 := by
        have h := phi72_sound 1 (by norm_num)
        simpa [phi72] using h
      have hle : boundary_profile 1 7 2 ≤ external_neighbors R :=
        boundary_profile_le (R := 1) R hR1
      have hFile : external_neighbors R ≤ F.card := remSet_external_neighbors_le
      omega
  exact hratio

/-- A canonical vertex in `A(n,k)` when `k ≤ n`. -/
def canonVertex {n k : ℕ} (h : k ≤ n) : ArrVertex n k :=
  ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 h⟩, by
    intro a b hab
    apply Fin.ext
    simpa using congrArg Fin.val hab⟩

/-- `A(8,3)` ceiling data: every fault set of size at most `35` leaves a
component whose complement has size at most `3`, and `32 |R| ≤ 3 |F|`. -/
lemma a83_cascade_data :
    ∀ F : Finset (ArrVertex 8 3), F.card ≤ 35 →
      ∃ z ∈ Finset.univ \ F,
        (remSet F z).card ≤ 3 ∧ 32 * (remSet F z).card ≤ 3 * F.card := by
  classical
  intro F hF
  let fs : Fin 8 → ℕ := fun s => (F.filter (fun v => lastSym v = s)).card
  let H : Finset (Fin 8) := Finset.univ.filter (fun s => 14 ≤ fs s)
  let L : Finset (Fin 8) := Finset.univ \ H
  have hHmem : ∀ s, s ∈ H ↔ 14 ≤ fs s := by intro s; simp [H]
  have hLmem : ∀ s, s ∈ L ↔ ¬ 14 ≤ fs s := by
    intro s; simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and, hHmem]
  have hdisj : Disjoint H L := by
    rw [Finset.disjoint_left]
    intro s hsH hsL
    exact (hLmem s).mp hsL ((hHmem s).mp hsH)
  have hunion : H ∪ L = Finset.univ := by
    ext s; simp only [L, Finset.mem_union, Finset.mem_univ, true_and, Finset.mem_sdiff,
      iff_true]
    tauto
  have hFsplit : (F.filter (fun v => lastSym v ∈ H)).card +
      (F.filter (fun v => lastSym v ∈ L)).card = F.card := by
    have hfilt : F.filter (fun v => lastSym v ∈ L) =
        F.filter (fun v => ¬ lastSym v ∈ H) := by
      apply Finset.filter_congr
      intro v _
      simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rw [hfilt]
    exact Finset.card_filter_add_card_filter_not (s := F)
      (p := fun v : ArrVertex 8 3 => lastSym v ∈ H)
  have hheavy : H.card * 14 ≤ (F.filter (fun v => lastSym v ∈ H)).card :=
    heavy_fault_lower F 14 H (fun s hs => (hHmem s).mp hs)
  have hh2 : H.card ≤ 2 := by omega
  have hLcard : L.card = 8 - H.card := by
    simp only [L]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ H)]
    simp
  have hLne : L.Nonempty := by
    apply Finset.card_pos.mp
    omega
  -- lower-level data and merge
  have hcross : ∀ s ∈ L, ∀ t ∈ L, s ≠ t →
      (F.filter (fun v => lastSym v = s)).card + 1 +
        (F.filter (fun v => lastSym v = t)).card + 1 < (7 - 1).descFactorial 2 := by
    intro s hs t ht hst
    have hs' : (F.filter (fun v => lastSym v = s)).card ≤ 13 := by
      have := (hLmem s).mp hs
      change ¬ 14 ≤ (F.filter (fun v => lastSym v = s)).card at this
      omega
    have ht' : (F.filter (fun v => lastSym v = t)).card ≤ 13 := by
      have := (hLmem t).mp ht
      change ¬ 14 ≤ (F.filter (fun v => lastSym v = t)).card at this
      omega
    have hdesc : (7 - 1).descFactorial 2 = 30 := by decide
    omega
  obtain ⟨z0, hz0, hratio⟩ := light_slices_merged F H L hdisj
    (B_low := 13) (rmax := 1) (a := 10) (b := 1)
    a72_cascade_data
    (by
      intro s hs
      have := (hLmem s).mp hs
      change ¬ 14 ≤ (F.filter (fun v => lastSym v = s)).card at this
      omega)
    (by
      intro s hs t ht hst
      exact hcross s hs t ht hst)
    hLne
  let C := remSet F z0
  let CH := C.filter (fun v => lastSym v ∈ H)
  let CL := C.filter (fun v => lastSym v ∈ L)
  let PH := CH.image projLast
  have hCsplit : C.card = CH.card + CL.card := by
    have hfilt : C.filter (fun v => lastSym v ∈ L) =
        C.filter (fun v => ¬ lastSym v ∈ H) := by
      apply Finset.filter_congr
      intro v _
      simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and]
    dsimp only [CH, CL]
    rw [hfilt]
    exact (Finset.card_filter_add_card_filter_not (s := C)
      (p := fun v : ArrVertex 8 3 => lastSym v ∈ H)).symm
  have hclosed : ∀ v ∈ C, ∀ w, arr_adjacent v w → w ∈ C ∨ w ∈ F :=
    remSet_closed (F := F) (z := z0)
  have hlext := light_extension_count_generic F C hclosed H L hdisj
    (canonVertex (n := 8) (k := 3) (by decide))
  have hp : (6 - H.card) * PH.card ≤
      (F.filter (fun v => lastSym v ∈ L)).card + CL.card := by
    have hlext' : PH.card * (L.card - 2) ≤
        (F.filter (fun v => lastSym v ∈ L)).card + CL.card := by
      simpa only [CH, PH, CL] using hlext
    calc (6 - H.card) * PH.card = PH.card * (L.card - 2) := by
          rw [show L.card - 2 = 6 - H.card by omega, Nat.mul_comm]
      _ ≤ _ := hlext'
  have hch : CH.card ≤ H.card * PH.card := heavy_part_card_le C H
  have hcl : 10 * CL.card ≤ (F.filter (fun v => lastSym v ∈ L)).card := by
    simpa [C, CL, one_mul] using hratio
  have hfl : 14 * H.card + (F.filter (fun v => lastSym v ∈ L)).card ≤ 35 := by
    rw [Nat.mul_comm H.card 14] at hheavy
    omega
  have hC6 : C.card ≤ 6 := by
    rw [hCsplit]
    exact arith_83 H.card PH.card CH.card CL.card
      (F.filter (fun v => lastSym v ∈ L)).card hh2 hfl hcl hp hch
  -- sharpen using the `A(8,3)` profile lower bounds
  have hCsub : C ⊆ Finset.univ \ F := remSet_subset F z0
  have hCcard3 : C.card ≤ 3 := by
    by_contra hnot
    have hCge : 4 ≤ C.card := by omega
    -- replace C by a 4-to-6 cardinal case analysis
    have hle6 : C.card ≤ 6 := hC6
    have hprof_le : boundary_profile C.card 8 3 ≤ F.card := by
      calc boundary_profile C.card 8 3 ≤ external_neighbors C := boundary_profile_le C rfl
        _ ≤ F.card := remSet_external_neighbors_le
    have hsound := phi83_sound C.card (by omega)
    interval_cases C.card <;> simp [phi83] at hsound <;> omega
  have hratio32 : 32 * C.card ≤ 3 * F.card := by
    have hprof_le : boundary_profile C.card 8 3 ≤ F.card := by
      calc boundary_profile C.card 8 3 ≤ external_neighbors C := boundary_profile_le C rfl
        _ ≤ F.card := remSet_external_neighbors_le
    by_cases hC0 : C.card = 0
    · simp [hC0]
    · have hCcases : C.card = 1 ∨ C.card = 2 ∨ C.card = 3 := by omega
      rcases hCcases with h1 | h2 | h3
      · have hs := phi83_sound 1 (by norm_num)
        rw [h1] at hprof_le
        simp [phi83] at hs
        omega
      · have hs := phi83_sound 2 (by norm_num)
        rw [h2] at hprof_le
        simp [phi83] at hs
        omega
      · have hs := phi83_sound 3 (by norm_num)
        rw [h3] at hprof_le
        simp [phi83] at hs
        omega
  exact ⟨z0, hz0, by simpa [C] using hCcard3, by simpa [C] using hratio32⟩

/-- `A(9,4)` ceiling data: every fault set of size at most `106` leaves a
component whose complement has size at most `21`, and `10 |R| ≤ |F|`. -/
lemma a94_cascade_data :
    ∀ F : Finset (ArrVertex 9 4), F.card ≤ 106 →
      ∃ z ∈ Finset.univ \ F,
        (remSet F z).card ≤ 21 ∧ 10 * (remSet F z).card ≤ 1 * F.card := by
  classical
  intro F hF
  let fs : Fin 9 → ℕ := fun s => (F.filter (fun v => lastSym v = s)).card
  let H : Finset (Fin 9) := Finset.univ.filter (fun s => 36 ≤ fs s)
  let L : Finset (Fin 9) := Finset.univ \ H
  have hHmem : ∀ s, s ∈ H ↔ 36 ≤ fs s := by intro s; simp [H]
  have hLmem : ∀ s, s ∈ L ↔ ¬ 36 ≤ fs s := by
    intro s; simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and, hHmem]
  have hdisj : Disjoint H L := by
    rw [Finset.disjoint_left]
    intro s hsH hsL
    exact (hLmem s).mp hsL ((hHmem s).mp hsH)
  have hFsplit : (F.filter (fun v => lastSym v ∈ H)).card +
      (F.filter (fun v => lastSym v ∈ L)).card = F.card := by
    have hfilt : F.filter (fun v => lastSym v ∈ L) =
        F.filter (fun v => ¬ lastSym v ∈ H) := by
      apply Finset.filter_congr
      intro v _
      simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rw [hfilt]
    exact Finset.card_filter_add_card_filter_not (s := F)
      (p := fun v : ArrVertex 9 4 => lastSym v ∈ H)
  have hheavy : H.card * 36 ≤ (F.filter (fun v => lastSym v ∈ H)).card :=
    heavy_fault_lower F 36 H (fun s hs => (hHmem s).mp hs)
  have hh2 : H.card ≤ 2 := by omega
  have hLcard : L.card = 9 - H.card := by
    simp only [L]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ H)]
    simp
  have hLne : L.Nonempty := by
    apply Finset.card_pos.mp
    omega
  have hcross : ∀ s ∈ L, ∀ t ∈ L, s ≠ t →
      (F.filter (fun v => lastSym v = s)).card + 3 +
        (F.filter (fun v => lastSym v = t)).card + 3 < (8 - 1).descFactorial 3 := by
    intro s hs t ht hst
    have hs' : (F.filter (fun v => lastSym v = s)).card ≤ 35 := by
      have := (hLmem s).mp hs
      change ¬ 36 ≤ (F.filter (fun v => lastSym v = s)).card at this
      omega
    have ht' : (F.filter (fun v => lastSym v = t)).card ≤ 35 := by
      have := (hLmem t).mp ht
      change ¬ 36 ≤ (F.filter (fun v => lastSym v = t)).card at this
      omega
    have hdesc : (8 - 1).descFactorial 3 = 210 := by decide
    omega
  obtain ⟨z0, hz0, hratio⟩ := light_slices_merged F H L hdisj
    (B_low := 35) (rmax := 3) (a := 32) (b := 3)
    a83_cascade_data
    (by
      intro s hs
      have := (hLmem s).mp hs
      change ¬ 36 ≤ (F.filter (fun v => lastSym v = s)).card at this
      omega)
    (by
      intro s hs t ht hst
      exact hcross s hs t ht hst)
    hLne
  let C := remSet F z0
  let CH := C.filter (fun v => lastSym v ∈ H)
  let CL := C.filter (fun v => lastSym v ∈ L)
  let PH := CH.image projLast
  have hCsplit : C.card = CH.card + CL.card := by
    have hfilt : C.filter (fun v => lastSym v ∈ L) =
        C.filter (fun v => ¬ lastSym v ∈ H) := by
      apply Finset.filter_congr
      intro v _
      simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and]
    dsimp only [CH, CL]
    rw [hfilt]
    exact (Finset.card_filter_add_card_filter_not (s := C)
      (p := fun v : ArrVertex 9 4 => lastSym v ∈ H)).symm
  have hclosed : ∀ v ∈ C, ∀ w, arr_adjacent v w → w ∈ C ∨ w ∈ F :=
    remSet_closed (F := F) (z := z0)
  have hlext := light_extension_count_generic F C hclosed H L hdisj
    (canonVertex (n := 9) (k := 4) (by decide))
  have hp : (6 - H.card) * PH.card ≤
      (F.filter (fun v => lastSym v ∈ L)).card + CL.card := by
    have hlext' : PH.card * (L.card - 3) ≤
        (F.filter (fun v => lastSym v ∈ L)).card + CL.card := by
      simpa only [CH, PH, CL] using hlext
    calc (6 - H.card) * PH.card = PH.card * (L.card - 3) := by
          rw [show L.card - 3 = 6 - H.card by omega, Nat.mul_comm]
      _ ≤ _ := hlext'
  have hch : CH.card ≤ H.card * PH.card := heavy_part_card_le C H
  have hcl : 32 * CL.card ≤ 3 * (F.filter (fun v => lastSym v ∈ L)).card := by
    simpa [C, CL] using hratio
  have hfl : 36 * H.card + (F.filter (fun v => lastSym v ∈ L)).card ≤ 106 := by
    rw [Nat.mul_comm H.card 36] at hheavy
    omega
  have hC21 : C.card ≤ 21 := by
    rw [hCsplit]
    exact arith_94 H.card PH.card CH.card CL.card
      (F.filter (fun v => lastSym v ∈ L)).card hh2 hfl hcl hp hch
  -- `10 |R| ≤ |F|` from the proved small `A(9,4)` profile bounds
  have hratio10 : 10 * C.card ≤ 1 * F.card := by
    have hprof_le : boundary_profile C.card 9 4 ≤ F.card := by
      calc boundary_profile C.card 9 4 ≤ external_neighbors C := boundary_profile_le C rfl
        _ ≤ F.card := remSet_external_neighbors_le
    have hF106 : F.card ≤ 106 := hF
    by_cases hC0 : C.card = 0
    · simp [hC0]
    · set r := C.card with hr
      have hrpos : 1 ≤ r := by omega
      have hr21 : r ≤ 21 := by omega
      have hprof_r : boundary_profile r 9 4 ≤ F.card := hprof_le
      interval_cases r
      · have h := phi94small_sound 1 (by norm_num); simp [phi94small] at h; omega
      · have h := phi94small_sound 2 (by norm_num); simp [phi94small] at h; omega
      · have h := phi94small_sound 3 (by norm_num); simp [phi94small] at h; omega
      · have h := phi94small_sound 4 (by norm_num); simp [phi94small] at h; omega
      · have h := phi94small_sound 5 (by norm_num); simp [phi94small] at h; omega
      · have h := phi94small_sound 6 (by norm_num); simp [phi94small] at h; omega
      · have h := phi94small_sound 7 (by norm_num); simp [phi94small] at h; omega
      · have h := phi94small_sound 8 (by norm_num); simp [phi94small] at h; omega
      · have h := phi94small_sound 9 (by norm_num); simp [phi94small] at h; omega
      · have h := phi94small_sound 10 (by norm_num); simp [phi94small] at h; omega
      · have h := phi94small_sound 11 (by norm_num); simp [phi94small] at h; omega
      · have h := phi94small_sound 12 (by norm_num); simp [phi94small] at h; omega
      · have h := phi94small_sound 13 (by norm_num); simp [phi94small] at h; omega
      · have h := phi94small_sound 14 (by norm_num); simp [phi94small] at h; omega
      · have h := phi94small_sound 15 (by norm_num); simp [phi94small] at h; omega
      · have h := phi94small_sound 16 (by norm_num); simp [phi94small] at h; omega
      · have h := phi94ext_sound 17 (by norm_num); simp [phi94ext] at h; omega
      · have h := phi94ext_sound 18 (by norm_num); simp [phi94ext] at h; omega
      · have h := phi94ext_sound 19 (by norm_num); simp [phi94ext] at h; omega
      · have h := phi94ext_sound 20 (by norm_num); simp [phi94ext] at h; omega
      · have h := phi94ext_sound 21 (by norm_num); simp [phi94ext] at h; omega
  exact ⟨z0, hz0, by simpa [C] using hC21, by simpa [C] using hratio10⟩

/-- **Unconditional `A(10,5)` remainder cap.** Every fault set of size at most
`297` in `A(10,5)` leaves a single giant component with at most `60` vertices
outside it. -/
theorem a105_cascade_remainder_cap :
    ∀ F : Finset (ArrVertex 10 5), F.card ≤ 297 →
      ∃ z ∈ Finset.univ \ F, (remSet F z).card ≤ 60 := by
  classical
  intro F hF
  let fs : Fin 10 → ℕ := fun s => (F.filter (fun v => lastSym v = s)).card
  let H : Finset (Fin 10) := Finset.univ.filter (fun s => 107 ≤ fs s)
  let L : Finset (Fin 10) := Finset.univ \ H
  have hHmem : ∀ s, s ∈ H ↔ 107 ≤ fs s := by intro s; simp [H]
  have hLmem : ∀ s, s ∈ L ↔ ¬ 107 ≤ fs s := by
    intro s; simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and, hHmem]
  have hdisj : Disjoint H L := by
    rw [Finset.disjoint_left]
    intro s hsH hsL
    exact (hLmem s).mp hsL ((hHmem s).mp hsH)
  have hFsplit : (F.filter (fun v => lastSym v ∈ H)).card +
      (F.filter (fun v => lastSym v ∈ L)).card = F.card := by
    have hfilt : F.filter (fun v => lastSym v ∈ L) =
        F.filter (fun v => ¬ lastSym v ∈ H) := by
      apply Finset.filter_congr
      intro v _
      simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rw [hfilt]
    exact Finset.card_filter_add_card_filter_not (s := F)
      (p := fun v : ArrVertex 10 5 => lastSym v ∈ H)
  have hheavy : H.card * 107 ≤ (F.filter (fun v => lastSym v ∈ H)).card :=
    heavy_fault_lower F 107 H (fun s hs => (hHmem s).mp hs)
  have hh2 : H.card ≤ 2 := by omega
  have hLcard : L.card = 10 - H.card := by
    simp only [L]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ H)]
    simp
  have hLne : L.Nonempty := by
    apply Finset.card_pos.mp
    omega
  have hcross : ∀ s ∈ L, ∀ t ∈ L, s ≠ t →
      (F.filter (fun v => lastSym v = s)).card + 21 +
        (F.filter (fun v => lastSym v = t)).card + 21
      < (9 - 1).descFactorial 4 := by
    intro s hs t ht hst
    have hs' : (F.filter (fun v => lastSym v = s)).card ≤ 106 := by
      have := (hLmem s).mp hs
      change ¬ 107 ≤ (F.filter (fun v => lastSym v = s)).card at this
      omega
    have ht' : (F.filter (fun v => lastSym v = t)).card ≤ 106 := by
      have := (hLmem t).mp ht
      change ¬ 107 ≤ (F.filter (fun v => lastSym v = t)).card at this
      omega
    have hdesc : (9 - 1).descFactorial 4 = 1680 := by decide
    omega
  obtain ⟨z0, hz0, hratio⟩ := light_slices_merged F H L hdisj
    (B_low := 106) (rmax := 21) (a := 10) (b := 1)
    a94_cascade_data
    (by
      intro s hs
      have := (hLmem s).mp hs
      change ¬ 107 ≤ (F.filter (fun v => lastSym v = s)).card at this
      omega)
    (by
      intro s hs t ht hst
      exact hcross s hs t ht hst)
    hLne
  let C := remSet F z0
  let CH := C.filter (fun v => lastSym v ∈ H)
  let CL := C.filter (fun v => lastSym v ∈ L)
  let PH := CH.image projLast
  have hCsplit : C.card = CH.card + CL.card := by
    have hfilt : C.filter (fun v => lastSym v ∈ L) =
        C.filter (fun v => ¬ lastSym v ∈ H) := by
      apply Finset.filter_congr
      intro v _
      simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and]
    dsimp only [CH, CL]
    rw [hfilt]
    exact (Finset.card_filter_add_card_filter_not (s := C)
      (p := fun v : ArrVertex 10 5 => lastSym v ∈ H)).symm
  have hclosed : ∀ v ∈ C, ∀ w, arr_adjacent v w → w ∈ C ∨ w ∈ F :=
    remSet_closed (F := F) (z := z0)
  have hlext := light_extension_count_generic F C hclosed H L hdisj
    (canonVertex (n := 10) (k := 5) (by decide))
  have hp : (6 - H.card) * PH.card ≤
      (F.filter (fun v => lastSym v ∈ L)).card + CL.card := by
    have hlext' : PH.card * (L.card - 4) ≤
        (F.filter (fun v => lastSym v ∈ L)).card + CL.card := by
      simpa only [CH, PH, CL] using hlext
    calc (6 - H.card) * PH.card = PH.card * (L.card - 4) := by
          rw [show L.card - 4 = 6 - H.card by omega, Nat.mul_comm]
      _ ≤ _ := hlext'
  have hch : CH.card ≤ H.card * PH.card := heavy_part_card_le C H
  have hcl : 10 * CL.card ≤ (F.filter (fun v => lastSym v ∈ L)).card := by
    simpa [C, CL, one_mul] using hratio
  have hfl : 107 * H.card + (F.filter (fun v => lastSym v ∈ L)).card ≤ 297 := by
    rw [Nat.mul_comm H.card 107] at hheavy
    omega
  have hC60 : C.card ≤ 60 := by
    rw [hCsplit]
    exact arith_105 H.card PH.card CH.card CL.card
      (F.filter (fun v => lastSym v ∈ L)).card hh2 hfl hcl hp hch
  exact ⟨z0, hz0, by simpa [C] using hC60⟩

/-- The unconditional remainder cap implies `HasLargeComponentRemainder`. -/
theorem a105_hasLargeComponentRemainder {F : Finset (ArrVertex 10 5)}
    (hF : F.card ≤ 297) : HasLargeComponentRemainder F 60 := by
  obtain ⟨z, hz, hrem⟩ := a105_cascade_remainder_cap F hF
  exact Or.inr ⟨z, hz, hrem⟩

set_option maxHeartbeats 800000 in
/-- **Reduction of the `A(10,5)` lower bound to the window `[26,60]`.**
If the profile is at least `298` on all component sizes `26 ≤ r ≤ 60`, then
`κ₂₅(A(10,5)) ≥ 298`. -/
theorem kappa25_A105_ge_298_of_profile_window
    (hprof : ∀ r : ℕ, 26 ≤ r → r ≤ 60 → 298 ≤ boundary_profile r 10 5) :
    (298 : ℕ∞) ≤ ExtraConnectivity.kappa 25 10 5 := by
  classical
  unfold ExtraConnectivity.kappa
  apply le_iInf
  intro F
  apply le_iInf
  intro hcut
  by_contra hlt
  have hFlt : F.card < 298 := by
    have hcast : (F.card : ℕ∞) < 298 := by simpa using not_le.mp hlt
    exact_mod_cast hcast
  have hF297 : F.card ≤ 297 := by omega
  obtain ⟨z, hz, hrem⟩ := a105_cascade_remainder_cap F hF297
  let T := Finset.univ \ F
  let Cz := componentIn T z
  obtain ⟨x, hx, y, hy, hsep⟩ := hcut.1
  have hnotboth : ¬ (x ∈ Cz ∧ y ∈ Cz) := by
    intro hxy
    have hxz : ReachIn T z x := (Finset.mem_filter.mp hxy.1).2
    have hyz : ReachIn T z y := (Finset.mem_filter.mp hxy.2).2
    exact hsep (ReachIn.symm hxz |>.trans hyz)
  have hout : ∃ w, w ∈ T ∧ w ∉ Cz := by
    by_cases hxC : x ∈ Cz
    · refine ⟨y, hy, ?_⟩
      intro hyC
      exact hnotboth ⟨hxC, hyC⟩
    · exact ⟨x, hx, hxC⟩
  obtain ⟨w, hwT, hwCz⟩ := hout
  let C := componentIn T w
  have hCsub : C ⊆ remSet F z := by
    intro v hvC
    have hvT : v ∈ T := (Finset.mem_filter.mp hvC).1
    have hwv : ReachIn T w v := (Finset.mem_filter.mp hvC).2
    have hvnotCz : v ∉ Cz := by
      intro hvCz
      have hzv : ReachIn T z v := (Finset.mem_filter.mp hvCz).2
      have hzw : ReachIn T z w := hzv.trans (ReachIn.symm hwv)
      exact hwCz (Finset.mem_filter.mpr ⟨hwT, hzw⟩)
    exact Finset.mem_sdiff.mpr ⟨hvT, hvnotCz⟩
  have hCge : 26 ≤ C.card := by
    have := hcut.2 w hwT
    simpa [T, C] using this
  have hCle : C.card ≤ 60 := le_trans (Finset.card_le_card hCsub) hrem
  have hbnd : boundary C ⊆ F := boundary_component_subset_cut F hwT
  have hprof_le : boundary_profile C.card 10 5 ≤ F.card := by
    calc boundary_profile C.card 10 5 ≤ external_neighbors C := boundary_profile_le C rfl
      _ = (boundary C).card := (card_boundary C).symm
      _ ≤ F.card := Finset.card_le_card hbnd
  have hge := hprof C.card hCge hCle
  omega

end
end Arrangement.Cascade
