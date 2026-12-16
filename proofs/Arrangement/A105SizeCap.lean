import Arrangement.BaseConnectivity
import Arrangement.MixedBoxErase
import Arrangement.SliceIdentityResearch
import Arrangement.A94StateUniquenessResearch
import Arrangement.PlainRecursionResearch
import Mathlib.Tactic

/-!
# Finite heavy/light slice cap for `A(10,5)`

This module contains proved slice-geometry lemmas and the final numerical
heavy/light implication. It does not assume or assert any `A(9,4)` profile
table; proving the required slice-resilience estimates remains separate work.
-/

namespace Arrangement

open Finset ExtraConnectivity
noncomputable section
open Classical

/-! ## A sharp two-slice bridge count -/

/-- The number of projections avoiding two distinct symbols is
`(n-2)!/(n-2-k)!`. -/
lemma card_avoid_two {n k : ℕ} (s t : Fin n) (hst : s ≠ t) :
    (Finset.univ.filter (fun w : ArrVertex n k =>
        Avoids s w ∧ Avoids t w)).card = (n - 2).descFactorial k := by
  classical
  let W : Finset (ArrVertex n k) :=
    Finset.univ.filter (fun w => Avoids s w ∧ Avoids t w)
  let Sc : Finset (Fin n) := Finset.univ \ {s, t}
  have hSc : Sc.card = n - 2 := by
    simp only [Sc]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hst]
  let Φ : (Fin k ↪ ↥Sc) → ArrVertex n k := fun e =>
    ⟨fun i => (e i).1, by
      intro a b h; exact e.injective (Subtype.ext h)⟩
  have hΦinj : Function.Injective Φ := by
    intro e1 e2 h
    apply Function.Embedding.ext
    intro i
    have := congrFun (congrArg Subtype.val h) i
    simpa [Φ] using this
  have hΦrange : ∀ e, Φ e ∈ W := by
    intro e
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
    have hm : ∀ i, (e i).1 ∉ ({s, t} : Finset (Fin n)) := fun i =>
      (Finset.mem_sdiff.mp (e i).2).2
    refine ⟨fun i h => hm i ?_, fun i h => hm i ?_⟩
    · have h' : (e i).1 = s := h
      simp [h']
    · have h' : (e i).1 = t := h
      simp [h']
  have hcard : (Finset.univ : Finset (Fin k ↪ ↥Sc)).card = W.card := by
    refine Finset.card_nbij Φ
      (fun e _ => hΦrange e) (fun a _ b _ h => hΦinj h) ?_
    · intro w hw
      refine ⟨⟨fun i => ⟨w.1 i, ?_⟩, ?_⟩, Finset.mem_univ _, ?_⟩
      · rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        have hw' := (Finset.mem_filter.mp hw).2
        exact ⟨fun h => hw'.1 i h, fun h => hw'.2 i h⟩
      · intro i j hij
        exact w.2 (congrArg Subtype.val hij)
      · apply Subtype.ext
        funext i
        rfl
  rw [← hcard]
  simp only [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_coe, hSc]

/-- There is a projection avoiding two symbols and outside a small bad set. -/
lemma exists_avoiding_two_not_mem {n k : ℕ} (s t : Fin n) (hst : s ≠ t)
    (B : Finset (ArrVertex n k)) (hB : B.card < (n - 2).descFactorial k) :
    ∃ w : ArrVertex n k, Avoids s w ∧ Avoids t w ∧ w ∉ B := by
  classical
  let W : Finset (ArrVertex n k) :=
    Finset.univ.filter (fun w => Avoids s w ∧ Avoids t w)
  have hW : W.card = (n - 2).descFactorial k := card_avoid_two s t hst
  have hnotsubset : ¬ W ⊆ B := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨w, hwW, hwB⟩ := Finset.not_subset.mp hnotsubset
  exact ⟨w, (Finset.mem_filter.mp hwW).2.1, (Finset.mem_filter.mp hwW).2.2, hwB⟩

/-- Local copy of the slice/projection cardinality identity, kept here because
this research module does not import the state-uniqueness development. -/
lemma sliceAt_card_eq_filter_card_local {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1))) (s : Fin n) :
    (sliceAt S s).card = (S.filter (fun v => lastSym v = s)).card := by
  classical
  unfold sliceAt
  refine (Finset.card_bij (fun v _ => projLast v) ?_ ?_ ?_).symm
  · intro v hv
    exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
  · intro a ha b hb h
    exact eq_of_projLast_eq_of_lastSym_eq h
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  · intro q hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨v, hv, rfl⟩

/-! ## Slice boundary of a component is charged to the fault set -/

/-- For a component `C` of `A(n,k)⁻ᴸ`, the boundary of its slice at symbol `s`
inside the restricted alphabet is contained in the corresponding slice of the
fault set. -/
lemma component_slice_boundary_le_faults {m k : ℕ}
    (F C : Finset (ArrVertex (m + 1) (k + 1)))
    (hclosed : ∀ v ∈ C, ∀ w, arr_adjacent v w → w ∈ C ∨ w ∈ F)
    (s : Fin (m + 1)) :
    external_neighbors
        (restrictFinset s (sliceAt C s)
          (fun _q hq => sliceAt_avoids C s hq)) ≤
      (F.filter (fun v => lastSym v = s)).card := by
  classical
  rw [← sliceBoundary_card_eq_external_neighbors_restrict (m := m) (k := k) s
    (sliceAt C s) (fun _q hq => sliceAt_avoids C s hq)]
  have hsub : sliceBoundary s (sliceAt C s) ⊆ sliceAt F s := by
    intro w hw
    have hwb := mem_sliceBoundary_iff.mp hw
    obtain ⟨hwAvoid, hwQ, q, hqQ, hadj⟩ := hwb
    obtain ⟨v, hvC, hvl, hvq⟩ := mem_sliceAt.mp hqQ
    have hqAvoid : Avoids s q := sliceAt_avoids C s hqQ
    have hvEq : v = appendLast q s hqAvoid := by
      apply Subtype.ext
      funext i
      induction i using Fin.lastCases with
      | last =>
          have hlast : v.1 (Fin.last k) = s := hvl
          simpa [appendLast] using hlast
      | cast j =>
          have hcast := congrFun (congrArg Subtype.val hvq) j
          simpa [appendLast, projLast] using hcast
    let u := appendLast w s hwAvoid
    have hadj' : arr_adjacent v u := by
      rw [hvEq]
      exact arr_adjacent_appendLast hqAvoid hwAvoid hadj
    rcases hclosed v hvC u hadj' with huC | huF
    · exfalso
      apply hwQ
      rw [mem_sliceAt]
      exact ⟨u, huC, by simp [u], by simp [u]⟩
    · rw [mem_sliceAt]
      exact ⟨u, huF, by simp [u], by simp [u]⟩
  calc
    (sliceBoundary s (sliceAt C s)).card ≤ (sliceAt F s).card := Finset.card_le_card hsub
    _ = (F.filter (fun v => lastSym v = s)).card := sliceAt_card_eq_filter_card_local F s

/-! ## Slice partition bookkeeping -/

lemma card_filter_lastSym_mem {n k : ℕ} (X : Finset (ArrVertex n (k + 1)))
    (A : Finset (Fin n)) :
    (X.filter (fun v => lastSym v ∈ A)).card =
      ∑ s ∈ A, (X.filter (fun v => lastSym v = s)).card := by
  classical
  let T := A.sigma (fun s => X.filter (fun v => lastSym v = s))
  have hbij : (X.filter (fun v => lastSym v ∈ A)).card = T.card := by
    refine Finset.card_nbij (fun v => (⟨lastSym v, v⟩ :
        Σ s : Fin n, ArrVertex n (k + 1))) ?_ ?_ ?_
    · intro v hv
      have hv' := Finset.mem_filter.mp hv
      exact Finset.mem_sigma.mpr ⟨hv'.2, Finset.mem_filter.mpr ⟨hv'.1, rfl⟩⟩
    · intro a _ b _ h
      exact (by simpa using congrArg Sigma.snd h : a = b)
    · intro y hy
      obtain ⟨s, v⟩ := y
      have hy' := Finset.mem_sigma.mp hy
      have hv := (Finset.mem_filter.mp hy'.2).1
      have hlast := (Finset.mem_filter.mp hy'.2).2
      refine ⟨v, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨hv, by rw [hlast]; exact hy'.1⟩
      · simp only
        ext <;> simp [hlast]
  rw [hbij, Finset.card_sigma]

lemma sum_div_le_div_sum {m d : ℕ} (hd : 0 < d) (A : Finset (Fin m)) (f : Fin m → ℕ) :
    ∑ s ∈ A, f s / d ≤ (∑ s ∈ A, f s) / d := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [Nat.add_div hd]
    have hle : f a / d + (∑ s ∈ A, f s) / d ≤
        f a / d + (∑ s ∈ A, f s) / d + (if d ≤ f a % d + (∑ s ∈ A, f s) % d then 1 else 0) := by
      split_ifs <;> omega
    have hstep : f a / d + (∑ s ∈ A, f s / d) ≤
        f a / d + ((∑ s ∈ A, f s) / d) := add_le_add le_rfl ih
    exact hstep.trans hle

/-! ## Counting light extensions of heavy-slice projections -/

/-- A fixed dummy vertex used to make the extension map total. -/
def dummy105 : ArrVertex 10 5 :=
  ⟨fun i => Fin.castLE (by decide : 5 ≤ 10) i, by
    intro a b h
    apply Fin.ext
    have := congrArg Fin.val h
    simpa using this⟩

/-- Every prefix projection in a heavy-slice part of `C` has at least
`|L| - 4` light extensions, each of which lies in `F ∪ C`. -/
lemma light_extension_count
    (F C : Finset (ArrVertex 10 5))
    (hclosed : ∀ v ∈ C, ∀ w, arr_adjacent v w → w ∈ C ∨ w ∈ F)
    (H L : Finset (Fin 10)) (hdisj : Disjoint H L)
    (_hunion : H ∪ L = Finset.univ) :
    let C_H := C.filter (fun v => lastSym v ∈ H)
    let P_H := C_H.image projLast
    let F_L := F.filter (fun v => lastSym v ∈ L)
    let C_L := C.filter (fun v => lastSym v ∈ L)
    P_H.card * (L.card - 4) ≤ F_L.card + C_L.card := by
  classical
  intro C_H P_H F_L C_L
  let S := P_H.sigma (fun q => L \ wordSymbols q)
  have hScard : P_H.card * (L.card - 4) ≤ S.card := by
    rw [Finset.card_sigma]
    calc
      P_H.card * (L.card - 4) = ∑ _q ∈ P_H, (L.card - 4) := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ q ∈ P_H, (L \ wordSymbols q).card := by
        apply Finset.sum_le_sum
        intro q _
        rw [Finset.card_sdiff]
        have hle : (wordSymbols q ∩ L).card ≤ 4 := by
          calc
            (wordSymbols q ∩ L).card ≤ (wordSymbols q).card :=
              Finset.card_le_card Finset.inter_subset_left
            _ = 4 := by simpa using card_wordSymbols (k := 4) q
        omega
  let f : (Σ _q : ArrVertex 10 4, Fin 10) → ArrVertex 10 5 := fun x =>
    if h : Avoids x.2 x.1 then appendLast x.1 x.2 h else dummy105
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
  have hfinj : Set.InjOn f (S : Set (Σ _q : ArrVertex 10 4, Fin 10)) := by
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


/-- Given the proposed heavy/light accounting, the surviving component
remainder is at most 60. This is only the numerical endpoint: the required
slice-remainder and cross-edge-count estimates must be proved separately. -/
theorem a105_heavy_light_arithmetic_cap
    {h rem f p c : ℕ}
    (hh : h ≤ 2)
    (hrem : rem ≤ if h = 0 then 25 else if h = 1 then 17 else 8)
    (hf : f ≤ if h = 0 then 297 else if h = 1 then 197 else 97)
    (hedge : (6 - h) * p ≤ f + rem)
    (hcomp : c ≤ h * p + rem) :
    c ≤ 60 := by
  interval_cases h <;> simp at * <;> omega

/-- With no heavy slices, the proposed light-remainder total is below 26. -/
theorem a105_no_heavy_remainder_lt_26 {rem c : ℕ}
    (hrem : rem ≤ 25) (hcomp : c ≤ rem) : c < 26 := by omega

end
end Arrangement
