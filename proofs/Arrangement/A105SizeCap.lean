import Arrangement.A105ProfileClosureResearch
import Arrangement.BaseConnectivity
import Arrangement.MixedBoxErase
import Mathlib.Tactic

/-!
# Finite heavy/light slice cap for `A(10,5)`

This module isolates the finite-size slice argument designed to reduce the
component range in the `A(10,5)` extra-connectivity lower bound.  The main
conditional theorem assumes the `A(9,4)` profile lower bounds at the finite
thresholds `20,34,47,56,67,76,84,88,100` and concludes that a surviving
component below the giant scale has at most `60` vertices.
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

/-! ## Finite slice remainder arithmetic -/

/-- The `A(9,4)` profile threshold table relevant to the heavy/light cap. -/
def capProfile94 (r : ℕ) : ℕ :=
  if r = 1 then 20
  else if r = 2 then 34
  else if r = 3 then 47
  else if r = 4 then 56
  else if r = 5 then 67
  else if r = 6 then 76
  else if r = 7 then 84
  else if r = 8 then 88
  else if 9 ≤ r then 100
  else 0

/-- Bound on the remainder of a light slice with `f ≤ 99` faults, read off the
profile thresholds `20,34,47,56,67,76,84,88,100`. -/
def sliceRemBound (f : ℕ) : ℕ :=
  if f < 20 then 0
  else if f < 34 then 1
  else if f < 47 then 2
  else if f < 56 then 3
  else if f < 67 then 4
  else if f < 76 then 5
  else if f < 84 then 6
  else if f < 88 then 7
  else 8

lemma sliceRemBound_le_div11 (f : ℕ) : sliceRemBound f ≤ f / 11 := by
  unfold sliceRemBound
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
lemma capProfile94_gt_of_lt_remBound {f d : ℕ} (hf : f ≤ 99)
    (hd1 : 1 ≤ d) (hd1512 : d ≤ 1512) (hgt : sliceRemBound f < d) :
    f < capProfile94 d := by
  unfold sliceRemBound at hgt
  split_ifs at hgt with h20 h34 h47 h56 h67 h76 h84 h88
  all_goals
    unfold capProfile94
    split_ifs <;> omega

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
    _ = (F.filter (fun v => lastSym v = s)).card := sliceAt_card_eq_filter_card F s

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

/-- A slice of a component, viewed in `A(9,4)`, obeys the finite remainder
bound read off from the `A(9,4)` profile thresholds. -/
lemma slice_component_card_le_remBound
    (hA94 : ∀ r : ℕ, 1 ≤ r → r ≤ 1512 →
      capProfile94 r ≤ boundary_profile r 9 4)
    (F C : Finset (ArrVertex 10 5))
    (hclosed : ∀ v ∈ C, ∀ w, arr_adjacent v w → w ∈ C ∨ w ∈ F)
    (hCcard : C.card ≤ 1512) (s : Fin 10)
    (hf : (F.filter (fun v => lastSym v = s)).card ≤ 99) :
    (C.filter (fun v => lastSym v = s)).card ≤
      sliceRemBound (F.filter (fun v => lastSym v = s)).card := by
  classical
  set f : ℕ := (F.filter (fun v => lastSym v = s)).card with hfdef
  set d : ℕ := (C.filter (fun v => lastSym v = s)).card with hddef
  by_contra hnot
  have hgt : sliceRemBound f < d := Nat.lt_of_not_ge hnot
  have hd1 : 1 ≤ d := by
    unfold sliceRemBound at hgt
    split_ifs at hgt <;> omega
  have hd1512 : d ≤ 1512 := by
    rw [hddef]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hCcard
  let Q : Finset (ArrVertex 10 4) := sliceAt C s
  have hQcard : Q.card = d := by
    rw [hddef]
    exact sliceAt_card_eq_filter_card C s
  let R : Finset (ArrVertex 9 4) :=
    restrictFinset s Q (fun q hq => sliceAt_avoids C s hq)
  have hRcard : R.card = d := by
    rw [card_restrictFinset, hQcard]
  have hprof := hA94 d hd1 hd1512
  have hbp : boundary_profile d 9 4 ≤ external_neighbors R := by
    rw [← hRcard]
    exact boundary_profile_le R rfl
  have hle : external_neighbors R ≤ f := by
    rw [hfdef]
    exact component_slice_boundary_le_faults F C hclosed s
  have hcap : capProfile94 d ≤ f := hprof.trans (hbp.trans hle)
  have hflt : f < capProfile94 d :=
    capProfile94_gt_of_lt_remBound hf hd1 hd1512 hgt
  omega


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


/-- **Finite heavy/light component cap.**  Assuming the `A(9,4)` profile lower
bounds at the thresholds `20,34,47,56,67,76,84,88,100`, any surviving
component of `A(10,5)` below the giant scale and disjoint from its fault set
of size at most `297` has at most `60` vertices. -/
theorem a105_component_cap_of_A94_profile
    (hA94 : ∀ r : ℕ, 1 ≤ r → r ≤ 1512 →
      capProfile94 r ≤ boundary_profile r 9 4)
    (F C : Finset (ArrVertex 10 5))
    (hF : F.card ≤ 297)
    (hclosed : ∀ v ∈ C, ∀ w, arr_adjacent v w → w ∈ C ∨ w ∈ F)
    (hCcard : C.card ≤ 1512) :
    C.card ≤ 60 := by
  classical
  let f : Fin 10 → ℕ := fun s => (F.filter (fun v => lastSym v = s)).card
  let H : Finset (Fin 10) := Finset.univ.filter (fun s => 100 ≤ f s)
  let L : Finset (Fin 10) := Finset.univ.filter (fun s => ¬ 100 ≤ f s)
  have hdisj : Disjoint H L := by
    rw [Finset.disjoint_left]
    intro s hsH hsL
    have h1 := (Finset.mem_filter.mp hsH).2
    have h2 := (Finset.mem_filter.mp hsL).2
    exact h2 h1
  have hunion : H ∪ L = Finset.univ := by
    ext s
    by_cases hs : 100 ≤ f s <;> simp [H, L, hs]
  let C_H := C.filter (fun v => lastSym v ∈ H)
  let C_L := C.filter (fun v => lastSym v ∈ L)
  let F_H := F.filter (fun v => lastSym v ∈ H)
  let F_L := F.filter (fun v => lastSym v ∈ L)
  let P_H := C_H.image projLast
  have hCLcard : C_L.card =
      ∑ s ∈ L, (C.filter (fun v => lastSym v = s)).card := by
    dsimp [C_L]
    exact card_filter_lastSym_mem C L
  have hFLcard : F_L.card =
      ∑ s ∈ L, (F.filter (fun v => lastSym v = s)).card := by
    dsimp [F_L]
    exact card_filter_lastSym_mem F L
  have hFHcard : F_H.card =
      ∑ s ∈ H, (F.filter (fun v => lastSym v = s)).card := by
    dsimp [F_H]
    exact card_filter_lastSym_mem F H
  -- Each light slice of C is bounded by `sliceRemBound`.
  have hCLrem : C_L.card ≤ ∑ s ∈ L, sliceRemBound (f s) := by
    rw [hCLcard]
    apply Finset.sum_le_sum
    intro s hsL
    have hsL' : s ∈ L := hsL
    have hnot : ¬ 100 ≤ f s := (Finset.mem_filter.mp hsL').2
    have hfs : (F.filter (fun v => lastSym v = s)).card ≤ 99 := by
      dsimp [f] at hnot; omega
    simpa [f] using
      slice_component_card_le_remBound hA94 F C hclosed hCcard s hfs
  have hCLdiv : C_L.card ≤ F_L.card / 11 := by
    refine hCLrem.trans ?_
    have h1 : ∑ s ∈ L, sliceRemBound (f s) ≤ ∑ s ∈ L, f s / 11 :=
      Finset.sum_le_sum (fun s _ => sliceRemBound_le_div11 (f s))
    have h2 : ∑ s ∈ L, f s / 11 ≤ (∑ s ∈ L, f s) / 11 :=
      sum_div_le_div_sum (by norm_num) L f
    rw [← hFLcard] at h2
    exact h1.trans h2
  have hCL11 : 11 * C_L.card ≤ F_L.card := by
    simpa [Nat.mul_comm] using Nat.mul_le_of_le_div 11 C_L.card F_L.card hCLdiv
  have hLE : P_H.card * (L.card - 4) ≤ F_L.card + C_L.card := by
    simpa [C_H, P_H, F_L, C_L, f] using light_extension_count F C hclosed H L hdisj hunion
  -- Heavy count and split.
  have hFHge : 100 * H.card ≤ F_H.card := by
    rw [hFHcard]
    have hsum := Finset.card_nsmul_le_sum H (fun s => (F.filter (fun v => lastSym v = s)).card) 100
      (fun s hs => (Finset.mem_filter.mp hs).2)
    simpa [smul_eq_mul, Nat.mul_comm] using hsum
  have hFsplit : F.card = F_H.card + F_L.card := by
    have h1 : (F.filter (fun v => lastSym v ∈ (Finset.univ : Finset (Fin 10)))).card = F.card := by
      congr 1; ext v; simp
    rw [← h1]
    dsimp [F_H, F_L]
    rw [card_filter_lastSym_mem F Finset.univ]
    have hsum : ∑ s ∈ (Finset.univ : Finset (Fin 10)), (F.filter (fun v => lastSym v = s)).card =
        ∑ s ∈ H, (F.filter (fun v => lastSym v = s)).card +
        ∑ s ∈ L, (F.filter (fun v => lastSym v = s)).card := by
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsum, hFHcard, hFLcard]
  have hHle : H.card ≤ 2 := by omega
  have hHplusL : H.card + L.card = 10 := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion] at this
    simpa using this.symm
  have hCsplit : C.card = C_H.card + C_L.card := by
    have h1 : (C.filter (fun v => lastSym v ∈ (Finset.univ : Finset (Fin 10)))).card = C.card := by
      congr 1; ext v; simp
    have hunionC : C_H ∪ C_L = C.filter (fun v => lastSym v ∈ (Finset.univ : Finset (Fin 10))) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, C_H, C_L, Finset.mem_univ, and_true]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hv
        have hl := hv.2
        have : lastSym v ∈ H ∨ lastSym v ∈ L := by
          have := congrArg (fun S => lastSym v ∈ S) hunion
          simpa using this
        rcases this with h | h
        · exact Or.inl ⟨hv.1, h⟩
        · exact Or.inr ⟨hv.1, h⟩
    have hdisjC : Disjoint C_H C_L := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 := (Finset.mem_filter.mp hv1).2
      have h2 := (Finset.mem_filter.mp hv2).2
      exact Finset.disjoint_left.mp hdisj h1 h2
    rw [← h1, ← hunionC]
    exact (Finset.card_union_of_disjoint hdisjC).symm
  have hCHle : C_H.card ≤ H.card * P_H.card := by
    have h1 : C_H.card ≤ (P_H.product H).card := by
      apply Finset.card_le_card_of_injOn (fun v => (projLast v, lastSym v))
      · intro v hv
        have hvC := (Finset.mem_filter.mp hv).1
        have hvH := (Finset.mem_filter.mp hv).2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩, hvH⟩
      · intro a _ b _ h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact eq_of_projLast_eq_of_lastSym_eq h1 h2
    calc
      C_H.card ≤ (P_H.product H).card := h1
      _ = P_H.card * H.card := Finset.card_product _ _
      _ = H.card * P_H.card := Nat.mul_comm _ _
  have hFLle : F_L.card ≤ 297 - 100 * H.card := by omega
  -- Three numerical cases for the number of heavy slices.
  interval_cases hHc : H.card <;> simp_all <;> omega


end
end Arrangement
