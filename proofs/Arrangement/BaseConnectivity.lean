import Arrangement.HullSliceRecurrence
import Arrangement.FreshSymbolCut
import Arrangement.KappaSizeCap

/-!
# Base connectivity of the arrangement graph with few faults

`connected_of_faults_lt_slack`: in `A(n,k)` with `k ≤ n`, deleting fewer than `n − k`
vertices leaves a connected graph.  Proved by induction on `k` via last-coordinate slices
(each slice is an `A(n−1,k−1)` of the same slack) plus a bridge edge between any two slices.
-/

namespace Arrangement.ExtraConnectivity

open Arrangement Arrangement.StarCut Finset

variable {n k m : ℕ}

/-- The slice lift preserves adjacency. -/
lemma arr_adjacent_sliceLift (s : Fin (m + 1)) {q q' : ArrVertex m k}
    (h : arr_adjacent q q') : arr_adjacent (sliceLift s q) (sliceLift s q') := by
  obtain ⟨p, hp, hagree⟩ := adj_pos h
  have hne : sliceLift s q ≠ sliceLift s q' := by
    intro heq
    exact hp (by rw [sliceLift_injective s heq])
  apply adjacent_of_agree_off p.castSucc hne
  intro r hr
  induction r using Fin.lastCases with
  | last => simp
  | cast j =>
    have hj : j ≠ p := fun h' => hr (by rw [h'])
    simp [hagree j hj]

/-- Reachability lifts along `sliceLift`. -/
lemma reach_sliceLift (s : Fin (m + 1)) {Fs : Finset (ArrVertex m k)}
    {F : Finset (ArrVertex (m + 1) (k + 1))}
    (hF : ∀ q, q ∉ Fs → sliceLift s q ∉ F) {a b : ArrVertex m k}
    (h : ReachIn (Finset.univ \ Fs) a b) :
    ReachIn (Finset.univ \ F) (sliceLift s a) (sliceLift s b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨hb, hc, hadj⟩ := hbc
    exact ih.tail ⟨by simpa using hF _ (by simpa using hb), by simpa using hF _ (by simpa using hc),
      arr_adjacent_sliceLift s hadj⟩

/-- **Bridge between two slices.** With fewer than `n − k − 1` faults there is a word `w`
avoiding `s` and `t` whose two last-coordinate extensions are both fault-free. -/
lemma exists_bridge (hk : 1 ≤ k) (s t : Fin n) (hst : s ≠ t)
    (F : Finset (ArrVertex n (k + 1))) (hF : F.card + k + 1 < n) :
    ∃ (w : ArrVertex n k) (hs : Avoids s w) (ht : Avoids t w),
      appendLast w s hs ∉ F ∧ appendLast w t ht ∉ F := by
  classical
  have hcard : Fintype.card (Fin k) ≤ Fintype.card ↥(Finset.univ \ ({s, t} : Finset (Fin n))) := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have : ({s, t} : Finset (Fin n)).card = 2 := Finset.card_pair hst
    simp; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let p0 : Fin k := ⟨0, by omega⟩
  let w0 : Fin k → Fin n := fun i => (e i).1
  have hw0inj : Function.Injective w0 := fun a b h => e.injective (Subtype.ext h)
  have hw0st : ∀ i, w0 i ≠ s ∧ w0 i ≠ t := by
    intro i
    have := (Finset.mem_sdiff.mp (e i).2).2
    simp at this
    exact ⟨fun h => this.1 h, fun h => this.2 h⟩
  set Y : Finset (Fin n) := Finset.univ \ ({s, t} ∪ (Finset.univ.erase p0).image w0) with hY
  have hYcard : F.card + 1 ≤ Y.card := by
    have h1 : (({s, t} : Finset (Fin n)) ∪ (Finset.univ.erase p0).image w0).card ≤ 2 + (k - 1) := by
      calc _ ≤ ({s, t} : Finset (Fin n)).card + ((Finset.univ.erase p0).image w0).card :=
            Finset.card_union_le _ _
        _ ≤ 2 + (k - 1) := by
          have h2 : ({s, t} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
          have h3 : ((Finset.univ.erase p0).image w0).card ≤ k - 1 := by
            calc _ ≤ (Finset.univ.erase p0).card := Finset.card_image_le
              _ = k - 1 := by simp [Finset.card_erase_of_mem]
          omega
    have hYc : Y.card = n - (({s, t} : Finset (Fin n)) ∪
        (Finset.univ.erase p0).image w0).card := by
      rw [hY, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
    omega
  let wy : (y : Fin n) → y ∈ Y → ArrVertex n k := fun y hy =>
    ⟨Function.update w0 p0 y, by
      intro a b hab
      have hyfresh : ∀ i, i ≠ p0 → w0 i ≠ y := by
        intro i hi h
        have := (Finset.mem_sdiff.mp hy).2
        apply this
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, by simp [hi], h⟩)
      by_cases ha : a = p0 <;> by_cases hb : b = p0
      · rw [ha, hb]
      · subst ha
        simp [Function.update_of_ne hb] at hab
        exact absurd hab.symm (hyfresh b hb)
      · subst hb
        simp [Function.update_of_ne ha] at hab
        exact absurd hab (hyfresh a ha)
      · simp [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact hw0inj hab⟩
  have hys : ∀ y (hy : y ∈ Y), y ≠ s ∧ y ≠ t := by
    intro y hy
    have := (Finset.mem_sdiff.mp hy).2
    simp at this
    exact ⟨fun h => this.1 h, fun h => this.2.1 h⟩
  have hws : ∀ y (hy : y ∈ Y), Avoids s (wy y hy) := by
    intro y hy i
    by_cases hi : i = p0
    · subst hi; simpa [wy] using (hys y hy).1
    · simpa [wy, Function.update_of_ne hi] using (hw0st i).1
  have hwt : ∀ y (hy : y ∈ Y), Avoids t (wy y hy) := by
    intro y hy i
    by_cases hi : i = p0
    · subst hi; simpa [wy] using (hys y hy).2
    · simpa [wy, Function.update_of_ne hi] using (hw0st i).2
  by_contra hcon
  push Not at hcon
  have hbad : ∀ y (hy : y ∈ Y), appendLast (wy y hy) s (hws y hy) ∈ F ∨
      appendLast (wy y hy) t (hwt y hy) ∈ F := by
    intro y hy
    by_cases h1 : appendLast (wy y hy) s (hws y hy) ∈ F
    · exact Or.inl h1
    · exact Or.inr (hcon _ (hws y hy) (hwt y hy) h1)
  obtain ⟨y0, hy0⟩ : Y.Nonempty := Finset.card_pos.mp (by omega)
  let g : Fin n → ArrVertex n (k + 1) := fun y =>
    if hy : y ∈ Y then (if appendLast (wy y hy) s (hws y hy) ∈ F then
      appendLast (wy y hy) s (hws y hy) else appendLast (wy y hy) t (hwt y hy))
    else appendLast (wy y0 hy0) s (hws y0 hy0)
  have hgF : ∀ y ∈ Y, g y ∈ F := by
    intro y hy
    simp only [g, hy, dite_true]
    by_cases h1 : appendLast (wy y hy) s (hws y hy) ∈ F
    · simp [h1]
    · simp only [h1, ite_false]
      exact (hbad y hy).resolve_left h1
  have hwy_p0 : ∀ y (hy : y ∈ Y), (wy y hy).1 p0 = y := by
    intro y hy; simp [wy]
  have hginj : Set.InjOn g (Y : Set (Fin n)) := by
    intro y1 h1 y2 h2 h
    have h1' : y1 ∈ Y := h1
    have h2' : y2 ∈ Y := h2
    simp only [g, h1', h2', dite_true] at h
    have hsl : ∀ {a b : ArrVertex n (k + 1)}, a = b → lastSym a = lastSym b := fun h => h ▸ rfl
    by_cases c1 : appendLast (wy y1 h1') s (hws y1 h1') ∈ F <;>
      by_cases c2 : appendLast (wy y2 h2') s (hws y2 h2') ∈ F <;>
      simp only [c1, c2, ite_true, ite_false] at h
    · have := congrArg projLast h
      simp only [projLast_appendLast] at this
      rw [← hwy_p0 y1 h1', ← hwy_p0 y2 h2', this]
    · have := hsl h
      simp only [lastSym_appendLast] at this
      exact absurd this hst
    · have := hsl h
      simp only [lastSym_appendLast] at this
      exact absurd this.symm hst
    · have := congrArg projLast h
      simp only [projLast_appendLast] at this
      rw [← hwy_p0 y1 h1', ← hwy_p0 y2 h2', this]
  have := Finset.card_le_card_of_injOn g (fun y hy => hgF y hy) hginj
  omega

end Arrangement.ExtraConnectivity