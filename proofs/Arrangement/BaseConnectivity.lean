import Mathlib.Data.Fintype.CardEmbedding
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

lemma exists_sliceLift_eq (s : Fin (m + 1)) (x : ArrVertex (m + 1) (k + 1))
    (hx : lastSym x = s) : ∃ q, sliceLift s q = x := by
  have : x ∈ (Finset.univ.image (sliceLift (k := k) s) : Finset _) := by
    rw [sliceLift_image_univ]; simp [hx]
  obtain ⟨q, -, hq⟩ := Finset.mem_image.mp this
  exact ⟨q, hq⟩

/-- **Base connectivity.** Deleting fewer than `n − k` vertices from `A(n,k)` (`k ≥ 1`)
leaves any two survivors connected. -/
theorem connected_of_faults_lt_slack :
    ∀ (k : ℕ), 1 ≤ k → ∀ (n : ℕ) (F : Finset (ArrVertex n k)), F.card + k < n →
      ∀ u v, u ∉ F → v ∉ F → ReachIn (Finset.univ \ F) u v := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro n F hF u v hu hv
    by_cases huv : u = v
    · subst huv; exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      refine ⟨by simpa using hu, by simpa using hv, ?_⟩
      apply adjacent_of_agree_off 0 huv
      intro r hr
      exact absurd (Subsingleton.elim r 0) hr
  | succ k hk ih =>
    intro n F hF u v hu hv
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    classical
    -- reachability inside one slice
    have slice : ∀ (t : Fin (n' + 1)) (a b : ArrVertex (n' + 1) (k + 1)),
        lastSym a = t → lastSym b = t → a ∉ F → b ∉ F →
        ReachIn (Finset.univ \ F) a b := by
      intro t a b ha hb haF hbF
      obtain ⟨qa, rfl⟩ := exists_sliceLift_eq t a ha
      obtain ⟨qb, rfl⟩ := exists_sliceLift_eq t b hb
      let Ft : Finset (ArrVertex n' k) := Finset.univ.filter (fun q => sliceLift t q ∈ F)
      have hFt : Ft.card ≤ F.card := by
        apply Finset.card_le_card_of_injOn (sliceLift t)
        · intro q hq; simpa [Ft] using hq
        · intro x _ y _ h; exact sliceLift_injective t h
      have := ih n' Ft (by omega) qa qb (by simpa [Ft] using haF) (by simpa [Ft] using hbF)
      exact reach_sliceLift t (F := F) (fun q hq => by simpa [Ft] using hq) this
    by_cases hst : lastSym u = lastSym v
    · exact slice _ u v rfl hst.symm hu hv
    · obtain ⟨w, hs, ht, ha, hb⟩ := exists_bridge (by omega) (lastSym u) (lastSym v) hst F
        (by omega)
      have hadj : arr_adjacent (appendLast w (lastSym u) hs) (appendLast w (lastSym v) ht) := by
        have hne : appendLast w (lastSym u) hs ≠ appendLast w (lastSym v) ht := by
          intro h; exact hst (by simpa using congrArg lastSym h)
        apply adjacent_of_agree_off (Fin.last k) hne
        intro r hr
        induction r using Fin.lastCases with
        | last => exact absurd rfl hr
        | cast j => simp
      have h1 := slice (lastSym u) u _ rfl (by simp) hu ha
      have h2 := slice (lastSym v) _ v (by simp) rfl hb hv
      exact (h1.tail ⟨by simpa using ha, by simpa using hb, hadj⟩).trans h2

/-- **Counting bridge.** If `F` is smaller than `(n-2+1-k)^k`, some word `w` avoiding `s,t`
has both last-coordinate extensions outside `F`. -/
lemma exists_bridge_pow (s t : Fin n) (hst : s ≠ t)
    (F : Finset (ArrVertex n (k + 1))) (hF : F.card < (n - 2 + 1 - k) ^ k) :
    ∃ (w : ArrVertex n k) (hs : Avoids s w) (ht : Avoids t w),
      appendLast w s hs ∉ F ∧ appendLast w t ht ∉ F := by
  classical
  let W : Finset (ArrVertex n k) := Finset.univ.filter (fun w => Avoids s w ∧ Avoids t w)
  let Sc : Finset (Fin n) := Finset.univ \ {s, t}
  have hSc : Sc.card = n - 2 := by
    simp only [Sc]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hst]
  let Φ : (Fin k ↪ ↥Sc) → ArrVertex n k := fun e => ⟨fun i => (e i).1, by
    intro a b h; exact e.injective (Subtype.ext h)⟩
  have hΦinj : Function.Injective Φ := by
    intro e1 e2 h
    apply Function.Embedding.ext
    intro i
    have := congrFun (congrArg Subtype.val h) i
    simpa [Φ] using this
  have hΦW : ∀ e, Φ e ∈ W := by
    intro e
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
    have hm : ∀ i, (e i).1 ∉ ({s, t} : Finset (Fin n)) := fun i =>
      (Finset.mem_sdiff.mp (e i).2).2
    refine ⟨fun i h => hm i ?_, fun i h => hm i ?_⟩
    · have h' : (e i).1 = s := h
      simp [h']
    · have h' : (e i).1 = t := h
      simp [h']
  have hdesc : (n - 2).descFactorial k ≤ W.card := by
    have h1 : Fintype.card (Fin k ↪ ↥Sc) = (n - 2).descFactorial k := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, hSc]
    rw [← h1, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn Φ (fun e _ => hΦW e) (fun a _ b _ h => hΦinj h)
  have hpow : (n - 2 + 1 - k) ^ k ≤ (n - 2).descFactorial k := Nat.pow_sub_le_descFactorial _ _
  have hWcard : F.card < W.card := by omega
  obtain ⟨w0, hw0⟩ : W.Nonempty := Finset.card_pos.mp (by omega)
  have hWmem : ∀ w ∈ W, Avoids s w ∧ Avoids t w := fun w hw => by simpa [W] using hw
  by_contra hcon
  push Not at hcon
  let g : ArrVertex n k → ArrVertex n (k + 1) := fun w =>
    if h : Avoids s w ∧ Avoids t w then
      (if appendLast w s h.1 ∈ F then appendLast w s h.1 else appendLast w t h.2)
    else appendLast w0 s (hWmem w0 hw0).1
  have hgF : ∀ w ∈ W, g w ∈ F := by
    intro w hw
    have h := hWmem w hw
    simp only [g, h, and_self, dite_true]
    by_cases h1 : appendLast w s h.1 ∈ F
    · simp [h1]
    · simp only [h1, ite_false]
      exact hcon w h.1 h.2 h1
  have hginj : Set.InjOn g (W : Set (ArrVertex n k)) := by
    intro w1 h1 w2 h2 h
    have h1' := hWmem w1 h1
    have h2' := hWmem w2 h2
    simp only [g, h1', h2', and_self, dite_true] at h
    by_cases c1 : appendLast w1 s h1'.1 ∈ F <;> by_cases c2 : appendLast w2 s h2'.1 ∈ F <;>
      simp only [c1, c2, ite_true, ite_false] at h
    · simpa using congrArg projLast h
    · have := congrArg lastSym h
      simp only [lastSym_appendLast] at this
      exact absurd this hst
    · have := congrArg lastSym h
      simp only [lastSym_appendLast] at this
      exact absurd this.symm hst
    · simpa using congrArg projLast h
  have := Finset.card_le_card_of_injOn g (fun w hw => hgF w hw) hginj
  omega

/-- A slice with few faults (fewer than the slack) is internally connected. -/
lemma slice_reach_light {n' k : ℕ} (hk : 1 ≤ k) (F : Finset (ArrVertex (n' + 1) (k + 1)))
    (t : Fin (n' + 1)) (hlight : (F.filter (fun v => lastSym v = t)).card + k < n')
    (a b : ArrVertex (n' + 1) (k + 1)) (ha : lastSym a = t) (hb : lastSym b = t)
    (haF : a ∉ F) (hbF : b ∉ F) : ReachIn (Finset.univ \ F) a b := by
  classical
  obtain ⟨qa, rfl⟩ := exists_sliceLift_eq t a ha
  obtain ⟨qb, rfl⟩ := exists_sliceLift_eq t b hb
  let Ft : Finset (ArrVertex n' k) := Finset.univ.filter (fun q => sliceLift t q ∈ F)
  have hFt : Ft.card ≤ (F.filter (fun v => lastSym v = t)).card := by
    apply Finset.card_le_card_of_injOn (sliceLift t)
    · intro q hq
      have : sliceLift t q ∈ F := by simpa [Ft] using hq
      simp [this]
    · intro x _ y _ h; exact sliceLift_injective t h
  have := connected_of_faults_lt_slack k hk n' Ft (by omega) qa qb
    (by simpa [Ft] using haF) (by simpa [Ft] using hbF)
  exact reach_sliceLift t (F := F) (fun q hq => by simpa [Ft] using hq) this

/-- **Light-slice giant component.** Surviving vertices in two light slices (each with fewer
faults than the slack) are connected, when words have length `k ≥ 2`. -/
theorem light_slices_reach {n' k : ℕ} (hk : 2 ≤ k) (F : Finset (ArrVertex (n' + 1) (k + 1)))
    (s t : Fin (n' + 1))
    (hs : (F.filter (fun v => lastSym v = s)).card < n' - k)
    (ht : (F.filter (fun v => lastSym v = t)).card < n' - k)
    (a b : ArrVertex (n' + 1) (k + 1)) (ha : lastSym a = s) (hb : lastSym b = t)
    (haF : a ∉ F) (hbF : b ∉ F) : ReachIn (Finset.univ \ F) a b := by
  classical
  have slice : ∀ (t : Fin (n' + 1)), (F.filter (fun v => lastSym v = t)).card < n' - k →
      ∀ a b, lastSym a = t → lastSym b = t → a ∉ F → b ∉ F → ReachIn (Finset.univ \ F) a b :=
    fun t h a b ha hb haF hbF =>
      slice_reach_light (by omega) F t (by omega) a b ha hb haF hbF
  by_cases hst : s = t
  · subst hst; exact slice s hs a b ha hb haF hbF
  · let F' := F.filter (fun v => lastSym v = s ∨ lastSym v = t)
    have hF'card : F'.card ≤ (F.filter (fun v => lastSym v = s)).card +
        (F.filter (fun v => lastSym v = t)).card := by
      have : F' = F.filter (fun v => lastSym v = s) ∪ F.filter (fun v => lastSym v = t) := by
        ext v; simp [F', Finset.mem_filter]; tauto
      rw [this]; exact Finset.card_union_le _ _
    set m := n' - k with hm
    have hm1 : 1 ≤ m := by omega
    have hmk : m ^ 2 ≤ m ^ k := Nat.pow_le_pow_right hm1 hk
    have hsq : F'.card < (n' + 1 - 2 + 1 - k) ^ k := by
      have : n' + 1 - 2 + 1 - k = m := by omega
      rw [this]; nlinarith
    obtain ⟨w, hws, hwt, h1, h2⟩ := exists_bridge_pow s t hst F' hsq
    have h1F : appendLast w s hws ∉ F := fun h => h1 (by simp [F', h])
    have h2F : appendLast w t hwt ∉ F := fun h => h2 (by simp [F', h])
    have hadj : arr_adjacent (appendLast w s hws) (appendLast w t hwt) := by
      have hne : appendLast w s hws ≠ appendLast w t hwt := by
        intro h; exact hst (by simpa using congrArg lastSym h)
      apply adjacent_of_agree_off (Fin.last k) hne
      intro r hr
      induction r using Fin.lastCases with
      | last => exact absurd rfl hr
      | cast j => simp
    have r1 := slice s hs a _ ha (by simp) haF h1F
    have r2 := slice t ht _ b (by simp) hb h2F hbF
    exact (r1.tail ⟨by simpa using h1F, by simpa using h2F, hadj⟩).trans r2

/-- Pure arithmetic of the remainder cap. -/
lemma remainder_arith (B0 h p m : ℕ) (hh1 : 1 ≤ h) (hhB : h ≤ B0) (hm : B0 ^ 2 ≤ m)
    (hineq : (m + 1 - h) * p + h * m ≤ B0 * m) : p + h ≤ B0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, rfl⟩ : ∃ a, B0 = h + a := ⟨B0 - h, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, p = a + 1 + r := ⟨p - a - 1, by omega⟩
  have hmB : h + a ≤ m := by nlinarith
  obtain ⟨c, hc⟩ : ∃ c, m = h + a + c := ⟨m - h - a, by omega⟩
  have h1 : m + 1 - h = a + c + 1 := by omega
  rw [h1, hc] at hineq
  rw [hc] at hm
  nlinarith [Nat.zero_le (a * r), Nat.zero_le (c * r), Nat.zero_le (h * a)]

/-- **Non-giant component cap.** A closed set `C` of survivors lying entirely in heavy slices
has `4|C| ≤ B₀²`. -/
theorem nongiant_bound {n' k : ℕ} (B0 : ℕ) (hB : 1 ≤ B0)
    (F : Finset (ArrVertex (n' + 1) (k + 1))) (hm : B0 ^ 2 ≤ n' - k)
    (hF : F.card ≤ B0 * (n' - k))
    (C : Finset (ArrVertex (n' + 1) (k + 1))) (hCne : C.Nonempty)
    (hclosed : ∀ v ∈ C, ∀ w, arr_adjacent v w → w ∈ C ∨ w ∈ F)
    (hheavy : ∀ v ∈ C, n' - k ≤ (F.filter (fun u => lastSym u = lastSym v)).card) :
    4 * C.card ≤ B0 ^ 2 := by
  classical
  set m := n' - k with hmdef
  have hm1 : 1 ≤ m := by nlinarith
  let H : Finset (Fin (n' + 1)) :=
    Finset.univ.filter (fun s => m ≤ (F.filter (fun u => lastSym u = s)).card)
  have hHmem : ∀ s, s ∈ H ↔ m ≤ (F.filter (fun u => lastSym u = s)).card := by
    intro s; simp [H]
  let FH := F.filter (fun u => lastSym u ∈ H)
  let FL := F.filter (fun u => lastSym u ∉ H)
  have hsplit : FH.card + FL.card = F.card := Finset.card_filter_add_card_filter_not _
  have hFH : H.card * m ≤ FH.card := by
    have h1 : FH.card = ∑ s ∈ H, (FH.filter (fun u => lastSym u = s)).card :=
      Finset.card_eq_sum_card_fiberwise (f := lastSym) (fun x hx => (Finset.mem_filter.mp hx).2)
    have h2 : ∀ s ∈ H, FH.filter (fun u => lastSym u = s) = F.filter (fun u => lastSym u = s) := by
      intro s hs; ext u; simp only [FH, Finset.mem_filter]
      constructor
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, b ▸ hs⟩, b⟩
    rw [h1]
    calc H.card * m = H.card • m := by simp
      _ ≤ _ := Finset.card_nsmul_le_sum _ _ _ (fun s hs => by rw [h2 s hs]; exact (hHmem s).mp hs)
  have hhB : H.card ≤ B0 := by
    have : H.card * m ≤ B0 * m := by omega
    exact Nat.le_of_mul_le_mul_right this hm1
  have hCH : ∀ v ∈ C, lastSym v ∈ H := fun v hv => (hHmem _).mpr (hheavy v hv)
  obtain ⟨v0, hv0⟩ := hCne
  have hh1 : 1 ≤ H.card := Finset.card_pos.mpr ⟨_, hCH v0 hv0⟩
  let P := C.image projLast
  have hCP : C.card ≤ P.card * H.card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun v => (projLast v, lastSym v))
    · intro v hv
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hv, hCH v hv⟩
    · intro u _ v _ h
      simp only [Prod.mk.injEq] at h
      exact eq_of_projLast_eq_of_lastSym_eq h.1 h.2
  -- each projection has many light extensions
  let T : ArrVertex (n' + 1) k → Finset (Fin (n' + 1)) := fun q =>
    Finset.univ.filter (fun t => t ∉ H ∧ Avoids t q)
  have hT : ∀ q, m + 1 - H.card ≤ (T q).card := by
    intro q
    have hsub : (Finset.univ \ H) \ (Finset.univ.image q.1) ⊆ T q := by
      intro t ht
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists] at ht
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ht.1, fun i hi => ht.2 i hi⟩
    have h1 := Finset.card_le_card hsub
    have h2 : ((Finset.univ \ H) \ (Finset.univ.image q.1)).card ≥
        (Finset.univ \ H).card - (Finset.univ.image q.1).card := Finset.le_card_sdiff _ _
    have h3 : (Finset.univ \ H).card = n' + 1 - H.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h4 : (Finset.univ.image q.1).card ≤ k := by
      calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := by simp
    omega
  have hinj : P.card * (m + 1 - H.card) ≤ FL.card := by
    let S := P.sigma T
    have hS : P.card * (m + 1 - H.card) ≤ S.card := by
      rw [Finset.card_sigma]
      calc P.card * (m + 1 - H.card) = P.card • (m + 1 - H.card) := by simp
        _ ≤ _ := Finset.card_nsmul_le_sum _ _ _ (fun q _ => hT q)
    refine hS.trans ?_
    let f : (Σ _ : ArrVertex (n' + 1) k, Fin (n' + 1)) → ArrVertex (n' + 1) (k + 1) := fun x =>
      if hA : Avoids x.2 x.1 then appendLast x.1 x.2 hA else v0
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      obtain ⟨q, t⟩ := x
      have hx1 := (Finset.mem_sigma.mp hx).1
      have hx2 := (Finset.mem_sigma.mp hx).2
      obtain ⟨v, hv, hvq⟩ := Finset.mem_image.mp hx1
      obtain ⟨htH, hA⟩ := (Finset.mem_filter.mp hx2).2
      simp only [f, hA, dite_true]
      have hp : projLast v = projLast (appendLast q t hA) := by rw [projLast_appendLast, hvq]
      have hl : lastSym v ≠ lastSym (appendLast q t hA) := by
        rw [lastSym_appendLast]; intro h; exact htH (h ▸ hCH v hv)
      rcases hclosed v hv _ (arr_adjacent_of_projLast_eq_of_lastSym_ne hp hl) with hc | hf
      · exact absurd (by simpa using hCH _ hc) htH
      · exact Finset.mem_filter.mpr ⟨hf, by rw [lastSym_appendLast]; exact htH⟩
    · rintro ⟨q, t⟩ hx ⟨q', t'⟩ hx' h
      have hA := ((Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2).2
      have hA' := ((Finset.mem_filter.mp (Finset.mem_sigma.mp hx').2).2).2
      simp only [f, hA, hA', dite_true] at h
      have e1 := congrArg projLast h
      have e2 := congrArg lastSym h
      simp only [projLast_appendLast, lastSym_appendLast] at e1 e2
      subst e1; subst e2; rfl
  have hFL : FL.card + H.card * m ≤ B0 * m := by omega
  have hP : P.card + H.card ≤ B0 := by
    apply remainder_arith B0 H.card P.card m hh1 hhB hm
    nlinarith
  have : C.card ≤ P.card * H.card := hCP
  nlinarith [sq_nonneg ((H.card : ℤ) - P.card)]

lemma card_arrVertex_eq (n k : ℕ) :
    Fintype.card (ArrVertex n k) = Nat.descFactorial n k := by
  let e : ArrVertex n k ≃ (Fin k ↪ Fin n) :=
    { toFun := fun v => ⟨v.val, v.property⟩
      invFun := fun e => ⟨e, e.injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq]
  simp

/-- **Large-slack remainder cap.** In `A(n'+1, k+1)` with `k ≥ 2`, `m = n'-k ≥ B₀²`, a
`g`-extra cut `F` with `|F| ≤ B₀·m` leaves a component `C` of at least `g+1` vertices with
`4|C| ≤ B₀²`. -/
theorem gExtraCut_remainder_cap {n' k g : ℕ} (hk : 2 ≤ k) (B0 : ℕ) (hB : 1 ≤ B0)
    (F : Finset (ArrVertex (n' + 1) (k + 1))) (hcut : IsGExtraCut F g)
    (hm : B0 ^ 2 ≤ n' - k) (hF : F.card ≤ B0 * (n' - k)) :
    ∃ C : Finset (ArrVertex (n' + 1) (k + 1)),
      g + 1 ≤ C.card ∧ 4 * C.card ≤ B0 ^ 2 ∧ boundary C ⊆ F := by
  classical
  set m := n' - k with hmdef
  have hm1 : 1 ≤ m := by nlinarith
  -- a light symbol exists
  obtain ⟨s0, hs0⟩ : ∃ s0 : Fin (n' + 1), (F.filter (fun u => lastSym u = s0)).card < m := by
    by_contra hcon
    push Not at hcon
    have h1 : F.card = ∑ s : Fin (n' + 1), (F.filter (fun u => lastSym u = s)).card :=
      Finset.card_eq_sum_card_fiberwise (f := lastSym) (fun _ _ => Finset.mem_univ _)
    have h2 : (n' + 1) • m ≤ ∑ s : Fin (n' + 1), (F.filter (fun u => lastSym u = s)).card := by
      have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin (n' + 1)))
        (fun s => (F.filter (fun u => lastSym u = s)).card) m (fun s _ => hcon s)
      simpa using this
    have h3 : (n' + 1) * m ≤ B0 * m := by simp only [smul_eq_mul] at h2; omega
    have h4 : n' + 1 ≤ B0 := Nat.le_of_mul_le_mul_right h3 hm1
    have h5 : B0 ≤ B0 ^ 2 := by nlinarith
    omega
  -- a light survivor exists
  obtain ⟨z0, hz0s, hz0F⟩ : ∃ z0 : ArrVertex (n' + 1) (k + 1), lastSym z0 = s0 ∧ z0 ∉ F := by
    by_contra hcon
    push Not at hcon
    let Ft : Finset (ArrVertex n' k) := Finset.univ.filter (fun q => sliceLift s0 q ∈ F)
    have hFt : Ft.card ≤ (F.filter (fun v => lastSym v = s0)).card := by
      apply Finset.card_le_card_of_injOn (sliceLift s0)
      · intro q hq
        have : sliceLift s0 q ∈ F := by simpa [Ft] using hq
        simp [this]
      · intro x _ y _ h; exact sliceLift_injective s0 h
    have hall : Ft = Finset.univ := by
      ext q; simp only [Ft, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hcon _ (sliceLift_lastSym s0 q)
    have hc : Ft.card = Nat.descFactorial n' k := by
      rw [hall, Finset.card_univ, card_arrVertex_eq]
    have hp : (n' + 1 - k) ^ k ≤ Nat.descFactorial n' k := Nat.pow_sub_le_descFactorial _ _
    have hp1 : m + 1 ≤ (n' + 1 - k) ^ k := by
      have : n' + 1 - k = m + 1 := by omega
      rw [this]
      calc m + 1 = (m + 1) ^ 1 := by simp
        _ ≤ (m + 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  -- separated pair; pick one not reachable from z0
  obtain ⟨x, hx, y, hy, hsep⟩ := hcut.1
  have hz0T : z0 ∈ Finset.univ \ F := by simpa using hz0F
  obtain ⟨w, hwT, hw⟩ : ∃ w ∈ Finset.univ \ F, ¬ ReachIn (Finset.univ \ F) z0 w := by
    by_cases hxr : ReachIn (Finset.univ \ F) z0 x
    · refine ⟨y, hy, fun hyr => hsep ?_⟩
      exact (ReachIn.symm hxr).trans hyr
    · exact ⟨x, hx, hxr⟩
  let C := componentIn (Finset.univ \ F) w
  have hCg : g + 1 ≤ C.card := hcut.2 w hwT
  have hCne : C.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hwT, Relation.ReflTransGen.refl⟩⟩
  have hCmem : ∀ v, v ∈ C ↔ v ∈ Finset.univ \ F ∧ ReachIn (Finset.univ \ F) w v := by
    intro v; simp [C, componentIn]
  have hclosed : ∀ v ∈ C, ∀ u, arr_adjacent v u → u ∈ C ∨ u ∈ F := by
    intro v hv u hadj
    by_cases huF : u ∈ F
    · exact Or.inr huF
    · left
      obtain ⟨hvT, hwv⟩ := (hCmem v).mp hv
      exact (hCmem u).mpr ⟨by simpa using huF,
        hwv.tail ⟨hvT, by simpa using huF, hadj⟩⟩
  refine ⟨C, hCg, nongiant_bound B0 hB F hm hF C hCne hclosed ?_, ?_⟩
  · intro v hv
    by_contra hlt
    push Not at hlt
    obtain ⟨hvT, hwv⟩ := (hCmem v).mp hv
    have hvF : v ∉ F := by simpa using hvT
    have := light_slices_reach hk F s0 (lastSym v) hs0 hlt z0 v hz0s rfl hz0F hvF
    exact hw (this.trans (ReachIn.symm hwv))
  · intro u hu
    obtain ⟨-, huC, x, hxC, hadj⟩ := Finset.mem_filter.mp hu
    exact (hclosed x hxC u hadj).resolve_left huC

/-- **Capped profile bridge.** At large slack it suffices to bound the boundary profile on
`[g+1, B₀²/4]`, rather than up to half the volume. -/
theorem kappa_ge_of_capped_profile {n' k g LB : ℕ} (hk : 2 ≤ k) (B0 : ℕ) (hB : 1 ≤ B0)
    (hm : B0 ^ 2 ≤ n' - k) (hLB : LB ≤ B0 * (n' - k) + 1)
    (hprof : ∀ r : ℕ, g + 1 ≤ r → 4 * r ≤ B0 ^ 2 →
      LB ≤ boundary_profile r (n' + 1) (k + 1)) :
    (LB : ℕ∞) ≤ kappa g (n' + 1) (k + 1) := by
  classical
  unfold kappa
  apply le_iInf
  intro F
  apply le_iInf
  intro hcut
  by_contra hlt
  push Not at hlt
  have hFlt : F.card < LB := by exact_mod_cast hlt
  obtain ⟨C, hCg, hC4, hbd⟩ := gExtraCut_remainder_cap hk B0 hB F hcut hm (by omega)
  have h1 := hprof C.card hCg hC4
  have h2 := boundary_profile_le (n := n' + 1) (k := k + 1) C rfl
  have h3 : external_neighbors C ≤ F.card := by
    rw [← card_boundary C]; exact Finset.card_le_card hbd
  omega

end Arrangement.ExtraConnectivity
