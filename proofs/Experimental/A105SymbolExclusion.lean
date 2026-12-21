import Experimental.A105BootstrapWalk
import Arrangement.StarCut

/-!
# Symbol exclusion: `r = 30, 31, 32` of the `A(10,5)` window

Plain slice recursion lets the pool absorb the whole boundary of every small
slice.  It cannot: pool words that use the symbol `s0` are not in the slice
`s0`, so at most `|P| - |Q_{s0}|` of them exist, while every vertex of another
slice has `k` neighbors that use `s0`.  If a vertex of another slice avoids
`s0`, this forces at least `k - (|P| - |Q_{s0}|)` boundary words outside the
pool; if it contains `s0`, replacing one of the other `k-1` coordinates by an
unused symbol other than `s` forces `(k-1)(n-k-1) + 1 - (|P| - |Q_{s0}|)`
instead.  The largest slice keeps its own profile term in the coupled list.
Applied first at `A(8,3) → A(9,4)` this raises `Φ_{9,4}(19..26)` (with `low94'`
up to `148, 155, 159` at volumes `19, 20, 21`), and then at
`A(9,4) → A(10,5)` it closes `30..32`, leaving `[26,29]`.
Numeric check: `scripts/a105_coupled_bound.py`.
-/

namespace Arrangement.Bootstrap
open Arrangement Finset

open scoped Classical in
/-- **Symbol exclusion, avoiding case.** If a vertex `q` of a nonempty
secondary slice `s ≠ s0` avoids `s0`, its `k` single-coordinate replacements
by `s0` force `k - (|P| - |Q_{s0}|)` boundary words outside the pool. -/
lemma symbol_exclusion_avoids_freq {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1))) {s s0 : Fin n} (hs : s ≠ s0)
    {q : ArrVertex n k} (hq : q ∈ sliceAt S s) (hq0 : Avoids s0 q) :
    k ≤ (sliceBdryOutside S s).card +
      ((projectionPool S).filter (fun w => ¬ Avoids s0 w)).card := by
  have hqs : Avoids s q := sliceAt_avoids S s hq
  have hqP : q ∈ projectionPool S := sliceAt_subset_pool S s hq
  have hq0f : ∀ p, q.1 p ≠ s0 := fun p => hq0 p
  let w : Fin k → ArrVertex n k := fun p => StarCut.setPos q p s0 hq0f
  have hwinj : Function.Injective w := by
    intro a b hab
    by_contra h
    have h1 := congrArg (fun x : ArrVertex n k => x.1 a) hab
    dsimp only [w] at h1
    rw [StarCut.setPos_same, StarCut.setPos_other _ _ _ _ h] at h1
    exact hq0f a h1.symm
  let W : Finset (ArrVertex n k) := univ.image w
  have hWcard : W.card = k := by
    dsimp only [W]
    rw [Finset.card_image_of_injective _ hwinj]
    simp
  have hWsub : W ⊆ sliceBdryOutside S s ∪
      (projectionPool S).filter (fun w => ¬ Avoids s0 w) := by
    intro x hx
    rw [mem_union, mem_filter]
    rw [Finset.mem_image] at hx
    obtain ⟨p, -, rfl⟩ := hx
    have hw_s : Avoids s (w p) := by
      intro i
      by_cases hi : i = p
      · subst hi
        dsimp only [w]
        rw [StarCut.setPos_same]
        exact hs.symm
      · dsimp only [w]
        rw [StarCut.setPos_other _ _ _ _ hi]
        exact hqs i
    have hw_not0 : ¬ Avoids s0 (w p) := by
      intro ha
      exact ha p (by dsimp only [w]; rw [StarCut.setPos_same])
    by_cases hP : w p ∈ projectionPool S
    · exact Or.inr ⟨hP, hw_not0⟩
    · refine Or.inl (mem_sliceBdryOutside.mpr ⟨hw_s, ?_, ⟨q, hq, ?_⟩, hP⟩)
      · intro hmem
        exact hP (sliceAt_subset_pool S s hmem)
      · exact StarCut.adj_setPos q p s0 hq0f
  exact (hWcard ▸ card_le_card hWsub).trans (card_union_le _ _)

open scoped Classical in
/-- **Symbol exclusion, containing case.** If a vertex `q` of a nonempty
secondary slice `s ≠ s0` already contains `s0`, then `q` together with the
`(k-1)(n-k-1)` single-coordinate replacements by unused symbols other than `s`
still contain `s0`, giving the sharper `(k-1)(n-k-1) + 1` bound. -/
lemma symbol_exclusion_contains_freq {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1))) {s s0 : Fin n}
    {q : ArrVertex n k} (hq : q ∈ sliceAt S s) (hq0 : ¬ Avoids s0 q) :
    (k - 1) * (n - k - 1) + 1 ≤ (sliceBdryOutside S s).card +
      ((projectionPool S).filter (fun w => ¬ Avoids s0 w)).card := by
  have hqs : Avoids s q := sliceAt_avoids S s hq
  have hqP : q ∈ projectionPool S := sliceAt_subset_pool S s hq
  obtain ⟨p0, hp0⟩ : ∃ p0, q.1 p0 = s0 := by
    by_contra h
    apply hq0
    intro i hi
    exact h ⟨i, hi⟩
  let T : Finset (Fin k) := univ.filter (fun p => p ≠ p0)
  have hTcard : T.card = k - 1 := by
    have hTeq : T = univ.erase p0 := by
      ext p
      simp [T, Finset.mem_erase, Ne]
    rw [hTeq, Finset.card_erase_of_mem (mem_univ p0)]
    simp
  let U : Finset (Fin n) :=
    univ.filter (fun t => (∀ r : Fin k, q.1 r ≠ t) ∧ t ≠ s)
  have hUcard : U.card = n - k - 1 := by
    let I : Finset (Fin n) := univ.image q.1
    have hIcard : I.card = k := by
      dsimp only [I]
      rw [Finset.card_image_of_injective _ q.property]
      simp
    have hsI : s ∉ I := by
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨r, -, hr⟩ := hmem
      exact hqs r hr
    have hUeq : U = univ \ (I ∪ {s}) := by
      ext t
      simp only [U, I, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
        Finset.mem_singleton, not_or, not_exists]
    have hdisj : Disjoint I ({s} : Finset (Fin n)) := by
      rw [Finset.disjoint_left]
      intro t htI htS
      rw [Finset.mem_singleton] at htS
      subst htS
      exact hsI htI
    rw [hUeq, Finset.card_sdiff]
    have hinter : (I ∪ {s}) ∩ Finset.univ = I ∪ {s} := by simp
    rw [hinter, Finset.card_union_of_disjoint hdisj, hIcard]
    simp
    omega
  let f : Fin k × Fin n → ArrVertex n k := fun pt =>
    if h : ∀ r : Fin k, q.1 r ≠ pt.2 then StarCut.setPos q pt.1 pt.2 h else q
  let Dom : Finset (Fin k × Fin n) := T.product U
  have hDomcard : Dom.card = (k - 1) * (n - k - 1) := by
    dsimp only [Dom]
    rw [show (T.product U).card = T.card * U.card from Finset.card_product T U, hTcard, hUcard]
  let W : Finset (ArrVertex n k) := Dom.image f
  have hf_eq_U : ∀ pt ∈ Dom, ∀ (h : ∀ r : Fin k, q.1 r ≠ pt.2),
      f pt = StarCut.setPos q pt.1 pt.2 h := by
    intro pt hpt h
    have hmemU : pt.2 ∈ U := (Finset.mem_product.mp hpt).2
    have hh : ∀ r : Fin k, q.1 r ≠ pt.2 := by
      dsimp only [U] at hmemU
      rw [Finset.mem_filter] at hmemU
      exact hmemU.2.1
    dsimp only [f]
    rw [dite_eq_left hh]
  have hWcard : W.card = (k - 1) * (n - k - 1) := by
    dsimp only [W]
    rw [Finset.card_image_of_injOn]
    · exact hDomcard
    · intro pt hpt pt' hpt' heq
      rcases pt with ⟨p, t⟩
      rcases pt' with ⟨p', t'⟩
      have hpT : p ∈ T := (Finset.mem_product.mp hpt).1
      have htU : t ∈ U := (Finset.mem_product.mp hpt).2
      have hp'T : p' ∈ T := (Finset.mem_product.mp hpt').1
      have ht'U : t' ∈ U := (Finset.mem_product.mp hpt').2
      have hp_ne : p ≠ p0 := by simpa [T] using hpT
      have ht_avoid : ∀ r : Fin k, q.1 r ≠ t := by
        dsimp only [U] at htU
        rw [Finset.mem_filter] at htU
        exact htU.2.1
      have ht'_avoid : ∀ r : Fin k, q.1 r ≠ t' := by
        dsimp only [U] at ht'U
        rw [Finset.mem_filter] at ht'U
        exact ht'U.2.1
      have hf1 : f (p, t) = StarCut.setPos q p t ht_avoid := hf_eq_U (p, t) hpt ht_avoid
      have hf2 : f (p', t') = StarCut.setPos q p' t' ht'_avoid :=
        hf_eq_U (p', t') hpt' ht'_avoid
      rw [hf1, hf2] at heq
      by_cases hpp : p = p'
      · subst hpp
        have hv := congrArg (fun x : ArrVertex n k => x.1 p) heq
        rw [StarCut.setPos_same, StarCut.setPos_same] at hv
        exact Prod.ext rfl hv
      · exfalso
        have hv := congrArg (fun x : ArrVertex n k => x.1 p) heq
        have h2 : (StarCut.setPos q p' t' ht'_avoid).1 p = q.1 p :=
          StarCut.setPos_other q p' t' ht'_avoid hpp
        rw [StarCut.setPos_same, h2] at hv
        exact ht_avoid p hv.symm
  have hW_props : ∀ w ∈ W, Avoids s w ∧ ¬ Avoids s0 w ∧
      arr_adjacent q w ∧ w ≠ q := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨pt, hpt, rfl⟩ := hw
    rcases pt with ⟨p, t⟩
    have hpT : p ∈ T := (Finset.mem_product.mp hpt).1
    have htU : t ∈ U := (Finset.mem_product.mp hpt).2
    have hp_ne : p ≠ p0 := by simpa [T] using hpT
    have ht_avoid : ∀ r : Fin k, q.1 r ≠ t := by
      dsimp only [U] at htU
      rw [Finset.mem_filter] at htU
      exact htU.2.1
    have ht_ne_s : t ≠ s := by
      dsimp only [U] at htU
      rw [Finset.mem_filter] at htU
      exact htU.2.2
    have hfeq : f (p, t) = StarCut.setPos q p t ht_avoid := hf_eq_U (p, t) hpt ht_avoid
    rw [hfeq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r
      by_cases hr : r = p
      · subst hr
        rw [StarCut.setPos_same]
        exact ht_ne_s
      · rw [StarCut.setPos_other _ _ _ _ hr]
        exact hqs r
    · intro ha
      exact ha p0 (by
        rw [StarCut.setPos_other q p t ht_avoid (Ne.symm hp_ne)]
        exact hp0)
    · exact StarCut.adj_setPos q p t ht_avoid
    · intro heq
      have hv := congrArg (fun x : ArrVertex n k => x.1 p) heq
      rw [StarCut.setPos_same] at hv
      exact ht_avoid p hv.symm
  have hqnotW : q ∉ W := by
    intro hqW
    exact (hW_props q hqW).2.2.2 rfl
  have hWsub : W ∪ {q} ⊆ sliceBdryOutside S s ∪
      (projectionPool S).filter (fun w => ¬ Avoids s0 w) := by
    intro x hx
    rw [mem_union, mem_filter]
    rw [Finset.mem_union] at hx
    rcases hx with hxW | hxq
    · have hxprop := hW_props x hxW
      by_cases hP : x ∈ projectionPool S
      · exact Or.inr ⟨hP, hxprop.2.1⟩
      · refine Or.inl (mem_sliceBdryOutside.mpr ⟨hxprop.1, ?_, ⟨q, hq, hxprop.2.2.1⟩, hP⟩)
        intro hmem
        exact hP (sliceAt_subset_pool S s hmem)
    · rw [Finset.mem_singleton] at hxq
      subst hxq
      exact Or.inr ⟨hqP, hq0⟩
  have hcardunion : (W ∪ {q}).card = W.card + 1 := by
    rw [Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_singleton_right]
      exact hqnotW
  have hcard := (hcardunion.symm ▸ card_le_card hWsub).trans (card_union_le _ _)
  rw [hWcard] at hcard
  omega

open scoped Classical in
/-- Pool words containing `s0` are not in the `s0` slice. -/
lemma poolFreq_add_card_le {n k : ℕ} (S : Finset (ArrVertex n (k + 1))) (s0 : Fin n) :
    ((projectionPool S).filter (fun w => ¬ Avoids s0 w)).card + (sliceAt S s0).card ≤
      (projectionPool S).card := by
  have hdisj : Disjoint ((projectionPool S).filter (fun w => ¬ Avoids s0 w)) (sliceAt S s0) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    exact (mem_filter.mp hw).2 (sliceAt_avoids S s0 hw')
  rw [← card_union_of_disjoint hdisj]
  refine card_le_card fun w hw => ?_
  rcases mem_union.mp hw with h | h
  · exact (mem_filter.mp h).1
  · exact sliceAt_subset_pool S s0 h

open scoped Classical in
lemma symbol_exclusion_avoids {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1))) {s s0 : Fin n} (hs : s ≠ s0)
    {q : ArrVertex n k} (hq : q ∈ sliceAt S s) (hq0 : Avoids s0 q) :
    k + (sliceAt S s0).card ≤
      (sliceBdryOutside S s).card + (projectionPool S).card := by
  have := symbol_exclusion_avoids_freq S hs hq hq0
  have := poolFreq_add_card_le S s0
  omega

open scoped Classical in
lemma symbol_exclusion_contains {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1))) {s s0 : Fin n}
    {q : ArrVertex n k} (hq : q ∈ sliceAt S s) (hq0 : ¬ Avoids s0 q) :
    (k - 1) * (n - k - 1) + 1 + (sliceAt S s0).card ≤
      (sliceBdryOutside S s).card + (projectionPool S).card := by
  have := symbol_exclusion_contains_freq S hq hq0
  have := poolFreq_add_card_le S s0
  omega

/-- **Symbol exclusion.** A nonempty slice `s ≠ s0` keeps at least
`k - (|P| - |Q_{s0}|)` boundary words outside the projection pool `P`. -/
theorem symbol_exclusion {n k : ℕ} (hk : k + 2 ≤ n)
    (S : Finset (ArrVertex n (k + 1))) {s s0 : Fin n} (hs : s ≠ s0)
    (hne : (sliceAt S s).Nonempty) :
    k + (sliceAt S s0).card ≤
      (sliceBdryOutside S s).card + (projectionPool S).card := by
  obtain ⟨q, hq⟩ := hne
  by_cases hq0 : Avoids s0 q
  · exact symbol_exclusion_avoids S hs hq hq0
  · have hC := symbol_exclusion_contains S hq hq0
    have h1 : 1 ≤ n - k - 1 := by omega
    have h2 : k - 1 ≤ (k - 1) * (n - k - 1) := by
      simpa using Nat.mul_le_mul_left (k - 1) h1
    have hkC : k ≤ (k - 1) * (n - k - 1) + 1 := by omega
    omega

/-- Boundary words of one slice outside the pool: `Φ(x) + x - |P|`. -/
lemma card_sliceBdryOutside_ge {N K : ℕ} (φ : ℕ → ℕ)
    (hφ : ∀ a, 0 < a → φ a ≤ boundary_profile a N K)
    (S : Finset (ArrVertex (N + 1) (K + 1))) (s : Fin (N + 1))
    (h0 : 0 < (sliceAt S s).card) :
    φ (sliceAt S s).card + (sliceAt S s).card - (projectionPool S).card ≤
      (sliceBdryOutside S s).card := by
  have h1 := (hφ _ h0).trans
    (profile_le_sliceBoundary s (sliceAt S s) fun q hq => sliceAt_avoids S s hq)
  have h2 : sliceBoundary s (sliceAt S s) ⊆
      sliceBdryOutside S s ∪ (projectionPool S \ sliceAt S s) := by
    intro q hq
    rw [mem_union, mem_sdiff, sliceBdryOutside, mem_sdiff]
    by_cases hP : q ∈ projectionPool S
    · refine Or.inr ⟨hP, ?_⟩
      simp only [sliceBoundary, mem_filter, mem_univ, true_and] at hq
      tauto
    · exact Or.inl ⟨hq, hP⟩
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  have hsub := sliceAt_subset_pool S s
  rw [card_sdiff_of_subset hsub] at h3
  have h4 := card_le_card hsub
  omega

/-- The coupled bound for a shape `l` whose first entry is some slice size.
The first (largest) slice keeps its own profile term `φ x0 + x0 - P`; every
other occupied slice is raised to at least `K - (P - x0)`. -/
def coupledList (N K R P : ℕ) (l : List ℕ) (φ : ℕ → ℕ) : ℕ :=
  match l with
  | [] => 0
  | x0 :: rest =>
    (N + 1 - K) * P - R + (φ x0 + x0 - P) +
      (rest.map fun x => max (φ x + x - P) (K - (P - x0))).sum

/-- Walk all shapes, pruning once `Σ φ` alone reaches the target. -/
def walkWith (T : ℕ) (φ : ℕ → ℕ) (leaf : List ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | slots, rem, cap, acc, pre =>
    if rem = 0 then leaf pre.reverse else
    match slots with
    | 0 => true
    | s + 1 =>
      decide (60 * T ≤ 60 * acc + rem * slope φ (min cap rem)) ||
      (List.range (min cap rem)).all fun i =>
        walkWith T φ leaf s (rem - (i + 1)) (i + 1) (acc + φ (i + 1)) ((i + 1) :: pre)

lemma walkWith_sound (T : ℕ) (φ : ℕ → ℕ) (leaf : List ℕ → Bool) :
    ∀ (t : List ℕ) (slots cap acc : ℕ) (pre : List ℕ),
    walkWith T φ leaf slots t.sum cap acc pre = true →
    t.length ≤ slots → t.Pairwise (· ≥ ·) → (∀ x ∈ t, 1 ≤ x ∧ x ≤ cap) →
    acc = (pre.map φ).sum →
    leaf (pre.reverse ++ t) = true ∨ T ≤ ((pre.reverse ++ t).map φ).sum := by
  intro t
  induction t with
  | nil =>
    intro slots cap acc pre h _ _ _ _
    rw [walkWith.eq_def] at h
    exact Or.inl (by simpa using h)
  | cons a t ih =>
    intro slots cap acc pre h hlen hpw hmem hacc
    have ha := hmem a (by simp)
    have h0 : (a :: t).sum ≠ 0 := by simp; omega
    cases slots with
    | zero => simp at hlen
    | succ s =>
      rw [walkWith.eq_def] at h
      simp only [h0, ite_false, Bool.or_eq_true] at h
      have hcap : ∀ x ∈ a :: t, 1 ≤ x ∧ x ≤ min cap (a :: t).sum := fun x hx =>
        ⟨(hmem x hx).1, le_min (hmem x hx).2 (List.le_sum_of_mem hx)⟩
      rcases h with h | h
      · have h1 := of_decide_eq_true h
        have h2 := sum_slope φ _ _ hcap
        rw [Nat.mul_comm] at h2
        refine Or.inr ?_
        rw [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse, ← hacc]
        omega
      · have hai : a - 1 ∈ List.range (min cap (a :: t).sum) := by
          have := (hcap a (by simp)).2
          rw [List.mem_range]; omega
        have h1 := List.all_eq_true.mp h _ hai
        rw [show a - 1 + 1 = a by omega,
          show (a :: t).sum - a = t.sum by simp] at h1
        have h2 := ih s a (acc + φ a) (a :: pre) h1 (by simpa using hlen)
          (List.pairwise_cons.mp hpw).2
          (fun x hx => ⟨(hmem x (by simp [hx])).1, (List.pairwise_cons.mp hpw).1 x hx⟩)
          (by simp [hacc, Nat.add_comm])
        simpa using h2

/-- One rung `A(N,K) → A(N+1,K+1)` using the larger of the two bounds. -/
def coupledRung (N K R T : ℕ) (φ : ℕ → ℕ) : Bool :=
  walkWith T φ (fun l => (List.range (R + 1 - l.headD 0)).all fun i =>
    decide (T ≤ max
      (plainBoundListFull N K R (l.headD 0 + i)
        (l ++ List.replicate (N + 1 - l.length) 0) φ)
      (coupledList N K R (l.headD 0 + i) l φ))) (N + 1) R R 0 []

theorem coupledRung_sound {N K R T : ℕ} (hK : K + 2 ≤ N + 1) (φ : ℕ → ℕ)
    (hφ : ∀ a, 0 < a → φ a ≤ boundary_profile a N K) (hR : 0 < R)
    (h : coupledRung N K R T φ = true)
    (S : Finset (ArrVertex (N + 1) (K + 1))) (hS : S.card = R) :
    T ≤ external_neighbors S := by
  set a : Fin (N + 1) → ℕ := fun s => (sliceAt S s).card with ha
  set P := (projectionPool S).card with hP
  have hsum : R = ∑ s, a s := by rw [← hS]; exact (sum_card_sliceAt S).symm
  set full := sortedSliceList N a with hfull
  set l := full.filter (fun x => x ≠ 0) with hl
  have hperm := sortedSliceList_perm N a
  have hlsum : l.sum = R := by
    have : l.sum = full.sum := by
      simpa [hl] using sum_filter_ne_zero id rfl full
    rw [this, hfull]; exact sortedSliceList_sum N R a hsum.symm
  have hlen : l.length ≤ N + 1 :=
    (List.length_filter_le _ _).trans (sortedSliceList_length N a).le
  have hmem : ∀ x ∈ l, 1 ≤ x ∧ x ≤ R := by
    intro x hx
    have h1 := List.le_sum_of_mem hx
    have h2 : x ≠ 0 := by simpa using (List.mem_filter.mp hx).2
    omega
  have hpw : l.Pairwise (· ≥ ·) := (sortedSliceList_pairwise N a).filter _
  -- sums over the occupied shape are sums over all symbols
  have hmap : ∀ g : ℕ → ℕ, g 0 = 0 → (l.map g).sum = ∑ s, g (a s) := by
    intro g hg
    rw [hl, sum_filter_ne_zero g hg full, hfull, (hperm.map g).sum_eq, List.map_ofFn,
      List.sum_ofFn]
    rfl
  have hpad : (l ++ List.replicate (N + 1 - l.length) 0).Perm (List.ofFn a) := by
    refine List.Perm.trans ?_ hperm
    have h1 := List.filter_append_perm (fun x => x ≠ 0) full
    refine List.Perm.trans ?_ h1
    refine List.Perm.append_left _ ?_
    have h2 : full.filter (fun x => !decide (x ≠ 0)) =
        List.replicate (N + 1 - l.length) 0 := by
      refine List.eq_replicate_iff.mpr ⟨?_, fun x hx => by simpa using (List.mem_filter.mp hx).2⟩
      have h3 := h1.length_eq
      rw [List.length_append, ← hl] at h3
      have h4 : full.length = N + 1 := sortedSliceList_length N a
      omega
    rw [h2]
  have hbound : plainBound N K R P a φ =
      plainBoundListFull N K R P (l ++ List.replicate (N + 1 - l.length) 0) φ := by
    rw [plainBound_eq_listFull]; exact (plainBoundListFull_perm N K R P φ hpad).symm
  have hPR : P ≤ R := by
    rw [hP, ← hS]; exact Finset.card_image_le
  have hne : l ≠ [] := by
    intro h0; rw [h0] at hlsum; simp at hlsum; omega
  have hhead : l.headD 0 ∈ l := by
    cases hc : l with
    | nil => exact absurd hc hne
    | cons x t => simp
  obtain ⟨s0, hs0⟩ : ∃ s0, a s0 = l.headD 0 :=
    List.mem_ofFn.mp (hperm.mem_iff.mp (List.mem_filter.mp hhead).1)
  have hheadP : l.headD 0 ≤ P := by
    rw [← hs0]; exact Finset.card_le_card (sliceAt_subset_pool S s0)
  have hplain := plainBound_le_external_neighbors S hS hP φ hφ
  rcases walkWith_sound T φ _ l (N + 1) R 0 [] (by rw [hlsum]; exact h) hlen hpw hmem
    (by simp) with hleaf | hsumφ
  swap
  · simp only [List.reverse_nil, List.nil_append] at hsumφ
    have h2 := plainBound_ge_max_occupied_and_pool (by omega : K ≤ N + 1) R P a φ hsum
    have h3 := (le_trans (le_max_left _ _) h2)
    have hocc : ∑ s ∈ occupiedSlices a, φ (a s) =
        ∑ s, (if a s = 0 then 0 else φ (a s)) := by
      rw [occupiedSlices, Finset.sum_filter]
      exact Finset.sum_congr rfl fun s _ => by simp [ite_not]
    have h4 : (l.map φ).sum = ∑ s, (if a s = 0 then 0 else φ (a s)) := by
      rw [← hmap (fun x => if x = 0 then 0 else φ x) (by simp)]
      refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
      have := (hmem x hx).1
      rw [ite_eq_right (by omega)]
    rw [hocc, ← h4] at h3
    have h5 : (l.map φ).sum ≤ plainBound N K R P a φ := by exact_mod_cast h3
    exact hsumφ.trans (h5.trans hplain)
  · simp only [List.reverse_nil, List.nil_append] at hleaf
    have hi : P - l.headD 0 ∈ List.range (R + 1 - l.headD 0) := by
      rw [List.mem_range]; omega
    have h1 := of_decide_eq_true (List.all_eq_true.mp hleaf _ hi)
    rw [show l.headD 0 + (P - l.headD 0) = P by omega, ← hbound] at h1
    refine h1.trans (max_le hplain ?_)
    have hid := slice_identity S
    rw [hS, ← hP] at hid
    rw [hid]
    clear_value l
    obtain ⟨x0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hex0 : a s0 = x0 := by simpa using hs0
    have hx0eq : (sliceAt S s0).card = x0 := by simpa [a] using hex0
    have hx0P : x0 ≤ P := by
      rw [← hx0eq]
      exact Finset.card_le_card (sliceAt_subset_pool S s0)
    have hx0pos : 0 < x0 := by
      have h := (hmem x0 (by simp)).1
      omega
    change (N + 1 - K) * P - R + (φ x0 + x0 - P) +
        (rest.map fun x => max (φ x + x - P) (K - (P - x0))).sum ≤
      (N + 1 - K) * P - R + ∑ s : Fin (N + 1), (sliceBdryOutside S s).card
    rw [Nat.add_assoc]
    refine Nat.add_le_add_left ?_ _
    let g : ℕ → ℕ := fun x =>
      if x = 0 then 0 else max (φ x + x - P) (K - (P - x0))
    have hrest : (rest.map g).sum = ∑ s ∈ univ.erase s0, g (a s) := by
      have hsum := hmap g (by simp [g])
      rw [List.map_cons, List.sum_cons] at hsum
      rw [← Finset.add_sum_erase univ (fun s => g (a s)) (mem_univ s0)] at hsum
      rw [show a s0 = x0 from hex0] at hsum
      omega
    have hrest_bound : (rest.map g).sum ≤
        ∑ s ∈ univ.erase s0, (sliceBdryOutside S s).card := by
      rw [hrest]
      refine Finset.sum_le_sum fun s hs => ?_
      have hss : s ≠ s0 := (mem_erase.mp hs).1
      simp only [g]
      split
      · exact Nat.zero_le _
      · rename_i h0
        have hpos : 0 < (sliceAt S s).card := Nat.pos_of_ne_zero h0
        refine max_le (card_sliceBdryOutside_ge φ hφ S s hpos) ?_
        have h2 := symbol_exclusion (by omega : K + 2 ≤ N + 1) S hss (card_pos.mp hpos)
        rw [← hP, hx0eq] at h2
        omega
    have hs0_bound : φ x0 + x0 - P ≤ (sliceBdryOutside S s0).card := by
      have h2 := card_sliceBdryOutside_ge φ hφ S s0 (by rw [hx0eq]; exact hx0pos)
      rw [hx0eq] at h2
      rw [← hP] at h2
      exact h2
    have hmapg_eq : (rest.map g).sum =
        (rest.map fun x => max (φ x + x - P) (K - (P - x0))).sum := by
      refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
      have hxne : x ≠ 0 := by
        have h := (hmem x (by simp [hx])).1
        omega
      simp only [g, hxne, ite_false]
    rw [hmapg_eq] at hrest_bound
    calc
      (φ x0 + x0 - P) +
          (rest.map fun x => max (φ x + x - P) (K - (P - x0))).sum
          ≤ (sliceBdryOutside S s0).card +
              ∑ s ∈ univ.erase s0, (sliceBdryOutside S s).card :=
            Nat.add_le_add hs0_bound hrest_bound
      _ = ∑ s : Fin (N + 1), (sliceBdryOutside S s).card :=
            Finset.add_sum_erase univ
              (fun s : Fin (N + 1) => (sliceBdryOutside S s).card) (mem_univ s0)

/-- `low94` raised at volumes `19..26` by the same bound one rung down. -/
def low94' : ℕ → ℕ
  | 19 => 148
  | 20 => 155
  | 21 => 159
  | 22 => 159
  | 23 => 165
  | 24 => 168
  | 25 => 171
  | 26 => 174
  | x => low94 x

lemma check94_coupled :
    (List.range 8).all (fun i => coupledRung 8 3 (19 + i) (low94' (19 + i)) low83) = true := by
  decide +kernel

lemma low94'_sound (a : ℕ) (ha : 0 < a) : low94' a ≤ boundary_profile a 9 4 := by
  by_cases h : 19 ≤ a ∧ a ≤ 26
  · refine profile_ge (exists_vertices 9 4 a (by omega)
      (le_trans h.2 (by decide))) fun S hS => ?_
    have h3 := List.all_eq_true.mp check94_coupled (a - 19)
      (List.mem_range.mpr (by omega))
    rw [show 19 + (a - 19) = a by omega] at h3
    exact coupledRung_sound (by omega) low83 low83_sound ha h3 S hS
  · have : low94' a = low94 a := by
      unfold low94'
      split <;> first | rfl | omega
    rw [this]
    exact low94_sound a ha

lemma check105_coupled :
    (List.range 3).all (fun i => coupledRung 9 4 (30 + i) 298 low94') = true := by
  decide +kernel

theorem profile_105_coupled {r : ℕ} (h1 : 30 ≤ r) (h2 : r ≤ 32) :
    298 ≤ boundary_profile r 10 5 := by
  refine profile_ge (exists_vertices 10 5 r (by omega)
    (le_trans h2 (by decide))) fun S hS => ?_
  have h3 := List.all_eq_true.mp check105_coupled (r - 30) (List.mem_range.mpr (by omega))
  rw [show 30 + (r - 30) = r by omega] at h3
  exact coupledRung_sound (by omega) low94' low94'_sound (by omega) h3 S hS

/-- The `A(10,5)` lower bound now needs only the window `[26,29]`. -/
theorem kappa25_A105_ge_298_of_window_26_29
    (h : ∀ r : ℕ, 26 ≤ r → r ≤ 29 → 298 ≤ boundary_profile r 10 5) :
    (298 : ℕ∞) ≤ ExtraConnectivity.kappa 25 10 5 := by
  refine kappa25_A105_ge_298_of_window_26_32 fun r h1 h2 => ?_
  rcases Nat.lt_or_ge r 30 with hr | hr
  · exact h r h1 (by omega)
  · exact profile_105_coupled hr h2

end Arrangement.Bootstrap
