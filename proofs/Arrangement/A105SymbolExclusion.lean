import Arrangement.A105BootstrapWalk
import Arrangement.StarCut

/-!
# Symbol exclusion: `r = 30, 31, 32` of the `A(10,5)` window

Plain slice recursion lets the pool absorb the whole boundary of every small
slice.  It cannot: pool words that use the symbol `s0` are not in the slice
`s0`, so at most `|P| - |Q_{s0}|` of them exist, while every vertex of another
slice has `k` neighbors that use `s0`.  Hence each other occupied slice keeps at
least `k - (|P| - |Q_{s0}|)` boundary words outside the pool.  Applied first at
`A(8,3) → A(9,4)` it raises `Φ_{9,4}(19..26)`, and then at `A(9,4) → A(10,5)`
it closes `30..32`, leaving `[26,29]`.
Numeric check: `scripts/a105_coupled_bound.py`.
-/

namespace Arrangement.Bootstrap
open Arrangement Finset

open scoped Classical in
/-- **Symbol exclusion.** A nonempty slice `s ≠ s0` keeps at least
`k - (|P| - |Q_{s0}|)` boundary words outside the projection pool `P`. -/
theorem symbol_exclusion {n k : ℕ} (hk : k + 2 ≤ n)
    (S : Finset (ArrVertex n (k + 1))) {s s0 : Fin n} (hs : s ≠ s0)
    (hne : (sliceAt S s).Nonempty) :
    k + (sliceAt S s0).card ≤
      (sliceBdryOutside S s).card + (projectionPool S).card := by
  obtain ⟨q, hq⟩ := hne
  have hqs : Avoids s q := sliceAt_avoids S s hq
  have hqP : q ∈ projectionPool S := sliceAt_subset_pool S s hq
  have hsub0 := sliceAt_subset_pool S s0
  -- a symbol `t` whose insertion leaves `s0` in the word
  obtain ⟨t, htq, hts, ht0⟩ : ∃ t : Fin n, (∀ p, q.1 p ≠ t) ∧ t ≠ s ∧
      (t = s0 ∨ ∃ p0, q.1 p0 = s0) := by
    by_cases h0 : ∃ p0, q.1 p0 = s0
    · have : (insert s (univ.image q.1)).card < (univ : Finset (Fin n)).card := by
        have h1 := card_insert_le s (univ.image q.1)
        have h2 : (univ.image q.1).card ≤ k := card_image_le.trans (by simp)
        rw [card_univ, Fintype.card_fin]; omega
      obtain ⟨t, -, ht⟩ := exists_mem_notMem_of_card_lt_card this
      rw [mem_insert, not_or] at ht
      exact ⟨t, fun p hp => ht.2 (mem_image.mpr ⟨p, mem_univ _, hp⟩), ht.1, Or.inr h0⟩
    · exact ⟨s0, fun p hp => h0 ⟨p, hp⟩, hs.symm, Or.inl rfl⟩
  set T : Finset (Fin k) := univ.filter fun p => q.1 p ≠ s0 with hT
  set w : Fin k → ArrVertex n k := fun p => StarCut.setPos q p t htq with hw
  set U : Finset (ArrVertex n k) := T.image w ∪ univ.filter (fun x => x = q ∧ ¬ Avoids s0 q)
    with hU
  have hinj : Set.InjOn w T := by
    intro a _ b _ hab
    by_contra h
    have h1 := congrArg (fun x : ArrVertex n k => x.1 a) hab
    simp only [hw] at h1
    rw [StarCut.setPos_same, StarCut.setPos_other _ _ _ _ h] at h1
    exact htq a h1.symm
  have hqw : ∀ p, w p ≠ q := by
    intro p h
    have h1 := congrArg (fun x : ArrVertex n k => x.1 p) h
    simp only [hw] at h1
    rw [StarCut.setPos_same] at h1
    exact htq p h1.symm
  have hcard : k ≤ U.card := by
    have h1 : (T.image w).card = T.card := card_image_of_injOn hinj
    by_cases h0 : Avoids s0 q
    · have : T = univ := filter_true_of_mem fun p _ => h0 p
      refine le_trans ?_ (card_le_card subset_union_left)
      rw [h1, this, card_univ, Fintype.card_fin]
    · obtain ⟨p0, hp0⟩ : ∃ p0, q.1 p0 = s0 := by simpa [Avoids] using h0
      have h2 : T = univ.erase p0 := by
        ext p
        simp only [hT, mem_filter, mem_univ, true_and, mem_erase, and_true]
        exact ⟨fun h hp => h (hp ▸ hp0),
          fun h hp => h (q.2 (hp.trans hp0.symm))⟩
      have h3 : univ.filter (fun x => x = q ∧ ¬ Avoids s0 q) = {q} := by
        ext x; simp [h0]
      have h4 : Disjoint (T.image w) {q} := by
        rw [disjoint_singleton_right, mem_image]
        rintro ⟨p, -, hp⟩
        exact hqw p hp
      rw [hU, h3, card_union_of_disjoint h4, h1, h2, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin, card_singleton]
      omega
  have hUsub : U ⊆ sliceBdryOutside S s ∪ (projectionPool S \ sliceAt S s0) := by
    intro x hx
    rw [mem_union, mem_sdiff]
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      have hps : q.1 p ≠ s0 := (mem_filter.mp hp).2
      have hws0 : ¬ Avoids s0 (w p) := by
        intro h
        rcases ht0 with h1 | ⟨p0, hp0⟩
        · exact h p (by simp only [hw]; rw [StarCut.setPos_same, h1])
        · have hne : p0 ≠ p := fun h => hps (h ▸ hp0)
          exact h p0 (by simp only [hw]; rw [StarCut.setPos_other _ _ _ _ hne, hp0])
      by_cases hP : w p ∈ projectionPool S
      · exact Or.inr ⟨hP, fun h => hws0 (sliceAt_avoids S s0 h)⟩
      · refine Or.inl (mem_sliceBdryOutside.mpr ⟨?_, ?_, ⟨q, hq, ?_⟩, hP⟩)
        · intro i
          by_cases hi : i = p
          · subst hi; simp only [hw]; rw [StarCut.setPos_same]; exact hts
          · simp only [hw]; rw [StarCut.setPos_other _ _ _ _ hi]; exact hqs i
        · exact fun h => hP (sliceAt_subset_pool S s h)
        · exact StarCut.adj_setPos _ _ _ _
    · obtain ⟨-, rfl, h0⟩ := mem_filter.mp hx
      exact Or.inr ⟨hqP, fun h => h0 (sliceAt_avoids S s0 h)⟩
  have h1 := (hcard.trans (card_le_card hUsub)).trans (card_union_le _ _)
  rw [card_sdiff_of_subset hsub0] at h1
  have h2 := card_le_card hsub0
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

/-- The coupled bound for a shape `l` whose first entry is some slice size. -/
def coupledList (N K R P : ℕ) (l : List ℕ) (φ : ℕ → ℕ) : ℕ :=
  (N + 1 - K) * P - R +
    ((l.map fun x => if x = 0 then 0 else max (φ x + x - P) (K - (P - l.headD 0))).sum -
      (K - (P - l.headD 0)))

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
    set B := K - (P - l.headD 0) with hB
    set g : ℕ → ℕ := fun x => if x = 0 then 0 else max (φ x + x - P) B with hg
    have hid := slice_identity S
    rw [hS, ← hP] at hid
    rw [hid, coupledList, ← hB]
    refine Nat.add_le_add_left ?_ _
    change (l.map g).sum - B ≤ _
    rw [hmap g (by simp [hg]), tsub_le_iff_right]
    have hhd : 0 < a s0 := by rw [hs0]; exact (hmem _ hhead).1
    rw [← Finset.sum_erase_add univ _ (mem_univ s0),
      ← Finset.sum_erase_add univ (fun s => (sliceBdryOutside S s).card) (mem_univ s0),
      Nat.add_assoc]
    refine Nat.add_le_add (Finset.sum_le_sum fun s hs => ?_) ?_
    · have hss : s ≠ s0 := (mem_erase.mp hs).1
      simp only [hg]
      split
      · exact Nat.zero_le _
      · rename_i h0
        have hpos : 0 < (sliceAt S s).card := Nat.pos_of_ne_zero h0
        refine max_le (card_sliceBdryOutside_ge φ hφ S s hpos) ?_
        have h2 := symbol_exclusion (by omega : K + 2 ≤ N + 1) S hss (card_pos.mp hpos)
        have h3 : (sliceAt S s0).card = l.headD 0 := hs0
        rw [← hP, h3] at h2
        omega
    · have h2 := card_sliceBdryOutside_ge φ hφ S s0 hhd
      rw [← hP] at h2
      simp only [hg]
      rw [ite_eq_right (by omega)]
      exact max_le (h2.trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)

/-- `low94` raised at volumes `19..26` by the same bound one rung down. -/
def low94' : ℕ → ℕ
  | 19 => 145
  | 20 => 152
  | 21 => 156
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
