import Experimental.A105SymbolExclusion

/-!
# Joint pool-frequency bound

Let `f_s` be the number of pool words that contain the symbol `s`.  Three
facts tie these frequencies to the slice boundaries:

* `card_sliceBdryOutside_ge_freq`: `φ x + x + f_s - |P| ≤ |∂_out Q_s|` (pool
  words that use `s` cannot absorb boundary of the slice `Q_s`);
* `symbol_exclusion_freq`: a nonempty slice `s ≠ s0` keeps at least `K - f_{s0}`
  boundary words outside the pool;
* `sum_poolFreq`: `∑_s f_s = K |P|`.

`f0_sound` combines them for a fixed `f0 = f_{s0}` of the largest slice, and
`coupledRungF0` checks every admissible `f0` by `decide +kernel`.  Applied at
`A(8,3) → A(9,4)` (volume `22`) it gives `Φ_{9,4}(22) ≥ 161`, and then at
`A(9,4) → A(10,5)` it closes `r = 29`, leaving the window `[26,28]`.
C++ twin: `frequencyCoupledBound` in `src/a105_bound_ablation.cpp`.
-/

namespace Arrangement.Bootstrap
open Arrangement Finset

open scoped Classical in
/-- `f_s`: the number of pool words containing `s`. -/
noncomputable def poolFreq {n k : ℕ} (S : Finset (ArrVertex n (k + 1))) (s : Fin n) : ℕ :=
  ((projectionPool S).filter (fun w => ¬ Avoids s w)).card

open scoped Classical in
lemma poolFreq_le_pool {n k : ℕ} (S : Finset (ArrVertex n (k + 1))) (s : Fin n) :
    poolFreq S s ≤ (projectionPool S).card :=
  card_le_card (filter_subset _ _)

open scoped Classical in
lemma poolFreq_add_slice_le {n k : ℕ} (S : Finset (ArrVertex n (k + 1))) (s : Fin n) :
    poolFreq S s + (sliceAt S s).card ≤ (projectionPool S).card :=
  poolFreq_add_card_le S s

open scoped Classical in
/-- Frequency version of the vertical term. -/
lemma card_sliceBdryOutside_ge_freq {N K : ℕ} (φ : ℕ → ℕ)
    (hφ : ∀ a, 0 < a → φ a ≤ boundary_profile a N K)
    (S : Finset (ArrVertex (N + 1) (K + 1))) (s : Fin (N + 1))
    (h0 : 0 < (sliceAt S s).card) :
    φ (sliceAt S s).card + (sliceAt S s).card + poolFreq S s ≤
      (sliceBdryOutside S s).card + (projectionPool S).card := by
  have h1 := (hφ _ h0).trans
    (profile_le_sliceBoundary s (sliceAt S s) fun q hq => sliceAt_avoids S s hq)
  have h2 : sliceBoundary s (sliceAt S s) ⊆
      sliceBdryOutside S s ∪ ((projectionPool S).filter (fun w => Avoids s w) \ sliceAt S s) := by
    intro q hq
    rw [mem_union, mem_sdiff, sliceBdryOutside, mem_sdiff, mem_filter]
    by_cases hP : q ∈ projectionPool S
    · refine Or.inr ⟨⟨hP, ?_⟩, ?_⟩
      · simp only [sliceBoundary, mem_filter, mem_univ, true_and] at hq
        exact hq.1
      · simp only [sliceBoundary, mem_filter, mem_univ, true_and] at hq
        exact hq.2.1
    · exact Or.inl ⟨hq, hP⟩
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  have hsub : sliceAt S s ⊆ (projectionPool S).filter (fun w => Avoids s w) :=
    fun q hq => mem_filter.mpr ⟨sliceAt_subset_pool S s hq, sliceAt_avoids S s hq⟩
  rw [card_sdiff_of_subset hsub] at h3
  have h4 := Finset.card_filter_add_card_filter_not (s := projectionPool S)
    (fun w => Avoids s w)
  have h5 : poolFreq S s = ((projectionPool S).filter (fun w => ¬ Avoids s w)).card := rfl
  have h6 := card_le_card hsub
  omega

open scoped Classical in
/-- **Symbol exclusion with frequency.** -/
theorem symbol_exclusion_freq {n k : ℕ} (hk : k + 2 ≤ n)
    (S : Finset (ArrVertex n (k + 1))) {s s0 : Fin n} (hs : s ≠ s0)
    (hne : (sliceAt S s).Nonempty) :
    k ≤ (sliceBdryOutside S s).card + poolFreq S s0 := by
  obtain ⟨q, hq⟩ := hne
  by_cases hq0 : Avoids s0 q
  · exact symbol_exclusion_avoids_freq S hs hq hq0
  · have hC := symbol_exclusion_contains_freq S hq hq0
    have h1 : 1 ≤ n - k - 1 := by omega
    have h2 : k - 1 ≤ (k - 1) * (n - k - 1) := by
      simpa using Nat.mul_le_mul_left (k - 1) h1
    have hkC : k ≤ (k - 1) * (n - k - 1) + 1 := by omega
    have : poolFreq S s0 = ((projectionPool S).filter (fun w => ¬ Avoids s0 w)).card := rfl
    omega

open scoped Classical in
/-- Every pool word contains exactly `K` symbols, so the frequencies sum to `K |P|`. -/
theorem sum_poolFreq {n k : ℕ} (S : Finset (ArrVertex n (k + 1))) :
    ∑ s : Fin n, poolFreq S s = k * (projectionPool S).card := by
  have h1 : ∀ s : Fin n, poolFreq S s =
      ∑ w ∈ projectionPool S, if ¬ Avoids s w then 1 else 0 := by
    intro s
    unfold poolFreq
    rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ w ∈ projectionPool S, (∑ s : Fin n, if ¬ Avoids s w then 1 else 0) = k := by
    intro w _
    have : (∑ s : Fin n, if ¬ Avoids s w then 1 else 0) =
        (univ.filter (fun s : Fin n => ¬ Avoids s w)).card := by
      rw [Finset.card_filter]
    rw [this]
    have h3 : univ.filter (fun s : Fin n => ¬ Avoids s w) = univ.image w.1 := by
      ext s
      simp [Avoids]
    rw [h3, Finset.card_image_of_injective _ w.property]
    simp
  rw [Finset.sum_congr rfl h2]
  simp [mul_comm]

open scoped Classical in
/-- Pool prefixes containing `s0` are covered by the secondary slices that
contain such a prefix.  This is the coverage fact needed to use the sharper
containing-case symbol-exclusion floor on a selected collection of slices. -/
theorem poolFreq_le_coveringSliceMass {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1))) (s0 : Fin n) :
    poolFreq S s0 ≤
      ∑ s ∈ univ.erase s0,
        if ∃ q ∈ sliceAt S s, ¬ Avoids s0 q then (sliceAt S s).card else 0 := by
  let C : Finset (Fin n) :=
    (univ.erase s0).filter (fun s => ∃ q ∈ sliceAt S s, ¬ Avoids s0 q)
  have hsub : (projectionPool S).filter (fun w => ¬ Avoids s0 w) ⊆
      C.biUnion (fun s => sliceAt S s) := by
    intro w hw
    obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
    let s := lastSym v
    have hs0 : s ≠ s0 := by
      intro heq
      exact (Finset.mem_filter.mp hw).2 (by
        simpa [s, heq] using avoids_lastSym_projLast v)
    have hq : projLast v ∈ sliceAt S s := by
      exact mem_sliceAt.mpr ⟨v, hvS, rfl, rfl⟩
    have hmark : ∃ q ∈ sliceAt S s, ¬ Avoids s0 q := ⟨projLast v, hq, (Finset.mem_filter.mp hw).2⟩
    refine Finset.mem_biUnion.mpr ⟨s, ?_, hq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hs0, Finset.mem_univ _⟩, hmark⟩
  have hcard := Finset.card_le_card hsub
  have hsum : (C.biUnion (fun s => sliceAt S s)).card ≤
      ∑ s ∈ C, (sliceAt S s).card := Finset.card_biUnion_le
  have hC : ∑ s ∈ C, (sliceAt S s).card =
      ∑ s ∈ univ.erase s0,
        if ∃ q ∈ sliceAt S s, ¬ Avoids s0 q then (sliceAt S s).card else 0 := by
    rw [Finset.sum_filter]
  unfold poolFreq
  exact (hcard.trans hsum).trans_eq hC

open scoped Classical in
/-- A secondary slice that contains an `s0`-using prefix receives the full
containing-case exclusion floor, with the pool frequency subtracted. -/
theorem symbol_exclusion_containing_freq {n k : ℕ}
    (S : Finset (ArrVertex n (k + 1))) {s s0 : Fin n}
    (hcontains : ∃ q ∈ sliceAt S s, ¬ Avoids s0 q) :
    (k - 1) * (n - k - 1) + 1 ≤
      (sliceBdryOutside S s).card + poolFreq S s0 := by
  obtain ⟨q, hq, hq0⟩ := hcontains
  have h := symbol_exclusion_contains_freq S hq hq0
  simpa [poolFreq] using h

/-! ### Arithmetic of the joint bound -/

/-- Signed slice floor `φ x + x - P`. -/
def f0A (P : ℕ) (φ : ℕ → ℕ) (x : ℕ) : ℤ := (φ x : ℤ) + x - P

/-- Symbol-exclusion floor `max 0 (K - f0)`. -/
def f0B (K f0 : ℕ) : ℤ := max 0 ((K : ℤ) - f0)

/-- Sharper exclusion floor for a secondary slice containing an `s0`-using
prefix.  The clamp is essential when `f0` exceeds the constant `M`. -/
def f0Bct (N K f0 : ℕ) : ℤ :=
  max 0 ((((K - 1) * (N - K) + 1 : ℕ) : ℤ) - f0)

/-- Per-slice floor `max 0 (A, B)`. -/
def f0Floor (P K f0 : ℕ) (φ : ℕ → ℕ) (x : ℕ) : ℕ :=
  (max (max 0 (f0A P φ x)) (f0B K f0)).toNat

/-- Frequency that costs nothing beyond the floor. -/
def f0Free (P K f0 : ℕ) (φ : ℕ → ℕ) (x : ℕ) : ℕ :=
  (min ((P : ℤ) - x) (max 0 (f0B K f0 - f0A P φ x))).toNat

/-- Required secondary frequency. -/
def f0Req (N K P f0 : ℕ) (rest : List ℕ) : ℤ :=
  (K : ℤ) * P - ((N : ℤ) - rest.length) * P - f0

/-- Total secondary frequency capacity. -/
def f0Cap (P : ℕ) (rest : List ℕ) : ℕ := (rest.map fun x => P - x).sum

/-- The joint bound for a fixed `f0`. -/
def f0Cand (N K R P : ℕ) (x0 : ℕ) (rest : List ℕ) (φ : ℕ → ℕ) (f0 : ℕ) : ℤ :=
  (((N + 1 - K) * P - R : ℕ) : ℤ) + max 0 (f0A P φ x0 + f0)
    + ((rest.map (f0Floor P K f0 φ)).sum : ℕ)
    + max 0 (f0Req N K P f0 rest - ((rest.map (f0Free P K f0 φ)).sum : ℕ))

/-- Boolean check: every admissible `f0` is infeasible or reaches `T`. -/
def f0Ok (N K R P T : ℕ) (x0 : ℕ) (rest : List ℕ) (φ : ℕ → ℕ) : Bool :=
  (List.range (P - x0 + 1)).all fun f0 =>
    decide (((f0Cap P rest : ℕ) : ℤ) < f0Req N K P f0 rest ∨
      (T : ℤ) ≤ f0Cand N K R P x0 rest φ f0)

lemma f0_slice_lin (A B cap f out : ℤ) (hB : 0 ≤ B) (hf0 : 0 ≤ f) (hfc : f ≤ cap)
    (h1 : A + f ≤ out) (h2 : B ≤ out) (h3 : 0 ≤ out) :
    max (max 0 A) B + f - min cap (max 0 (B - A)) ≤ out ∧ max (max 0 A) B ≤ out := by
  constructor <;> omega

open scoped Classical in
/-- The per-slice arithmetic used on a covered secondary slice. -/
theorem f0_containing_slice_lin {N K : ℕ} (φ : ℕ → ℕ)
    (hφ : ∀ a, 0 < a → φ a ≤ boundary_profile a N K)
    (S : Finset (ArrVertex (N + 1) (K + 1)))(s s0 : Fin (N + 1))
    (hpos : 0 < (sliceAt S s).card)
    (hcontains : ∃ q ∈ sliceAt S s, ¬ Avoids s0 q) :
    let P := (projectionPool S).card
    let f0 := poolFreq S s0
    let x := (sliceAt S s).card
    let f := poolFreq S s
    let A := f0A P φ x
    let B := f0Bct N K f0
    let cap := (P : ℤ) - x
    let out := (sliceBdryOutside S s).card
    max (max 0 A) B + f - min cap (max 0 (B - A)) ≤ out ∧
      max (max 0 A) B ≤ out := by
  dsimp
  set P := (projectionPool S).card
  set x := (sliceAt S s).card
  set f0 := poolFreq S s0
  set f := poolFreq S s
  set A := f0A P φ x
  set B := f0Bct N K f0
  set cap := (P : ℤ) - x
  set out := (sliceBdryOutside S s).card
  have h1 : φ x + x + f ≤ out + P :=
    card_sliceBdryOutside_ge_freq φ hφ S s hpos
  have h2 := symbol_exclusion_containing_freq S hcontains
  have hn : (N + 1) - K - 1 = N - K := by omega
  rw [hn] at h2
  have h3 : f + x ≤ P := poolFreq_add_slice_le S s
  have hB : 0 ≤ B := by simp [B, f0Bct]
  have hfloor : B ≤ out := by
    dsimp [B, f0Bct]
    omega
  have hA : A + f ≤ out := by
    dsimp [A, f0A]
    omega
  have hlin := f0_slice_lin A B cap f out hB (by positivity) (by
    dsimp [cap]
    omega) hA hfloor (by positivity)
  exact hlin

open scoped Classical in
/-- Soundness of the joint bound for the actual pool frequency `f0 = f_{s0}`. -/
theorem f0_sound {N K : ℕ} (hK : K + 2 ≤ N + 1) (φ : ℕ → ℕ)
    (hφ : ∀ a, 0 < a → φ a ≤ boundary_profile a N K)
    (S : Finset (ArrVertex (N + 1) (K + 1))) (s0 : Fin (N + 1))
    (hpos : 0 < (sliceAt S s0).card) (rest : List ℕ) (hrestpos : ∀ x ∈ rest, 0 < x)
    (hrest : ∀ g : ℕ → ℕ, g 0 = 0 →
      (rest.map g).sum = ∑ s ∈ univ.erase s0, g (sliceAt S s).card) :
    poolFreq S s0 + (sliceAt S s0).card ≤ (projectionPool S).card ∧
    f0Req N K (projectionPool S).card (poolFreq S s0) rest ≤
      ((f0Cap (projectionPool S).card rest : ℕ) : ℤ) ∧
    f0Cand N K S.card (projectionPool S).card (sliceAt S s0).card rest φ
      (poolFreq S s0) ≤ (external_neighbors S : ℤ) := by
  set a : Fin (N + 1) → ℕ := fun s => (sliceAt S s).card with ha
  set P := (projectionPool S).card with hP
  set f0 := poolFreq S s0 with hf0
  set J := (univ.erase s0).filter (fun s => a s ≠ 0) with hJdef
  have hx0 := poolFreq_add_slice_le S s0
  have hJ : ∀ h : ℕ → ℕ, (rest.map h).sum = ∑ s ∈ J, h (a s) := by
    intro h
    have := hrest (fun x => if x = 0 then 0 else h x) (by simp)
    rw [List.map_congr_left (fun x hx => by
      simp [Nat.pos_iff_ne_zero.mp (hrestpos x hx)] :
        ∀ x ∈ rest, (if x = 0 then 0 else h x) = h x)] at this
    rw [this, hJdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h0 : (sliceAt S s).card = 0
    · simp only [ha, h0, ite_true, ne_eq, not_true_eq_false, ite_false]
    · simp only [ha, h0, ite_false, ne_eq, not_false_eq_true, ite_true]
  have hJcard : J.card = rest.length := by
    have := hJ (fun _ => 1)
    simpa using this.symm
  -- per-slice inequalities
  have hper : ∀ s ∈ J,
      (f0Floor P K f0 φ (a s) : ℤ) + poolFreq S s - f0Free P K f0 φ (a s) ≤
        (sliceBdryOutside S s).card ∧
      (f0Floor P K f0 φ (a s) : ℤ) ≤ (sliceBdryOutside S s).card := by
    intro s hs
    have hs' := mem_filter.mp hs
    have hss : s ≠ s0 := (mem_erase.mp hs'.1).1
    have has : 0 < a s := Nat.pos_of_ne_zero hs'.2
    have h1 : φ (a s) + a s + poolFreq S s ≤ (sliceBdryOutside S s).card + P :=
      card_sliceBdryOutside_ge_freq φ hφ S s has
    have h2 : K ≤ (sliceBdryOutside S s).card + f0 :=
      symbol_exclusion_freq hK S hss (card_pos.mp has)
    have h3 : poolFreq S s + a s ≤ P := poolFreq_add_slice_le S s
    have hB : 0 ≤ f0B K f0 := le_max_left _ _
    have hlin := f0_slice_lin (f0A P φ (a s)) (f0B K f0) ((P : ℤ) - a s)
      (poolFreq S s) (sliceBdryOutside S s).card hB (by positivity) (by omega)
      (by simp only [f0A]; omega) (by simp only [f0B]; omega) (by positivity)
    have hF : (f0Floor P K f0 φ (a s) : ℤ) =
        max (max 0 (f0A P φ (a s))) (f0B K f0) := by
      unfold f0Floor
      exact Int.toNat_of_nonneg (le_trans hB (le_max_right _ _))
    have hU : (f0Free P K f0 φ (a s) : ℤ) =
        min ((P : ℤ) - a s) (max 0 (f0B K f0 - f0A P φ (a s))) := by
      unfold f0Free
      exact Int.toNat_of_nonneg (le_min (by omega) (le_max_left _ _))
    rw [hF, hU]
    exact hlin
  have hxP : ∀ s, poolFreq S s + a s ≤ P := fun s => poolFreq_add_slice_le S s
  have hJsub : J ⊆ univ.erase s0 := fun s hs => (mem_filter.mp hs).1
  have hsumJ1 : ∑ s ∈ J, (f0Floor P K f0 φ (a s) : ℤ) ≤
      ∑ s ∈ J, ((sliceBdryOutside S s).card : ℤ) :=
    Finset.sum_le_sum fun s hs => (hper s hs).2
  have hsumJ2 : ∑ s ∈ J, ((f0Floor P K f0 φ (a s) : ℤ) + poolFreq S s -
      f0Free P K f0 φ (a s)) ≤ ∑ s ∈ J, ((sliceBdryOutside S s).card : ℤ) :=
    Finset.sum_le_sum fun s hs => (hper s hs).1
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsumJ2
  -- frequency bookkeeping
  have hsum := sum_poolFreq S
  rw [← Finset.add_sum_erase univ _ (mem_univ s0),
    ← Finset.sum_filter_add_sum_filter_not (univ.erase s0) (fun s => a s ≠ 0)] at hsum
  have hcs := Finset.card_filter_add_card_filter_not (s := univ.erase s0) (fun s => a s ≠ 0)
  rw [Finset.card_erase_of_mem (mem_univ s0), Finset.card_univ, Fintype.card_fin] at hcs
  have hZ : ∑ s ∈ (univ.erase s0).filter (fun s => ¬ a s ≠ 0), poolFreq S s ≤
      ((univ.erase s0).filter (fun s => ¬ a s ≠ 0)).card * P := by
    have := Finset.sum_le_card_nsmul ((univ.erase s0).filter (fun s => ¬ a s ≠ 0))
      (fun s => poolFreq S s) P (fun s _ => poolFreq_le_pool S s)
    simpa using this
  rw [← hJdef] at hsum hcs
  rw [hJcard] at hcs
  have hlen : rest.length ≤ N := by omega
  have hZc : (((univ.erase s0).filter (fun s => ¬ a s ≠ 0)).card : ℤ) =
      (N : ℤ) - rest.length := by omega
  have hZ' : ((∑ s ∈ (univ.erase s0).filter (fun s => ¬ a s ≠ 0), poolFreq S s : ℕ) : ℤ) ≤
      ((N : ℤ) - rest.length) * P := by
    rw [← hZc]; exact_mod_cast hZ
  have hsumz : ((K * P : ℕ) : ℤ) = f0 + ((∑ s ∈ J, poolFreq S s : ℕ) : ℤ) +
      ((∑ s ∈ (univ.erase s0).filter (fun s => ¬ a s ≠ 0), poolFreq S s : ℕ) : ℤ) := by
    rw [← hsum]; push_cast; ring
  have hreq : f0Req N K P f0 rest ≤ ((∑ s ∈ J, poolFreq S s : ℕ) : ℤ) := by
    unfold f0Req; push_cast at hsumz hZ' ⊢; linarith
  have hcap : ((∑ s ∈ J, poolFreq S s : ℕ) : ℤ) ≤ ((f0Cap P rest : ℕ) : ℤ) := by
    have h1 : ∑ s ∈ J, poolFreq S s ≤ ∑ s ∈ J, (P - a s) :=
      Finset.sum_le_sum fun s _ => by have := hxP s; omega
    have h2 : f0Cap P rest = ∑ s ∈ J, (P - a s) := hJ (fun x => P - x)
    rw [h2]; exact_mod_cast h1
  refine ⟨hx0, hreq.trans hcap, ?_⟩
  -- assemble
  have hid := slice_identity S
  rw [← hP] at hid
  have hout0 : f0A P φ (sliceAt S s0).card + f0 ≤ ((sliceBdryOutside S s0).card : ℤ) := by
    have h1 : φ (sliceAt S s0).card + (sliceAt S s0).card + f0 ≤
        (sliceBdryOutside S s0).card + P := card_sliceBdryOutside_ge_freq φ hφ S s0 hpos
    simp only [f0A]; omega
  have hsplitz : ∑ s, ((sliceBdryOutside S s).card : ℤ) =
      ((sliceBdryOutside S s0).card : ℤ) +
        ∑ s ∈ univ.erase s0, ((sliceBdryOutside S s).card : ℤ) :=
    (Finset.add_sum_erase univ (fun s => ((sliceBdryOutside S s).card : ℤ)) (mem_univ s0)).symm
  have hJleZ : ∑ s ∈ J, ((sliceBdryOutside S s).card : ℤ) ≤
      ∑ s ∈ univ.erase s0, ((sliceBdryOutside S s).card : ℤ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hJsub (fun _ _ _ => Int.natCast_nonneg _)
  have hFz : ((rest.map (f0Floor P K f0 φ)).sum : ℤ) =
      ∑ s ∈ J, (f0Floor P K f0 φ (a s) : ℤ) := by
    rw [hJ]; push_cast; rfl
  have hUz : ((rest.map (f0Free P K f0 φ)).sum : ℤ) =
      ∑ s ∈ J, (f0Free P K f0 φ (a s) : ℤ) := by
    rw [hJ]; push_cast; rfl
  have hfz : ((∑ s ∈ J, poolFreq S s : ℕ) : ℤ) = ∑ s ∈ J, (poolFreq S s : ℤ) := by
    push_cast; rfl
  unfold f0Cand
  rw [hid, hFz, hUz]
  rw [hfz] at hreq
  push_cast
  omega

/-- Rung check with the joint `f0` bound as a second way to close a leaf. -/
def coupledRungF0 (N K R T : ℕ) (φ : ℕ → ℕ) : Bool :=
  walkWith T φ (fun l => (List.range (R + 1 - l.headD 0)).all fun i =>
    decide (T ≤ max
      (plainBoundListFull N K R (l.headD 0 + i)
        (l ++ List.replicate (N + 1 - l.length) 0) φ)
      (coupledList N K R (l.headD 0 + i) l φ)) ||
    f0Ok N K R (l.headD 0 + i) T (l.headD 0) l.tail φ) (N + 1) R R 0 []

open scoped Classical in
theorem coupledRungF0_sound {N K R T : ℕ} (hK : K + 2 ≤ N + 1) (φ : ℕ → ℕ)
    (hφ : ∀ a, 0 < a → φ a ≤ boundary_profile a N K) (hR : 0 < R)
    (h : coupledRungF0 N K R T φ = true)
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
    have h1' := List.all_eq_true.mp hleaf _ hi
    rw [Bool.or_eq_true] at h1'
    rcases h1' with h1 | hf0
    swap
    · rw [show l.headD 0 + (P - l.headD 0) = P by omega] at hf0
      clear_value l
      obtain ⟨x0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
      have hex0 : a s0 = x0 := by simpa using hs0
      have hx0eq : (sliceAt S s0).card = x0 := by simpa [a] using hex0
      have hx0pos : 0 < x0 := (hmem x0 (by simp)).1
      have hrestpos : ∀ x ∈ rest, 0 < x := fun x hx => (hmem x (by simp [hx])).1
      have hrest : ∀ g : ℕ → ℕ, g 0 = 0 →
          (rest.map g).sum = ∑ s ∈ univ.erase s0, g (sliceAt S s).card := by
        intro g hg
        have hsum := hmap g hg
        rw [List.map_cons, List.sum_cons] at hsum
        rw [← Finset.add_sum_erase univ (fun s => g (a s)) (mem_univ s0)] at hsum
        rw [show a s0 = x0 from hex0] at hsum
        have := hsum
        simp only [a] at this ⊢
        omega
      obtain ⟨hA, hB, hC⟩ := f0_sound (by omega : K + 2 ≤ N + 1) φ hφ S s0
        (by rw [hx0eq]; exact hx0pos) rest hrestpos hrest
      rw [hx0eq, ← hP] at hA
      simp only [List.headD_cons, List.tail_cons] at hf0
      have hmemr : poolFreq S s0 ∈ List.range (P - x0 + 1) := by
        rw [List.mem_range]; omega
      have hch := of_decide_eq_true (List.all_eq_true.mp hf0 _ hmemr)
      rw [hx0eq, ← hP, hS] at hC
      rw [← hP] at hB
      rcases hch with hlt | hle
      · exact absurd hB (not_le.mpr hlt)
      · exact_mod_cast hle.trans hC
    have h1 := of_decide_eq_true h1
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


/-- `low94'` with the joint bound at volume `22`. -/
def low94f : ℕ → ℕ
  | 22 => 161
  | x => low94' x

lemma check94_f0 : coupledRungF0 8 3 22 161 low83 = true := by decide +kernel

lemma low94f_sound (a : ℕ) (ha : 0 < a) : low94f a ≤ boundary_profile a 9 4 := by
  by_cases h : a = 22
  · subst h
    refine profile_ge (exists_vertices 9 4 22 (by omega) (by decide)) fun S hS => ?_
    exact coupledRungF0_sound (by omega) low83 low83_sound (by omega) check94_f0 S hS
  · have : low94f a = low94' a := by
      unfold low94f; split <;> first | rfl | omega
    rw [this]; exact low94'_sound a ha

lemma check105_f0 : coupledRungF0 9 4 29 298 low94f = true := by decide +kernel

/-- `Φ_{9,4}(22) ≥ 161`: the joint `f0` bound at `A(8,3) → A(9,4)`. -/
theorem profile_94_22_ge_161 : 161 ≤ boundary_profile 22 9 4 :=
  low94f_sound 22 (by omega)

/-- `Φ_{10,5}(29) ≥ 298`. -/
theorem profile_105_29 : 298 ≤ boundary_profile 29 10 5 := by
  refine profile_ge (exists_vertices 10 5 29 (by omega) (by decide)) fun S hS => ?_
  exact coupledRungF0_sound (by omega) low94f low94f_sound (by omega) check105_f0 S hS

/-- The `A(10,5)` lower bound now needs only the window `[26,28]`. -/
theorem kappa25_A105_ge_298_of_window_26_28
    (h : ∀ r : ℕ, 26 ≤ r → r ≤ 28 → 298 ≤ boundary_profile r 10 5) :
    (298 : ℕ∞) ≤ ExtraConnectivity.kappa 25 10 5 := by
  refine kappa25_A105_ge_298_of_window_26_29 fun r h1 h2 => ?_
  rcases Nat.lt_or_ge r 29 with hr | hr
  · exact h r h1 (by omega)
  · have : r = 29 := by omega
    subst this
    exact profile_105_29

end Arrangement.Bootstrap
