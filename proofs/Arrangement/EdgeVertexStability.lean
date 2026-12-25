import Arrangement.EdgeFiberMoments

/-!
# The size of `Ψ`, and stability of the edge–vertex bridge

`Ψ(V) + Σ_{z ∈ V} deg_V z = (n-k+1)(k|V| - U(V))`, so `Ψ` is small only when
`U` is close to `k|V|`.  If `|∂_E V|` is close to `|∂_V V|`, then few occupied
lines are neither singletons nor full, and few exterior vertices are reached
along two coordinates.
-/

set_option autoImplicit false

namespace Arrangement.Incidence

open Arrangement Arrangement.ExtraConnectivity Finset

variable {n k : ℕ}

/-- An occupied line has between `1` and `n - k + 1` members of `V`. -/
lemma lineSize_bounds (V : Finset (ArrVertex n k)) (p : Fin k) (hnk : k ≤ n)
    (r : {x : Fin k // x ≠ p} → Fin n) (hr : r ∈ rootsAt V p) :
    1 ≤ lineSize V p r ∧ lineSize V p r ≤ n - k + 1 := by
  classical
  obtain ⟨v, hv, hvr⟩ := Finset.mem_image.mp hr
  refine ⟨Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hvr⟩⟩, ?_⟩
  have hinj : Function.Injective r := by
    subst hvr
    intro x y hxy
    exact Subtype.ext (v.property hxy)
  have hsub : V.filter (fun v => drop_pos v p = r) ⊆ root_fiber p r := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
  exact (Finset.card_le_card hsub).trans_eq (root_fiber_card_eq' p r hinj hnk)

/-- The exact size of `Ψ`. -/
theorem psi_add_degree_sum (V : Finset (ArrVertex n k)) (hnk : k ≤ n) :
    psi V + ∑ z ∈ V, inducedDegree V z + (n - k + 1) * sum_unique_roots V =
      (n - k + 1) * (k * V.card) := by
  classical
  set N := n - k + 1 with hN
  have hcoord : ∀ p : Fin k,
      (∑ r ∈ rootsAt V p, (lineSize V p r - 1) * (N - lineSize V p r)) +
        (∑ z ∈ V, internalFiberDegree V p z) + V.card + N * unique_roots p V =
      (N + 1) * V.card := by
    intro p
    have hpoint : ∀ r ∈ rootsAt V p,
        (lineSize V p r - 1) * (N - lineSize V p r) + lineSize V p r ^ 2 + N =
          (N + 1) * lineSize V p r := by
      intro r hr
      obtain ⟨h1, h2⟩ := lineSize_bounds V p hnk r hr
      rw [← hN] at h2
      zify [h1, h2]
      ring
    have hsum := Finset.sum_congr rfl hpoint
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
      sum_lineSize_eq_card, smul_eq_mul] at hsum
    have hsq : ∑ r ∈ rootsAt V p, lineSize V p r ^ 2 =
        (∑ z ∈ V, internalFiberDegree V p z) + V.card := by
      change lineSquareSum V p = _
      rw [lineSquareSum_eq_fiberSquareSum]
      unfold fiberSquareSum internalFiberDegree
      rw [Finset.card_eq_sum_ones V, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun z hz => ?_)
      have : 1 ≤ (fiber V p z).card :=
        Finset.card_pos.mpr ⟨z, mem_fiber.mpr ⟨hz, fun _ _ => rfl⟩⟩
      omega
    have hU : (rootsAt V p).card = unique_roots p V := rfl
    rw [hsq, hU, Nat.mul_comm (unique_roots p V)] at hsum
    omega
  have hpsi : psi V =
      ∑ p : Fin k, ∑ r ∈ rootsAt V p, (lineSize V p r - 1) * (N - lineSize V p r) :=
    psi_eq_sum_lines V hnk
  have hdeg : ∑ z ∈ V, inducedDegree V z =
      ∑ p : Fin k, ∑ z ∈ V, internalFiberDegree V p z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl
      (fun z hz => (sum_internalFiberDegree_eq_inducedDegree V z hz).symm)
  have htot := Finset.sum_congr rfl (fun p (_ : p ∈ (Finset.univ : Finset (Fin k))) => hcoord p)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← hpsi, ← hdeg,
    ← Finset.mul_sum, ← sum_unique_roots_eq_sum, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at htot
  have hsplit : k * ((N + 1) * V.card) = N * (k * V.card) + k * V.card := by ring
  omega

/-- Occupied lines that are neither singletons nor full. -/
def partialLines (V : Finset (ArrVertex n k)) (p : Fin k) :
    Finset ({x : Fin k // x ≠ p} → Fin n) :=
  (rootsAt V p).filter (fun r => 2 ≤ lineSize V p r ∧ lineSize V p r ≤ n - k)

/-- The part of the linewise stability gap left after charging each partial
line at the sharp coefficient `floor((n-k+1)/2)`. -/
def midlineDeficit (V : Finset (ArrVertex n k)) : ℕ :=
  ∑ p : Fin k, ∑ r ∈ rootsAt V p,
    ((lineSize V p r - 1) * (n - k + 1 - lineSize V p r) -
      (n - k + 1) / 2 * min (lineSize V p r - 1) (n - k + 1 - lineSize V p r))

private lemma midline_cost_lower (N f : ℕ) (hf : 1 ≤ f) (hfN : f ≤ N) :
    N / 2 * min (f - 1) (N - f) ≤ (f - 1) * (N - f) := by
  rcases le_total (f - 1) (N - f) with h | h
  · rw [min_eq_left h]
    have hmax : N / 2 ≤ N - f := by omega
    nlinarith
  · rw [min_eq_right h]
    have hmax : N / 2 ≤ f - 1 := by omega
    nlinarith

theorem midlineDeficit_nonneg (V : Finset (ArrVertex n k)) (hnk : k ≤ n) :
    0 ≤ midlineDeficit V := by
  classical
  unfold midlineDeficit
  refine Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun r hr => ?_))
  obtain ⟨hf, hfN⟩ := lineSize_bounds V p hnk r hr
  have hcost := midline_cost_lower (n - k + 1) (lineSize V p r) hf hfN
  omega

/-- `Ψ` is the midpoint penalty plus the per-line charge at the sharp
coefficient: `Ψ(V) = D_mid(V) + ⌊N/2⌋·Σ_L min(f_L-1, N-f_L)`.  Hence the edit
bound is an equality exactly when the edits number the sum of the per-line
minima. -/
theorem psi_eq_midlineDeficit_add (V : Finset (ArrVertex n k)) (hnk : k ≤ n) :
    psi V = midlineDeficit V +
      (n - k + 1) / 2 * ∑ p : Fin k, ∑ r ∈ rootsAt V p,
        min (lineSize V p r - 1) (n - k + 1 - lineSize V p r) := by
  classical
  rw [psi_eq_sum_lines V hnk, midlineDeficit, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  obtain ⟨h1, h2⟩ := lineSize_bounds V p hnk r hr
  have hcost := midline_cost_lower (n - k + 1) (lineSize V p r) h1 h2
  exact (Nat.sub_add_cancel hcost).symm

/-- Equality in the edit bound forces the number of edits to be the sum of the
per-line minima (for `N = n-k+1 ≥ 2`). -/
theorem card_symmDiff_eq_sum_min_of_edit_bound_eq (V T I : Finset (ArrVertex n k))
    (hnk : k ≤ n) (hN : 2 ≤ n - k + 1)
    (h : (n - k + 1) / 2 * (symmDiff V (T ∪ I)).card + midlineDeficit V = psi V) :
    (symmDiff V (T ∪ I)).card = ∑ p : Fin k, ∑ r ∈ rootsAt V p,
      min (lineSize V p r - 1) (n - k + 1 - lineSize V p r) := by
  classical
  have hid := psi_eq_midlineDeficit_add V hnk
  have hpos : 0 < (n - k + 1) / 2 := by omega
  have hmul : (n - k + 1) / 2 * (symmDiff V (T ∪ I)).card =
      (n - k + 1) / 2 * ∑ p : Fin k, ∑ r ∈ rootsAt V p,
        min (lineSize V p r - 1) (n - k + 1 - lineSize V p r) := by omega
  exact Nat.mul_left_cancel hpos hmul

/-- Each partial line costs at least `n - k - 1` in `Ψ`. -/
theorem mul_card_partialLines_le_psi (V : Finset (ArrVertex n k)) (hnk : k ≤ n) :
    (n - k - 1) * ∑ p : Fin k, (partialLines V p).card ≤ psi V := by
  classical
  have hpsi : psi V = ∑ p : Fin k, ∑ r ∈ rootsAt V p,
      (lineSize V p r - 1) * (n - k + 1 - lineSize V p r) := psi_eq_sum_lines V hnk
  rw [hpsi, Finset.mul_sum]
  refine Finset.sum_le_sum (fun p _ => ?_)
  rw [Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine le_trans (Finset.sum_le_sum (fun r hr => ?_))
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  obtain ⟨h2, hm⟩ := (Finset.mem_filter.mp hr).2
  obtain ⟨a, ha⟩ : ∃ a, lineSize V p r = a + 2 := ⟨lineSize V p r - 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, n - k = a + 2 + b := ⟨n - k - (a + 2), by omega⟩
  rw [ha, hb, show a + 2 - 1 = a + 1 by omega, show a + 2 + b - 1 = a + b + 1 by omega,
    show a + 2 + b + 1 - (a + 2) = b + 1 by omega]
  nlinarith [Nat.zero_le (a * b)]

/-- Exterior vertices reached along at least two coordinates are at most `X`. -/
theorem card_collided_le_cross_collisions (V : Finset (ArrVertex n k)) :
    (Finset.univ.filter (fun w => 2 ≤ mult V w)).card ≤ cross_collisions V := by
  classical
  rw [cross_collisions_eq_sum, Finset.card_filter]
  refine Finset.sum_le_sum (fun w _ => ?_)
  split_ifs <;> omega

/-- **Stability.** Both defects are controlled by `|∂_E V| - |∂_V V|`. -/
theorem stability (V : Finset (ArrVertex n k)) (hnk : k ≤ n) :
    external_neighbors V + (n - k - 1) * (∑ p : Fin k, (partialLines V p).card) +
        (Finset.univ.filter (fun w => 2 ≤ mult V w)).card ≤ (edgeBoundary V).card := by
  rw [card_edgeBoundary_eq]
  have h1 := mul_card_partialLines_le_psi V hnk
  have h2 := card_collided_le_cross_collisions V
  omega

/-- If the edge--vertex gap is smaller than the cost of one partial line,
then every occupied line is either a singleton or full. -/
theorem no_partial_lines_of_small_gap (V : Finset (ArrVertex n k)) (hnk : k ≤ n)
    (hgap : (edgeBoundary V).card < external_neighbors V + (n - k - 1)) :
    ∀ p : Fin k, partialLines V p = ∅ := by
  classical
  have hcount : (∑ p : Fin k, (partialLines V p).card) = 0 := by
    by_contra hne
    have hpos : 1 ≤ ∑ p : Fin k, (partialLines V p).card := by omega
    have hprod : n - k - 1 ≤ (n - k - 1) *
        (∑ p : Fin k, (partialLines V p).card) :=
      by simpa using Nat.mul_le_mul_left (n - k - 1) hpos
    have hstable := stability V hnk
    omega
  intro p
  apply Finset.card_eq_zero.mp
  have hone := Finset.single_le_sum (s := Finset.univ)
    (f := fun q : Fin k => (partialLines V q).card)
    (fun q _ => Nat.zero_le _) (Finset.mem_univ p)
  rw [hcount] at hone
  omega

/-- With no partial occupied lines, every occupied line has size one or the
full line size `n-k+1`. -/
theorem occupied_line_singleton_or_full (V : Finset (ArrVertex n k))
    (hnk : k ≤ n)
    (hno : ∀ p : Fin k, partialLines V p = ∅)
    {p : Fin k} {r : {x : Fin k // x ≠ p} → Fin n} (hr : r ∈ rootsAt V p) :
    lineSize V p r = 1 ∨ lineSize V p r = n - k + 1 := by
  have ⟨hlo, hhi⟩ := lineSize_bounds V p hnk r hr
  by_cases hone : lineSize V p r = 1
  · exact Or.inl hone
  · right
    by_contra hfull
    have hmem : r ∈ partialLines V p := by
      simp only [partialLines, Finset.mem_filter]
      exact ⟨hr, by omega⟩
    rw [hno p] at hmem
    simp at hmem

/-- Vertices lying on at least one coordinate line that is full in `V`. -/
def fullLineVertices (V : Finset (ArrVertex n k)) : Finset (ArrVertex n k) :=
  Finset.univ.filter (fun x => x ∈ V ∧
    ∃ p : Fin k, lineSize V p (drop_pos x p) = n - k + 1)

/-- The vertices of `V` not lying on a full coordinate line. -/
def lineRemainder (V : Finset (ArrVertex n k)) : Finset (ArrVertex n k) :=
  V \ fullLineVertices V

/-- If no occupied line is partial, the remainder after removing all full
lines is line-independent. Thus `V` is a union of full lines and an independent
set. -/
theorem full_lines_independent_remainder (V : Finset (ArrVertex n k))
    (hnk : k ≤ n) (hno : ∀ p : Fin k, partialLines V p = ∅) :
    Disjoint (fullLineVertices V) (lineRemainder V) ∧
      V = fullLineVertices V ∪ lineRemainder V ∧
      ∀ x ∈ lineRemainder V, ∀ y ∈ lineRemainder V,
        x ≠ y → ¬ arr_adjacent x y := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro z hz hzR
    exact (Finset.mem_sdiff.mp hzR).2 hz
  · have hT : fullLineVertices V ⊆ V := by
      intro z hz
      exact (Finset.mem_filter.mp hz).2.1
    ext z
    constructor
    · intro hzV
      by_cases hzT : z ∈ fullLineVertices V
      · exact Finset.mem_union.mpr (Or.inl hzT)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hzV, hzT⟩))
    · intro hz
      rcases Finset.mem_union.mp hz with hzT | hzR
      · exact hT hzT
      · exact (Finset.mem_sdiff.mp hzR).1
  · intro x hx y hy hxy hadj
    have hx' := (Finset.mem_sdiff.mp hx).1
    have hy' := (Finset.mem_sdiff.mp hy).1
    have hdiff : (Finset.univ.filter (fun p : Fin k => x.val p ≠ y.val p)).card = 1 := hadj
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hdiff
    have hoff : ∀ q : Fin k, q ≠ p → x.val q = y.val q := by
      intro q hqp
      by_contra hneq
      have hmem : q ∈ Finset.univ.filter (fun r : Fin k => x.val r ≠ y.val r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩
      rw [hp, Finset.mem_singleton] at hmem
      exact hqp hmem
    have hroot : drop_pos x p = drop_pos y p := by
      funext q
      exact hoff q.1 q.2
    have hxV : x ∈ V := hx'
    have hyV : y ∈ V := hy'
    have hrootmem : drop_pos x p ∈ rootsAt V p :=
      Finset.mem_image.mpr ⟨x, hxV, rfl⟩
    have hline : 1 < lineSize V p (drop_pos x p) := by
      unfold lineSize
      apply Finset.one_lt_card.mpr
      refine ⟨x, Finset.mem_filter.mpr ⟨hxV, rfl⟩,
        y, Finset.mem_filter.mpr ⟨hyV, hroot.symm⟩, hxy⟩
    have hsize := occupied_line_singleton_or_full V hnk hno hrootmem
    rcases hsize with hone | hfull
    · omega
    · have hxin : x ∈ fullLineVertices V := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, hxV, p, hfull⟩
      exact (Finset.mem_sdiff.mp hx).2 hxin

/-- **Sharp edit bound.** Every `V` is within `Ψ(V) / ⌊N/2⌋` edits of a union
`T` of full coordinate lines together with a set `I` containing no two words on
a coordinate line, where `N = n - k + 1`. -/
theorem edit_bound_psi (V : Finset (ArrVertex n k)) (hnk : k ≤ n) :
    ∃ T I : Finset (ArrVertex n k),
      (∀ x ∈ T, ∃ p : Fin k, root_fiber p (drop_pos x p) ⊆ T) ∧
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ arr_adjacent x y) ∧
      (n - k + 1) / 2 * (symmDiff V (T ∪ I)).card + midlineDeficit V ≤ psi V := by
  classical
  set N := n - k + 1 with hN
  -- `T` is the union of the lines holding more than `(N+1)/2` words of `V`.
  set T : Finset (ArrVertex n k) :=
    Finset.univ.filter (fun x => ∃ p : Fin k, N + 1 < 2 * lineSize V p (drop_pos x p)) with hT
  -- `I` is a largest independent subset of `V \ T`.
  let Ind : Finset (ArrVertex n k) → Prop :=
    fun J => ∀ x ∈ J, ∀ y ∈ J, x ≠ y → ¬ arr_adjacent x y
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_max_image ((V \ T).powerset.filter Ind)
    Finset.card ⟨∅, by simp [Ind]⟩
  obtain ⟨hIsub, hIind⟩ := Finset.mem_filter.mp hImem
  rw [Finset.mem_powerset] at hIsub
  have hsymm : ∀ x y : ArrVertex n k, arr_adjacent x y → arr_adjacent y x := by
    intro x y h
    unfold arr_adjacent at h ⊢
    simpa only [ne_comm] using h
  have hroot : ∀ x y : ArrVertex n k, arr_adjacent x y →
      ∃ p : Fin k, drop_pos y p = drop_pos x p := by
    intro x y h
    have hdiff : (Finset.univ.filter (fun p : Fin k => x.val p ≠ y.val p)).card = 1 := h
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hdiff
    refine ⟨p, funext fun q => ?_⟩
    by_contra hneq
    have hmem : q.1 ∈ Finset.univ.filter (fun r : Fin k => x.val r ≠ y.val r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => hneq he.symm⟩
    rw [hp, Finset.mem_singleton] at hmem
    exact q.2 hmem
  refine ⟨T, I, ?_, hIind, ?_⟩
  · intro x hx
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hx).2
    refine ⟨p, fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, ?_⟩⟩
    rw [(Finset.mem_filter.mp hy).2]
    exact hp
  · -- Cost of one line: `added` words on a heavy line, `removed` on a light one.
    let added : (p : Fin k) → ({x : Fin k // x ≠ p} → Fin n) → Finset (ArrVertex n k) :=
      fun p r => if N + 1 < 2 * lineSize V p r then root_fiber p r \ V else ∅
    let removed : (p : Fin k) → ({x : Fin k // x ≠ p} → Fin n) → Finset (ArrVertex n k) :=
      fun p r => if 2 * lineSize V p r ≤ N + 1 ∧ ∃ y ∈ I, drop_pos y p = r
        then V.filter (fun v => drop_pos v p = r) \ I else ∅
    have hcover : symmDiff V (T ∪ I) ⊆ Finset.univ.biUnion
        (fun p : Fin k => (rootsAt V p).biUnion (fun r => added p r ∪ removed p r)) := by
      intro x hx
      rw [Finset.mem_biUnion]
      rcases Finset.mem_symmDiff.mp hx with ⟨hxV, hxout⟩ | ⟨hxin, hxV⟩
      · rw [Finset.mem_union, not_or] at hxout
        obtain ⟨hxT, hxI⟩ := hxout
        have hex : ∃ y ∈ I, arr_adjacent x y := by
          by_contra hno
          have hins : insert x I ∈ (V \ T).powerset.filter Ind := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              (Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hxV, hxT⟩) hIsub), ?_⟩
            intro a ha b hb hab hadj
            rcases Finset.mem_insert.mp ha with hax | haI
            · rcases Finset.mem_insert.mp hb with hbx | hbI
              · exact hab (hax.trans hbx.symm)
              · exact hno ⟨b, hbI, hax ▸ hadj⟩
            · rcases Finset.mem_insert.mp hb with hbx | hbI
              · exact hno ⟨a, haI, hbx ▸ hsymm a b hadj⟩
              · exact hIind a haI b hbI hab hadj
          have hle := hImax _ hins
          rw [Finset.card_insert_of_notMem hxI] at hle
          omega
        obtain ⟨y, hyI, hadj⟩ := hex
        obtain ⟨p, hp⟩ := hroot x y hadj
        refine ⟨p, Finset.mem_univ _, Finset.mem_biUnion.mpr
          ⟨drop_pos x p, Finset.mem_image.mpr ⟨x, hxV, rfl⟩,
            Finset.mem_union_right _ ?_⟩⟩
        have hlight : 2 * lineSize V p (drop_pos x p) ≤ N + 1 := by
          by_contra h
          exact hxT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, by omega⟩)
        have hcond : 2 * lineSize V p (drop_pos x p) ≤ N + 1 ∧
            ∃ y ∈ I, drop_pos y p = drop_pos x p := ⟨hlight, y, hyI, hp⟩
        simp only [removed, ite_eq_left hcond]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxV, rfl⟩, hxI⟩
      · have hxT : x ∈ T := by
          rcases Finset.mem_union.mp hxin with h | h
          · exact h
          · exact absurd (Finset.mem_sdiff.mp (hIsub h)).1 hxV
        obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hxT).2
        have hne : (V.filter (fun v => drop_pos v p = drop_pos x p)).Nonempty := by
          apply Finset.card_pos.mp
          change 0 < lineSize V p (drop_pos x p)
          omega
        obtain ⟨v, hv⟩ := hne
        obtain ⟨hvV, hvr⟩ := Finset.mem_filter.mp hv
        refine ⟨p, Finset.mem_univ _, Finset.mem_biUnion.mpr
          ⟨drop_pos x p, Finset.mem_image.mpr ⟨v, hvV, hvr⟩,
            Finset.mem_union_left _ ?_⟩⟩
        simp only [added, ite_eq_left hp]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hxV⟩
    have hline : ∀ p : Fin k, ∀ r ∈ rootsAt V p,
        N / 2 * (added p r ∪ removed p r).card +
            ((lineSize V p r - 1) * (N - lineSize V p r) -
              N / 2 * min (lineSize V p r - 1) (N - lineSize V p r)) ≤
          (lineSize V p r - 1) * (N - lineSize V p r) := by
      intro p r hr
      obtain ⟨h1, h2⟩ := lineSize_bounds V p hnk r hr
      rw [← hN] at h2
      by_cases hheavy : N + 1 < 2 * lineSize V p r
      · have hrem : removed p r = ∅ := by
          simp only [removed]
          exact ite_eq_right (fun h => by omega)
        have hadd : (added p r).card = N - lineSize V p r := by
          obtain ⟨v, _, hvr⟩ := Finset.mem_image.mp hr
          have hinj : Function.Injective r := by
            subst hvr
            intro a b hab
            exact Subtype.ext (v.property hab)
          have hsub : V.filter (fun v => drop_pos v p = r) ⊆ root_fiber p r := by
            intro u hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
          have hinter : V ∩ root_fiber p r = V.filter (fun v => drop_pos v p = r) := by
            ext u
            simp [root_fiber]
          simp only [added, ite_eq_left hheavy]
          rw [Finset.card_sdiff, hinter, root_fiber_card_eq' p r hinj hnk]
          rfl
        have hmin : min (lineSize V p r - 1) (N - lineSize V p r) =
            N - lineSize V p r := min_eq_right (by omega)
        rw [hrem, Finset.union_empty, hadd, hmin]
        have hcost := midline_cost_lower N (lineSize V p r) h1 h2
        rw [hmin] at hcost
        exact le_of_eq (Nat.add_sub_of_le hcost)
      · have hadd : added p r = ∅ := by
          simp only [added]
          exact ite_eq_right hheavy
        rw [hadd, Finset.empty_union]
        by_cases hcond : 2 * lineSize V p r ≤ N + 1 ∧ ∃ y ∈ I, drop_pos y p = r
        · obtain ⟨y, hyI, hyr⟩ := hcond.2
          have hyV : y ∈ V := (Finset.mem_sdiff.mp (hIsub hyI)).1
          have hrem : (removed p r).card ≤ lineSize V p r - 1 := by
            simp only [removed, ite_eq_left hcond]
            have hsub : V.filter (fun v => drop_pos v p = r) \ I ⊆
                (V.filter (fun v => drop_pos v p = r)).erase y := by
              intro u hu
              obtain ⟨huf, huI⟩ := Finset.mem_sdiff.mp hu
              exact Finset.mem_erase.mpr ⟨fun h => huI (h ▸ hyI), huf⟩
            refine (Finset.card_le_card hsub).trans_eq ?_
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hyV, hyr⟩)]
            rfl
          rcases Nat.eq_or_lt_of_le h1 with hone | htwo
          · have : (removed p r).card = 0 := by omega
            simp [this]
          · have hmin : min (lineSize V p r - 1) (N - lineSize V p r) =
                lineSize V p r - 1 := min_eq_left (by omega)
            rw [hmin]
            have hcost := midline_cost_lower N (lineSize V p r) h1 h2
            have hmul := Nat.mul_le_mul_left (N / 2) hrem
            rw [hmin] at hcost
            calc
              N / 2 * (removed p r).card +
                  ((lineSize V p r - 1) * (N - lineSize V p r) -
                    N / 2 * (lineSize V p r - 1))
                  ≤ N / 2 * (lineSize V p r - 1) +
                      ((lineSize V p r - 1) * (N - lineSize V p r) -
                        N / 2 * (lineSize V p r - 1)) := Nat.add_le_add_right hmul _
              _ = _ := Nat.add_sub_of_le hcost
        · have : removed p r = ∅ := by
            simp only [removed]
            exact ite_eq_right hcond
          simp [this]
    have hpsi : psi V = ∑ p : Fin k, ∑ r ∈ rootsAt V p,
        (lineSize V p r - 1) * (N - lineSize V p r) := psi_eq_sum_lines V hnk
    calc N / 2 * (symmDiff V (T ∪ I)).card + midlineDeficit V
        ≤ N / 2 * ∑ p : Fin k, ∑ r ∈ rootsAt V p, (added p r ∪ removed p r).card +
            midlineDeficit V :=
          by
            have hcard := (Finset.card_le_card hcover).trans
              (Finset.card_biUnion_le.trans
                (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)))
            exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hcard) _
      _ = ∑ p : Fin k, ∑ r ∈ rootsAt V p,
          (N / 2 * (added p r ∪ removed p r).card +
            ((lineSize V p r - 1) * (N - lineSize V p r) -
              N / 2 * min (lineSize V p r - 1) (N - lineSize V p r))) := by
          simp only [midlineDeficit, hN, Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ psi V := by
          rw [hpsi]
          exact Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (hline p))

/-- The edit bound in terms of the edge--vertex boundary gap. -/
theorem edit_bound (V : Finset (ArrVertex n k)) (hnk : k ≤ n) :
    ∃ T I : Finset (ArrVertex n k),
      (∀ x ∈ T, ∃ p : Fin k, root_fiber p (drop_pos x p) ⊆ T) ∧
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ arr_adjacent x y) ∧
      external_neighbors V + (n - k + 1) / 2 * (symmDiff V (T ∪ I)).card ≤
        (edgeBoundary V).card := by
  obtain ⟨T, I, hT, hI, h⟩ := edit_bound_psi V hnk
  refine ⟨T, I, hT, hI, ?_⟩
  rw [card_edgeBoundary_eq]
  have hD := midlineDeficit_nonneg V hnk
  omega

/-- The edit bound also pays for collisions and non-midpoint partial lines.
`midlineDeficit` is the sum of the linewise cost left after the sharp
`floor((n-k+1)/2)` edit charge. -/
theorem edit_bound_midline (V : Finset (ArrVertex n k)) (hnk : k ≤ n) :
    ∃ T I : Finset (ArrVertex n k),
      (∀ x ∈ T, ∃ p : Fin k, root_fiber p (drop_pos x p) ⊆ T) ∧
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ arr_adjacent x y) ∧
      external_neighbors V + (n - k + 1) / 2 * (symmDiff V (T ∪ I)).card +
          midlineDeficit V ≤ (edgeBoundary V).card := by
  obtain ⟨T, I, hT, hI, h⟩ := edit_bound_psi V hnk
  refine ⟨T, I, hT, hI, ?_⟩
  rw [card_edgeBoundary_eq]
  omega

/-- Quantitative near-equality for the sharp edit bound.  If an admissible
approximation uses `d` edits, with `d` no larger than the sum `L` of the
linewise minimum charges, then an excess of at most `ε` above the sharp bound
forces both the midpoint penalty and the unused charge `L-d` to be small. -/
theorem edit_bound_near_equality (V : Finset (ArrVertex n k)) (hnk : k ≤ n)
    (d ε : ℕ)
    (hdL : d ≤ ∑ p : Fin k, ∑ r ∈ rootsAt V p,
      min (lineSize V p r - 1) (n - k + 1 - lineSize V p r))
    (hnear : (edgeBoundary V).card ≤ external_neighbors V +
      (n - k + 1) / 2 * d + ε) :
    cross_collisions V + midlineDeficit V + (n - k + 1) / 2 *
        ((∑ p : Fin k, ∑ r ∈ rootsAt V p,
          min (lineSize V p r - 1) (n - k + 1 - lineSize V p r)) - d) ≤ ε := by
  have hid := psi_eq_midlineDeficit_add V hnk
  rw [card_edgeBoundary_eq, hid] at hnear
  set L := ∑ p : Fin k, ∑ r ∈ rootsAt V p,
      min (lineSize V p r - 1) (n - k + 1 - lineSize V p r)
  have hsplit : (n - k + 1) / 2 * L =
      (n - k + 1) / 2 * d + (n - k + 1) / 2 * (L - d) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

/-- **Sharpness of the edit bound.** For `N = n - k + 1 ≥ 3` there is a set
with a positive edge--vertex gap which no union `T` of full lines plus
line-independent set `I` approximates better than `gap / ⌊N/2⌋` edits. -/
theorem edit_bound_sharp (hk : 1 ≤ k) (hnk : k ≤ n) (hN : 3 ≤ n - k + 1) :
    ∃ V : Finset (ArrVertex n k),
      external_neighbors V < (edgeBoundary V).card ∧
      ∀ T I : Finset (ArrVertex n k),
        (∀ x ∈ T, ∃ p : Fin k, root_fiber p (drop_pos x p) ⊆ T) →
        (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ arr_adjacent x y) →
        (edgeBoundary V).card ≤
          external_neighbors V + (n - k + 1) / 2 * (symmDiff V (T ∪ I)).card := by
  classical
  set N := n - k + 1 with hNdef
  set f := (N + 1) / 2 with hf
  let v0 : ArrVertex n k := ⟨Fin.castLE hnk, Fin.castLE_injective hnk⟩
  let p : Fin k := ⟨0, hk⟩
  set r := drop_pos v0 p with hr
  have hinj : Function.Injective r := by
    intro a b hab
    exact Subtype.ext (v0.property hab)
  have hL : (root_fiber p r).card = N := root_fiber_card_eq' p r hinj hnk
  obtain ⟨V, hVL, hVf⟩ := Finset.exists_subset_card_eq
    (show f ≤ (root_fiber p r).card by omega)
  have hline : ∀ u ∈ V, drop_pos u p = r := fun u hu =>
    (Finset.mem_filter.mp (hVL hu)).2
  -- Two words agreeing off `a` and off `b ≠ a` are equal.
  have hagree : ∀ (x y : ArrVertex n k) (a b : Fin k), a ≠ b →
      drop_pos x a = drop_pos y a → drop_pos x b = drop_pos y b → x = y := by
    intro x y a b hab ha hb
    apply Subtype.ext
    funext s
    by_cases hs : s = a
    · exact congrFun hb ⟨s, fun h => hab (hs.symm.trans h)⟩
    · exact congrFun ha ⟨s, hs⟩
  have hsame : ∀ (x y : ArrVertex n k) (a : Fin k),
      drop_pos x a = drop_pos y a → x.val a = y.val a → x = y := by
    intro x y a h ha
    apply Subtype.ext
    funext s
    by_cases hs : s = a
    · rw [hs]; exact ha
    · exact congrFun h ⟨s, hs⟩
  have hmult : ∀ w, mult V w ≤ 1 := by
    intro w
    refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
    obtain ⟨hwV, u, huV, hu⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2
    obtain ⟨_, u', hu'V, hu'⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).2).2
    by_contra hab
    have huu' : drop_pos u p = drop_pos u' p := (hline u huV).trans (hline u' hu'V).symm
    have hoff : ∀ (c d : Fin k) (z z' : ArrVertex n k), c ≠ d → z' ∈ V →
        drop_pos w c = drop_pos z c → drop_pos w d = drop_pos z' d → z ∈ V → c ≠ p := by
      intro c d z z' hcd hz' hc hd hz hcp
      subst hcp
      have hwr : drop_pos w p = drop_pos z' p :=
        hc.trans ((hline z hz).trans (hline z' hz').symm)
      exact hwV (hagree w z' p d hcd hwr hd ▸ hz')
    have hap : a ≠ p := hoff a b u u' hab hu'V hu hu' huV
    have hbp : b ≠ p := hoff b a u' u (Ne.symm hab) huV hu' hu hu'V
    have h1 : w.val p = u.val p := congrFun hu ⟨p, Ne.symm hap⟩
    have h2 : w.val p = u'.val p := congrFun hu' ⟨p, Ne.symm hbp⟩
    have huu : u = u' := hsame u u' p huu' (h1.symm.trans h2)
    exact hwV (hagree w u a b hab hu (huu ▸ hu') ▸ huV)
  have hX : cross_collisions V = 0 := by
    rw [cross_collisions_eq_sum]
    refine Finset.sum_eq_zero (fun w _ => ?_)
    have := hmult w
    omega
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  have hpsi : psi V = (f - 1) * (N - f) := by
    have h0 : psi V = ∑ q : Fin k, ∑ s ∈ rootsAt V q,
        (lineSize V q s - 1) * (N - lineSize V q s) := psi_eq_sum_lines V hnk
    rw [h0, Finset.sum_eq_single p]
    · have hroots : rootsAt V p = {r} := by
        unfold rootsAt
        rw [Finset.image_congr (g := fun _ => r) (fun u hu => hline u hu),
          Finset.image_const hVne]
      have hsize : lineSize V p r = f := by
        unfold lineSize
        rw [Finset.filter_true_of_mem hline, hVf]
      rw [hroots, Finset.sum_singleton, hsize]
    · intro q _ hqp
      refine Finset.sum_eq_zero (fun s _ => ?_)
      have hle : lineSize V q s ≤ 1 := by
        refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
        obtain ⟨haV, haq⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbV, hbq⟩ := Finset.mem_filter.mp hb
        exact hagree a b p q (Ne.symm hqp)
          ((hline a haV).trans (hline b hbV).symm) (haq.trans hbq.symm)
      rw [show lineSize V q s - 1 = 0 by omega, Nat.zero_mul]
    · exact fun h => absurd (Finset.mem_univ p) h
  have hgap : (edgeBoundary V).card = external_neighbors V + (f - 1) * (N - f) := by
    rw [card_edgeBoundary_eq, hX, hpsi, Nat.add_zero]
  refine ⟨V, ?_, fun T I hT hI => ?_⟩
  · have : 0 < (f - 1) * (N - f) := Nat.mul_pos (by omega) (by omega)
    omega
  have hhalf : N / 2 * min (f - 1) (N - f) = (f - 1) * (N - f) := by
    rcases Nat.even_or_odd' N with ⟨m, hm | hm⟩
    · have h1 : N / 2 = m := by omega
      have h2 : N - f = m := by omega
      rw [h1, h2, Nat.min_eq_left (by omega), Nat.mul_comm]
    · have h1 : N / 2 = m := by omega
      have h2 : N - f = m := by omega
      have h3 : f - 1 = m := by omega
      rw [h1, h2, h3, Nat.min_self]
  have hmin : min (f - 1) (N - f) ≤ (symmDiff V (T ∪ I)).card := by
    by_cases hTe : T = ∅
    · -- `I` keeps at most one word of `V`.
      have hIV : (V ∩ I).card ≤ 1 := by
        refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
        obtain ⟨haV, haI⟩ := Finset.mem_inter.mp ha
        obtain ⟨hbV, hbI⟩ := Finset.mem_inter.mp hb
        by_contra hab
        refine hI a haI b hbI hab ?_
        have huniq : Finset.univ.filter (fun s : Fin k => a.val s ≠ b.val s) = {p} := by
          ext s
          rw [Finset.mem_filter, Finset.mem_singleton]
          have hoffp : ∀ t : Fin k, t ≠ p → a.val t = b.val t := fun t ht =>
            congrFun ((hline a haV).trans (hline b hbV).symm) ⟨t, ht⟩
          constructor
          · intro h
            by_contra hsp
            exact h.2 (hoffp s hsp)
          · rintro rfl
            exact ⟨Finset.mem_univ _, fun h => hab (hsame a b p
              ((hline a haV).trans (hline b hbV).symm) h)⟩
        unfold arr_adjacent
        rw [huniq, Finset.card_singleton]
      have hsub : V \ I ⊆ symmDiff V (T ∪ I) := by
        intro x hx
        obtain ⟨hxV, hxI⟩ := Finset.mem_sdiff.mp hx
        rw [hTe, Finset.empty_union]
        exact Finset.mem_symmDiff.mpr (Or.inl ⟨hxV, hxI⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_sdiff_add_card_inter V I
      omega
    · obtain ⟨x, hx⟩ := Finset.nonempty_of_ne_empty hTe
      obtain ⟨q, hq⟩ := hT x hx
      set L := root_fiber q (drop_pos x q) with hLdef
      have hLc : L.card = N := by
        apply root_fiber_card_eq' q _ _ hnk
        intro a b hab
        exact Subtype.ext (x.property hab)
      have hsub : L \ V ⊆ symmDiff V (T ∪ I) := by
        intro y hy
        obtain ⟨hyL, hyV⟩ := Finset.mem_sdiff.mp hy
        exact Finset.mem_symmDiff.mpr
          (Or.inr ⟨Finset.mem_union_left _ (hq hyL), hyV⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_sdiff_add_card_inter L V
      have hcap : (L ∩ V).card ≤ f := hVf ▸ Finset.card_le_card Finset.inter_subset_right
      omega
  rw [hgap, ← hhalf]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hmin) _

end Arrangement.Incidence
