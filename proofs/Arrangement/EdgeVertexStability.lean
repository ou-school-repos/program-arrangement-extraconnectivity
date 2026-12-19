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

end Arrangement.Incidence
