import Arrangement.ArrDefs
import Mathlib.Tactic

/-!
# Two general closure facts for arrangement graphs

This leaf records a simple complement operation for finite graph boundaries
and the absence of 4-cycles in the tight-slack arrangement graph `A(k+1,k)`.
Both statements are structural; neither uses finite enumeration.
-/

namespace Arrangement

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The external vertex boundary in a finite simple graph. -/
noncomputable def graphBoundary (G : SimpleGraph V) (T : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => x ∉ T ∧ ∃ y ∈ T, G.Adj y x

/-- Vertices outside a set and its external boundary. -/
noncomputable def graphFar (G : SimpleGraph V) (T : Finset V) : Finset V :=
  Finset.univ \ (T ∪ graphBoundary G T)

/-- Complement closure preserves boundary size as an upper bound. -/
theorem graphBoundary_far_subset (G : SimpleGraph V) (T : Finset V) :
    graphBoundary G (graphFar G T) ⊆ graphBoundary G T := by
  classical
  intro x hx
  simp only [graphBoundary, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨hxnot, y, hy, hyx⟩ := hx
  have hyT : y ∉ T := by
    have := (Finset.mem_sdiff.mp hy).2
    simp only [Finset.mem_union, not_or] at this
    exact this.1
  have hxT : x ∉ T := by
    intro hxT
    have hyB : y ∈ graphBoundary G T := by
      simp only [graphBoundary, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hyT, x, hxT, G.symm hyx⟩
    exact (Finset.mem_sdiff.mp hy).2 (by simp [hyB])
  refine ⟨hxT, ?_⟩
  have hxB : x ∈ graphBoundary G T := by
    by_contra hxB
    apply hxnot
    simp only [graphFar, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, not_or]
    exact ⟨hxT, hxB⟩
  exact Finset.mem_filter.mp hxB |>.2.2

/-- The complement-closure size identity and boundary inequality. -/
theorem graphFar_card_and_boundary (G : SimpleGraph V) (T : Finset V) :
    (graphFar G T).card = Fintype.card V - T.card - (graphBoundary G T).card ∧
      (graphBoundary G (graphFar G T)).card ≤ (graphBoundary G T).card := by
  classical
  constructor
  · have hdisj : Disjoint T (graphBoundary G T) := by
      rw [Finset.disjoint_left]
      intro x hxT hxB
      have := (Finset.mem_filter.mp hxB).2.1
      exact this hxT
    have hcard := Finset.card_union_of_disjoint hdisj
    have hsub : T ∪ graphBoundary G T ⊆ Finset.univ := Finset.subset_univ _
    rw [graphFar, Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcard]
    omega
  · exact Finset.card_le_card (graphBoundary_far_subset G T)

private lemma adjacent_agree_away {n k : ℕ} {u w : ArrVertex n k}
    (h : arr_adjacent u w) {p : Fin k} (hp : u.val p ≠ w.val p) :
    ∀ r, r ≠ p → u.val r = w.val r := by
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h
  have hpmem : p ∈ Finset.univ.filter (fun r : Fin k => u.val r ≠ w.val r) := by
    simp [hp]
  rw [hq] at hpmem
  have hpq : p = q := Finset.mem_singleton.mp hpmem
  intro r hr
  by_contra hne
  have hrmem : r ∈ Finset.univ.filter (fun s : Fin k => u.val s ≠ w.val s) := by
    simp [hne]
  rw [hq] at hrmem
  exact hr (Finset.mem_singleton.mp hrmem |>.trans hpq.symm)

private lemma changed_symbol_not_in_image {n k : ℕ} {u w : ArrVertex n k}
    (h : arr_adjacent w u) {p : Fin k} (hp : w.val p ≠ u.val p) :
    u.val p ∉ Finset.univ.image w.val := by
  intro hm
  obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hm
  have hagree := adjacent_agree_away h hp
  by_cases hrp : r = p
  · subst r
    exact hp hr.symm
  · have hval : u.val r = u.val p := (hagree r hrp).symm.trans hr
    exact hrp (u.property hval)

private lemma same_missing_symbol {k : ℕ} (f : Fin k → Fin (k + 1))
    (hf : Function.Injective f) {a b : Fin (k + 1)}
    (ha : a ∉ Finset.univ.image f) (hb : b ∉ Finset.univ.image f) : a = b := by
  have hcard : (Finset.univ \ Finset.univ.image f).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_image_of_injective _ hf]
    simp
  have hamem : a ∈ Finset.univ \ Finset.univ.image f :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩
  have hbmem : b ∈ Finset.univ \ Finset.univ.image f :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have ha' : a ∈ ({x} : Finset (Fin (k + 1))) := by rwa [← hx]
  have hb' : b ∈ ({x} : Finset (Fin (k + 1))) := by rwa [← hx]
  exact (Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm

/-- In `A(k+1,k)`, the missing symbol is unique. Thus the opposite corner
of two distinct-coordinate two-step paths repeats that symbol and cannot be
an arrangement vertex. In particular, this graph has no 4-cycles. -/
theorem star_no_four_cycle_corner {k : ℕ} (u v w : ArrVertex (k + 1) k)
    (p q : Fin k) (hpq : p ≠ q)
    (hwu : arr_adjacent w u) (hwv : arr_adjacent w v)
    (hwp : w.val p ≠ u.val p) (hwq : w.val q ≠ v.val q) :
    ¬ ∃ z : ArrVertex (k + 1) k,
      z.val p = u.val p ∧ z.val q = v.val q := by
  intro hz
  obtain ⟨z, hp, hq⟩ := hz
  have hu := changed_symbol_not_in_image hwu hwp
  have hv := changed_symbol_not_in_image hwv hwq
  have hsame := same_missing_symbol w.val w.property hu hv
  have hcoords : z.val p = z.val q := hp.trans (hsame.trans hq.symm)
  exact hpq (z.property hcoords)

end Arrangement
