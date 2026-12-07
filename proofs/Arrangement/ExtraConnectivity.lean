/-
  ExtraConnectivity.lean
  ======================
  A Lean definition of `g`-extra connectivity for arrangement graphs, and the
  corollary that a partial-star boundary is a valid `g`-extra cut.
-/

import Arrangement.StarCut
import Mathlib.Data.ENat.Lattice

set_option autoImplicit false

namespace Arrangement.ExtraConnectivity

open Arrangement.StarCut

variable {n k : ℕ}

/-- The reachability component of `x` inside `T`. -/
noncomputable def componentIn (T : Finset (ArrVertex n k)) (x : ArrVertex n k) :
    Finset (ArrVertex n k) := by
  classical
  exact T.filter (fun y => ReachIn T x y)

/-- A `g`-extra cut: deleting `F` leaves at least two components, and every
remaining component has at least `g + 1` vertices. -/
def IsGExtraCut (F : Finset (ArrVertex n k)) (g : ℕ) : Prop :=
  (∃ x ∈ Finset.univ \ F, ∃ y ∈ Finset.univ \ F,
      ¬ ReachIn (Finset.univ \ F) x y) ∧
  ∀ x ∈ Finset.univ \ F,
      g + 1 ≤ (componentIn (Finset.univ \ F) x).card

/-- Minimum `g`-extra-cut size. The value is `∞` when no valid cut exists. -/
noncomputable def kappa (g n k : ℕ) : ℕ∞ :=
  ⨅ F : Finset (ArrVertex n k), ⨅ _ : IsGExtraCut F g, (F.card : ℕ∞)

lemma kappa_le_of_isGExtraCut {F : Finset (ArrVertex n k)} {g : ℕ}
    (h : IsGExtraCut F g) : kappa g n k ≤ (F.card : ℕ∞) := by
  unfold kappa
  exact (iInf_le _ F).trans (iInf_le _ h)

lemma ReachIn.mono {T U : Finset (ArrVertex n k)} (hTU : T ⊆ U)
    {x y : ArrVertex n k} (h : ReachIn T x y) : ReachIn U x y :=
  by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.tail ih ⟨hTU hbc.1, hTU hbc.2.1, hbc.2.2⟩

lemma ReachIn.right_mem {T : Finset (ArrVertex n k)} {x y : ArrVertex n k}
    (hx : x ∈ T) (h : ReachIn T x y) : y ∈ T := by
  induction h with
  | refl => exact hx
  | tail _ hstep ih => exact hstep.2.1

lemma ReachIn.stays_left {S F T : Finset (ArrVertex n k)}
    (hT : T = S ∪ F) (hno : ∀ x ∈ S, ∀ y ∈ F, ¬ arr_adjacent x y)
    {x y : ArrVertex n k} (hx : x ∈ S) (h : ReachIn T x y) : y ∈ S := by
  induction h with
  | refl => exact hx
  | tail _ hstep ih =>
      have hcT : _ ∈ T := hstep.2.1
      rw [hT, Finset.mem_union] at hcT
      rcases hcT with hcS | hcF
      · exact hcS
      · exact absurd hstep.2.2 (hno _ ih _ hcF)

lemma ReachIn.stays_right {S F T : Finset (ArrVertex n k)}
    (hT : T = S ∪ F) (hno : ∀ x ∈ S, ∀ y ∈ F, ¬ arr_adjacent x y)
    {x y : ArrVertex n k} (hx : x ∈ F) (h : ReachIn T x y) : y ∈ F := by
  induction h with
  | refl => exact hx
  | tail _ hstep ih =>
      have hcT : _ ∈ T := hstep.2.1
      rw [hT, Finset.mem_union] at hcT
      rcases hcT with hcS | hcF
      · exact absurd (adj_symm hstep.2.2) (hno _ hcS _ ih)
      · exact hcF

lemma componentIn_eq_left {S F T : Finset (ArrVertex n k)}
    (hT : T = S ∪ F) (hno : ∀ x ∈ S, ∀ y ∈ F, ¬ arr_adjacent x y)
    (hSconn : ∀ x ∈ S, ∀ y ∈ S, ReachIn S x y)
    {x : ArrVertex n k} (hx : x ∈ S) :
    componentIn T x = S := by
  classical
  ext y
  constructor
  · intro hy
    rw [componentIn] at hy
    exact ReachIn.stays_left hT hno hx (Finset.mem_filter.mp hy).2
  · intro hy
    rw [componentIn]
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [hT, Finset.mem_union]
      exact Or.inl hy
    · exact ReachIn.mono (by rw [hT]; exact Finset.subset_union_left)
        (hSconn x hx y hy)

lemma componentIn_eq_right {S F T : Finset (ArrVertex n k)}
    (hT : T = S ∪ F) (hno : ∀ x ∈ S, ∀ y ∈ F, ¬ arr_adjacent x y)
    (hFconn : ∀ x ∈ F, ∀ y ∈ F, ReachIn F x y)
    {x : ArrVertex n k} (hx : x ∈ F) :
    componentIn T x = F := by
  classical
  ext y
  constructor
  · intro hy
    rw [componentIn] at hy
    exact ReachIn.stays_right hT hno hx (Finset.mem_filter.mp hy).2
  · intro hy
    rw [componentIn]
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [hT, Finset.mem_union]
      exact Or.inr hy
    · exact ReachIn.mono (by rw [hT]; exact Finset.subset_union_right)
        (hFconn x hx y hy)

/-- A partial-star boundary is a valid `g`-extra cut whenever both residual
components are at least `g + 1`. -/
theorem star_boundary_isGExtraCut
    (hk : 3 ≤ k) (hkn : k < n)
    {v : ArrVertex n k} {S : Finset (ArrVertex n k)}
    (hS : PartialStar v S) (g : ℕ) (hg : g + 1 ≤ S.card) :
    IsGExtraCut (boundary S) g := by
  obtain ⟨hSconn, hFconn, hnoedge, hdisj, hunion, hSne, hcard⟩ :=
    star_cut_two_components hk hkn hS
  let T := Finset.univ \ boundary S
  have hT : T = S ∪ far S := by
    rw [hunion]
  have hno : ∀ x ∈ S, ∀ y ∈ far S, ¬ arr_adjacent x y := by
    intro x hx y hy
    exact hnoedge x hx y hy
  have hfar_ne : (far S).Nonempty := by
    have hpos : 0 < (far S).card :=
      lt_of_lt_of_le (Finset.card_pos.mpr hSne) hcard
    exact Finset.card_pos.mp hpos
  obtain ⟨z, hzF⟩ := hfar_ne
  have hzT : z ∈ T := by
    rw [hT, Finset.mem_union]
    exact Or.inr hzF
  have hvT : v ∈ T := by
    rw [hT, Finset.mem_union]
    exact Or.inl hS.center_mem
  constructor
  · refine ⟨v, hvT, z, hzT, ?_⟩
    intro hreach
    have hzS : z ∈ S := ReachIn.stays_left hT hno hS.center_mem hreach
    exact (Finset.disjoint_left.mp hdisj) hzS hzF
  · intro x hxT
    have hxT' : x ∈ T := by simpa [T] using hxT
    change g + 1 ≤ (componentIn T x).card
    rw [hT, Finset.mem_union] at hxT'
    rcases hxT' with hxS | hxF
    · rw [componentIn_eq_left hT hno hSconn hxS]
      exact hg
    · rw [componentIn_eq_right hT hno hFconn hxF]
      exact le_trans hg hcard

/-- The resulting upper bound on the minimum `g`-extra-cut size. -/
theorem kappa_le_star_boundary
    (hk : 3 ≤ k) (hkn : k < n)
    {v : ArrVertex n k} {S : Finset (ArrVertex n k)}
    (hS : PartialStar v S) (g : ℕ) (hg : g + 1 ≤ S.card) :
    kappa g n k ≤ ((boundary S).card : ℕ∞) :=
  kappa_le_of_isGExtraCut (star_boundary_isGExtraCut hk hkn hS g hg)

end Arrangement.ExtraConnectivity
