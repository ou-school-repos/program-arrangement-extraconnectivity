/-
  ExtraConnectivity.lean
  ======================
  A Lean definition of `g`-extra connectivity for arrangement graphs, and the
  corollary that a partial-star boundary is a valid `g`-extra cut.
-/

import Arrangement.StarCut
import Arrangement.Capstone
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

/-- The structural conclusion of a fault-resilience theorem: after deleting
`F`, either the remainder is connected, or one component contains all but at
most `g` surviving vertices. -/
def HasLargeComponentRemainder (F : Finset (ArrVertex n k)) (g : ℕ) : Prop :=
  (∀ x ∈ Finset.univ \ F, ∀ y ∈ Finset.univ \ F,
      ReachIn (Finset.univ \ F) x y) ∨
  ∃ z ∈ Finset.univ \ F,
      ((Finset.univ \ F) \ componentIn (Finset.univ \ F) z).card ≤ g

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

/-- A fault-resilience conclusion with at most `g` vertices outside one
component rules out a `(g+1)`-extra cut. -/
theorem not_isGExtraCut_of_largeComponentRemainder
    {F : Finset (ArrVertex n k)} {g : ℕ}
    (hres : HasLargeComponentRemainder F g) : ¬ IsGExtraCut F g := by
  classical
  intro hcut
  obtain ⟨x, hx, y, hy, hsep⟩ := hcut.1
  let T := Finset.univ \ F
  rcases hres with hconn | ⟨z, hz, hsmall⟩
  · exact hsep (hconn x hx y hy)
  · let C := componentIn T z
    have hzT : z ∈ T := hz
    have hnotboth : ¬ (x ∈ C ∧ y ∈ C) := by
      intro hxy
      have hxReach : ReachIn T z x := (Finset.mem_filter.mp hxy.1).2
      have hyReach : ReachIn T z y := (Finset.mem_filter.mp hxy.2).2
      exact hsep (ReachIn.symm hxReach |>.trans hyReach)
    have houtside : x ∉ C ∨ y ∉ C := by
      by_cases hxC : x ∈ C
      · exact Or.inr (fun hyC => hnotboth ⟨hxC, hyC⟩)
      · exact Or.inl hxC
    have hwitness : ∃ w, w ∉ C ∧ w ∈ T := by
      rcases houtside with hxout | hyout
      · exact ⟨x, hxout, hx⟩
      · exact ⟨y, hyout, hy⟩
    obtain ⟨w, hw, hwT⟩ := hwitness
    have hcompSub : componentIn T w ⊆ T \ C := by
      intro v hv
      have hvT : v ∈ T := (Finset.mem_filter.mp hv).1
      have hwv : ReachIn T w v := (Finset.mem_filter.mp hv).2
      refine Finset.mem_sdiff.mpr ⟨hvT, ?_⟩
      intro hvC
      have hzv : ReachIn T z v := (Finset.mem_filter.mp hvC).2
      have hzw : ReachIn T z w := hzv.trans (ReachIn.symm hwv)
      exact hw (Finset.mem_filter.mpr ⟨hwT, hzw⟩)
    have hcard : (componentIn T w).card ≤ g := by
      calc
        (componentIn T w).card ≤ (T \ C).card := Finset.card_le_card hcompSub
        _ ≤ g := by simpa [T, C] using hsmall
    have hlarge : g + 1 ≤ (componentIn T w).card := by
      simpa [T] using hcut.2 w (by simpa [T] using hwT)
    omega

/-- A fault-resilience theorem gives a lower bound on extra-connectivity:
if every deletion set of size at most `B` leaves either a connected graph or
one component with at most `g` vertices outside it, then no `g`-extra cut has
size at most `B`. -/
theorem kappa_ge_of_fault_resilience {g B : ℕ}
    (hres : ∀ F : Finset (ArrVertex n k), F.card ≤ B →
      HasLargeComponentRemainder F g) :
    ((B + 1 : ℕ) : ℕ∞) ≤ kappa g n k := by
  unfold kappa
  apply le_iInf
  intro F
  apply le_iInf
  intro hcut
  have hgt : B < F.card := by
    by_contra hnot
    have hle : F.card ≤ B := Nat.le_of_not_gt hnot
    exact not_isGExtraCut_of_largeComponentRemainder (hres F hle) hcut
  exact_mod_cast (Nat.succ_le_of_lt hgt)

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

/-! ## Every valid cut contains a component boundary -/

/-- The external boundary of a component of the surviving graph is contained
in the deleted cut: otherwise an outside neighbor would join that component. -/
lemma boundary_component_subset_cut (F : Finset (ArrVertex n k))
    {x : ArrVertex n k} (_hx : x ∈ Finset.univ \ F) :
    boundary (componentIn (Finset.univ \ F) x) ⊆ F := by
  classical
  let T := Finset.univ \ F
  let C := componentIn T x
  intro w hw
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨hwC, u, huC, hadj⟩ := hw
  have huT : u ∈ T := (Finset.mem_filter.mp huC).1
  have hxu : ReachIn T x u := (Finset.mem_filter.mp huC).2
  by_contra hwF
  have hwT : w ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwF⟩
  have huw : ReachIn T u w := ReachIn.single huT hwT hadj
  have hxw : ReachIn T x w := hxu.trans huw
  apply hwC
  change w ∈ componentIn T x
  exact Finset.mem_filter.mpr ⟨hwT, hxw⟩

/-- An extra cut has a surviving component of admissible size at most half
the graph, and the component's external boundary is no larger than the cut. -/
theorem gExtraCut_has_small_component {F : Finset (ArrVertex n k)} {g : ℕ}
    (hcut : IsGExtraCut F g) :
    ∃ C : Finset (ArrVertex n k),
      g + 1 ≤ C.card ∧
      2 * C.card ≤ Fintype.card (ArrVertex n k) ∧
      boundary C ⊆ F := by
  classical
  obtain ⟨x, hx, y, hy, hsep⟩ := hcut.1
  let T := Finset.univ \ F
  let Cx := componentIn T x
  let Cy := componentIn T y
  have hxT : x ∈ T := hx
  have hyT : y ∈ T := hy
  have hCx : g + 1 ≤ Cx.card := hcut.2 x hx
  have hCy : g + 1 ≤ Cy.card := hcut.2 y hy
  have hyNotCx : y ∉ Cx := by
    intro hyCx
    exact hsep (Finset.mem_filter.mp hyCx).2
  have hdisj : Disjoint Cx Cy := by
    rw [Finset.disjoint_left]
    intro z hzCx hzCy
    have hxz : ReachIn T x z := (Finset.mem_filter.mp hzCx).2
    have hyz : ReachIn T y z := (Finset.mem_filter.mp hzCy).2
    exact hsep (hxz.trans (ReachIn.symm hyz))
  have hsum : Cx.card + Cy.card ≤ Fintype.card (ArrVertex n k) := by
    calc
      Cx.card + Cy.card = (Cx ∪ Cy).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ Fintype.card (ArrVertex n k) := Finset.card_le_univ _
  by_cases hsmall : Cx.card ≤ Cy.card
  · refine ⟨Cx, hCx, ?_, ?_⟩
    · omega
    · exact boundary_component_subset_cut F hxT
  · refine ⟨Cy, hCy, ?_, ?_⟩
    · omega
    · exact boundary_component_subset_cut F hyT

/-- Profile lower bounds transfer to every valid extra cut through one of its
smaller surviving components. -/
theorem boundary_profile_le_gExtraCut {F : Finset (ArrVertex n k)} {g : ℕ}
    (hcut : IsGExtraCut F g) :
    ∃ r : ℕ, g + 1 ≤ r ∧
      2 * r ≤ Fintype.card (ArrVertex n k) ∧
      boundary_profile r n k ≤ F.card := by
  obtain ⟨C, hsize, hhalf, hboundary⟩ := gExtraCut_has_small_component hcut
  refine ⟨C.card, hsize, hhalf, ?_⟩
  calc
    boundary_profile C.card n k ≤ external_neighbors C :=
      boundary_profile_le C rfl
    _ = (boundary C).card := (card_boundary C).symm
    _ ≤ F.card := Finset.card_le_card hboundary

/-- If a constant `LB` lower-bounds every admissible component profile value
`Phi_{n,k}(r)` for `g+1 <= r` and `2r <= |V(A(n,k))|`, then `LB` lower-bounds
the minimum `g`-extra-cut size `kappa_g`. -/
theorem kappa_ge_of_profile_lower {g : ℕ} {LB : ℕ}
    (hprof : ∀ r : ℕ, g + 1 ≤ r →
      2 * r ≤ Fintype.card (ArrVertex n k) →
      LB ≤ boundary_profile r n k) :
    (LB : ℕ∞) ≤ kappa g n k := by
  unfold kappa
  apply le_iInf
  intro F
  apply le_iInf
  intro hcut
  obtain ⟨r, hr1, hr2, hbound⟩ := boundary_profile_le_gExtraCut hcut
  exact_mod_cast (hprof r hr1 hr2).trans hbound

/-- Exact `g`-extra-connectivity from any valid `g`-extra cut and matching
lower bounds on every admissible fixed-volume profile. -/
theorem kappa_eq_of_cut_of_profile_lower
    {F : Finset (ArrVertex n k)} {g : ℕ}
    (hcut : IsGExtraCut F g)
    (hprof : ∀ r : ℕ, g + 1 ≤ r →
      2 * r ≤ Fintype.card (ArrVertex n k) →
      F.card ≤ boundary_profile r n k) :
    kappa g n k = (F.card : ℕ∞) := by
  apply le_antisymm
  · exact kappa_le_of_isGExtraCut hcut
  · exact kappa_ge_of_profile_lower hprof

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

/-- Pointwise profile lower bounds `L(r)` transfer to an infimum lower bound
on every valid `g`-extra cut, hence on `kappa_g`. -/
theorem kappa_ge_iInf_profile_lower {g : ℕ} (L : ℕ → ℕ)
    (hprof : ∀ r : ℕ, g + 1 ≤ r →
      2 * r ≤ Fintype.card (ArrVertex n k) →
      L r ≤ boundary_profile r n k) :
    (⨅ r : {r : ℕ // g + 1 ≤ r ∧ 2 * r ≤ Fintype.card (ArrVertex n k)},
        (L r.1 : ℕ∞)) ≤ kappa g n k := by
  unfold kappa
  apply le_iInf
  intro F
  apply le_iInf
  intro hcut
  obtain ⟨r, hr1, hr2, hbound⟩ := boundary_profile_le_gExtraCut hcut
  have hL := hprof r hr1 hr2
  have hle : (L r : ℕ∞) ≤ (F.card : ℕ∞) := by
    exact_mod_cast hL.trans hbound
  exact (iInf_le
    (fun x : {r : ℕ // g + 1 ≤ r ∧ 2 * r ≤ Fintype.card (ArrVertex n k)} =>
      (L x.1 : ℕ∞)) ⟨r, hr1, hr2⟩).trans hle

/-- Explicit unconditional lower bound for `kappa_g(A(n,k))` obtained from the
proved Hamming sandwich on admissible component sizes. -/
theorem kappa_ge_hamming_sandwich_lower (g n k : ℕ) (hnk : k ≤ n) :
    (⨅ r : {r : ℕ // g + 1 ≤ r ∧ 2 * r ≤ Fintype.card (ArrVertex n k)},
        (max 0 (((r.1 * k - E_seq r.1) * (n - k)) -
          sandwich_error r.1) : ℕ∞)) ≤ kappa g n k := by
  classical
  refine kappa_ge_iInf_profile_lower (n := n) (k := k) (g := g)
    (L := fun r => max 0 (((r * k - E_seq r) * (n - k)) - sandwich_error r)) ?_
  intro r hr1 hr2
  have hcard : r ≤ (Finset.univ : Finset (ArrVertex n k)).card := by
    have hN : (Finset.univ : Finset (ArrVertex n k)).card =
        Fintype.card (ArrVertex n k) := Finset.card_univ
    omega
  obtain ⟨V, hVsub, hVcard⟩ := Finset.exists_subset_card_eq hcard
  have hH := hamming_linear_le_profile_add_error r n k hnk ⟨V, hVcard⟩
  have hsub : (r * k - E_seq r) * (n - k) - sandwich_error r ≤
      boundary_profile r n k := by omega
  exact max_le (Nat.zero_le _) hsub

/-- Exact `g`-extra-connectivity from a valid partial-star cut and matching
lower bounds on the admissible fixed-volume profiles. -/
theorem kappa_eq_of_star_boundary_of_profile_lower
    (hk : 3 ≤ k) (hkn : k < n)
    {v : ArrVertex n k} {S : Finset (ArrVertex n k)}
    (hS : PartialStar v S) (g : ℕ) (hg : g + 1 ≤ S.card)
    (hprof : ∀ r : ℕ, g + 1 ≤ r →
      2 * r ≤ Fintype.card (ArrVertex n k) →
      (boundary S).card ≤ boundary_profile r n k) :
    kappa g n k = ((boundary S).card : ℕ∞) := by
  exact kappa_eq_of_cut_of_profile_lower
    (star_boundary_isGExtraCut hk hkn hS g hg) hprof

end Arrangement.ExtraConnectivity
