import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import Arrangement.GeneralKappaUpper

/-!
# PMC g-extra conditional diagnosability bridge

This file develops a generic finite-simple-graph bridge between the
`g`-extra vertex connectivity `kappa_g(G)` and the PMC `g`-extra conditional
diagnosability `t_g(G)`.  The definitions are self-contained on an arbitrary
finite simple graph `G : SimpleGraph V`.

The PMC model uses ordered tests: a fault-free vertex `u` testing `v` produces
`σ u v = true` exactly when `v` is faulty; tests made by faulty vertices are
unconstrained.  Two fault sets are indistinguishable when a common syndrome
is consistent with both.

Main results:
* `indistinguishable_neighborhoods`: for any nonempty `S`, the fault sets
  `N(S)` and `N[S]` are indistinguishable, with an explicit common syndrome.
* `tDiagnosable_kappa_add_g`: any two distinct `g`-extra fault sets of size
  at most `kappa_g + g` are distinguishable when `|V| > 2 (kappa_g + g)`.
* `not_tDiagnosable_kappa_add_g_succ`: if `kappa_g` is attained by `|N(S)|`
  for a connected `(g+1)`-set `S` and deleting closed neighborhoods of
  connected `(g+1)`-sets leaves a connected graph of size `> g`, then
  `kappa_g + g + 1`-diagnosability fails.
* `exact_diagnosability_eq_kappa_add_g`: the resulting exact formula.
-/

namespace Arrangement.Diagnosability

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Connectivity and reachability -/

/-- Reachability inside a finite vertex set `A`, using edges of `G`.  Every
vertex along the path, including both endpoints, belongs to `A`. -/
inductive ReachIn (G : SimpleGraph V) (A : Finset V) : V → V → Prop
  | refl {v : V} (hv : v ∈ A) : ReachIn G A v v
  | step {u v w : V} (hu : u ∈ A) (hv : v ∈ A) (huv : G.Adj u v)
      (h : ReachIn G A v w) : ReachIn G A u w

namespace ReachIn

variable {G : SimpleGraph V} {A B : Finset V} {u v w : V}

omit [Fintype V] [DecidableEq V] in
lemma left_mem (h : ReachIn G A u v) : u ∈ A := by
  induction h with
  | refl hv => exact hv
  | step hu _ _ _ _ => exact hu

omit [Fintype V] [DecidableEq V] in
lemma right_mem (h : ReachIn G A u v) : v ∈ A := by
  induction h with
  | refl hv => exact hv
  | step _ _ _ _ ih => exact ih

omit [Fintype V] [DecidableEq V] in
lemma mono (hAB : A ⊆ B) (h : ReachIn G A u v) : ReachIn G B u v := by
  induction h with
  | refl hv => exact refl (hAB hv)
  | step hu hv huv _ ih => exact step (hAB hu) (hAB hv) huv ih

omit [Fintype V] [DecidableEq V] in
lemma trans (huv : ReachIn G A u v) (hvw : ReachIn G A v w) : ReachIn G A u w := by
  induction huv with
  | refl _ => exact hvw
  | step hu hv hadj _ ih => exact step hu hv hadj (ih hvw)

omit [Fintype V] [DecidableEq V] in
lemma single_edge (hu : u ∈ A) (hv : v ∈ A) (h : G.Adj u v) : ReachIn G A u v :=
  step hu hv h (refl hv)

omit [Fintype V] [DecidableEq V] in
lemma append_edge (huv : ReachIn G A u v) (h : G.Adj v w) (hw : w ∈ A) :
    ReachIn G A u w :=
  trans huv (single_edge (right_mem huv) hw h)

omit [Fintype V] [DecidableEq V] in
lemma symm (h : ReachIn G A u v) : ReachIn G A v u := by
  induction h with
  | refl hv => exact refl hv
  | step hu hv hadj hrest ih =>
      exact ih.append_edge (SimpleGraph.adj_symm G hadj) hu

end ReachIn

/-- `S` induces a connected subgraph of `G` (and is nonempty). -/
def IsConnectedSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, ReachIn G S u v

/-- The `G - F` component containing `v`.  If `v ∈ F`, this is empty. -/
noncomputable def componentOf (G : SimpleGraph V) (F : Finset V) (v : V) : Finset V := by
  classical
  exact (Finset.univ \ F).filter (fun w => ReachIn G (Finset.univ \ F) v w)

lemma mem_componentOf_iff {G : SimpleGraph V} {F : Finset V} {v w : V} (_hv : v ∉ F) :
    w ∈ componentOf G F v ↔ w ∉ F ∧ ReachIn G (Finset.univ \ F) v w := by
  classical
  simp [componentOf]

lemma self_mem_componentOf {G : SimpleGraph V} {F : Finset V} {v : V} (hv : v ∉ F) :
    v ∈ componentOf G F v := by
  rw [mem_componentOf_iff hv]
  exact ⟨hv, ReachIn.refl (by simp [hv])⟩

lemma componentOf_eq_of_reach {G : SimpleGraph V} {F : Finset V} {v w : V}
    (hv : v ∉ F) (hw : w ∉ F) (h : ReachIn G (Finset.univ \ F) v w) :
    componentOf G F v = componentOf G F w := by
  ext x
  rw [mem_componentOf_iff hv, mem_componentOf_iff hw]
  constructor
  · rintro ⟨hx, hpath⟩
    exact ⟨hx, (ReachIn.symm h).trans hpath⟩
  · rintro ⟨hx, hpath⟩
    exact ⟨hx, h.trans hpath⟩

lemma componentOf_subset_of_subset {G : SimpleGraph V} {F F' : Finset V} (hFF : F ⊆ F')
    {v : V} (hv : v ∉ F') : componentOf G F' v ⊆ componentOf G F v := by
  intro w hw
  have hvF : v ∉ F := fun h => hv (hFF h)
  have hw' := (mem_componentOf_iff hv).mp hw
  rw [mem_componentOf_iff hvF]
  refine ⟨fun hwF => hw'.1 (hFF hwF), ?_⟩
  refine ReachIn.mono ?_ hw'.2
  intro x hx
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
  intro hxF
  exact hx (hFF hxF)

/-! ## `g`-extra fault sets, cuts, and `kappa_g` -/

/-- A `g`-extra fault set: the complement is nonempty and every component of
`G - F` has more than `g` vertices. -/
def IsGExtraFaultSet (G : SimpleGraph V) (g : ℕ) (F : Finset V) : Prop :=
  (∃ v : V, v ∉ F) ∧
  ∀ v : V, v ∉ F → g < (componentOf G F v).card

/-- A `g`-extra vertex cut: a `g`-extra fault set whose deletion disconnects
`G`. -/
def IsGExtraCut (G : SimpleGraph V) (g : ℕ) (F : Finset V) : Prop :=
  IsGExtraFaultSet G g F ∧
  ∃ u : V, u ∉ F ∧ ∃ v : V, v ∉ F ∧
    ¬ ReachIn G (Finset.univ \ F) u v

/-- Minimum size of a `g`-extra vertex cut; defaults to `0` if none exists.
The theorems below always assume a cut witness or an explicit minimizer. -/
noncomputable def kappaG (G : SimpleGraph V) (g : ℕ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, ∃ F : Finset V, IsGExtraCut G g F ∧ F.card = m then
    Nat.find h
  else 0

lemma kappaG_le {G : SimpleGraph V} {g : ℕ} {F : Finset V} (hF : IsGExtraCut G g F) :
    kappaG G g ≤ F.card := by
  classical
  have h : ∃ m : ℕ, ∃ F : Finset V, IsGExtraCut G g F ∧ F.card = m :=
    ⟨F.card, F, hF, rfl⟩
  unfold kappaG
  split
  · rename_i h'
    exact Nat.find_min' h' ⟨F, hF, rfl⟩
  · rename_i h'
    exact absurd h h'

/-! ## Open and closed neighborhoods -/

/-- External open neighborhood of `S` in `G` (vertices outside `S` adjacent to
some vertex of `S`). -/
noncomputable def openNbr (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∉ S ∧ ∃ u ∈ S, G.Adj u v)

/-- Closed external neighborhood `N[S] = N(S) ∪ S`. -/
noncomputable def closedNbr (G : SimpleGraph V) (S : Finset V) : Finset V :=
  openNbr G S ∪ S

lemma mem_openNbr_iff {G : SimpleGraph V} {S : Finset V} {v : V} :
    v ∈ openNbr G S ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj u v := by
  classical
  simp [openNbr]

lemma openNbr_subset_closedNbr {G : SimpleGraph V} {S : Finset V} :
    openNbr G S ⊆ closedNbr G S := by
  intro v hv
  exact Finset.mem_union_left _ hv

lemma disjoint_openNbr_S {G : SimpleGraph V} {S : Finset V} :
    Disjoint (openNbr G S) S := by
  rw [Finset.disjoint_left]
  intro v hv hS
  exact (mem_openNbr_iff.mp hv).1 hS

lemma card_closedNbr {G : SimpleGraph V} {S : Finset V} :
    (closedNbr G S).card = (openNbr G S).card + S.card := by
  classical
  unfold closedNbr
  rw [Finset.card_union_of_disjoint disjoint_openNbr_S]

/-! ## PMC syndromes and indistinguishability -/

/-- A directed syndrome on vertex pairs.  Only adjacent pairs are meaningful. -/
abbrev Syndrome (V : Type*) := V → V → Bool

/-- PMC consistency: when tester `u` is fault-free, `σ u v = true` iff tested
vertex `v` is faulty.  Tests by faulty vertices are unconstrained. -/
def Consistent (G : SimpleGraph V) (σ : Syndrome V) (F : Finset V) : Prop :=
  ∀ u v : V, G.Adj u v → u ∉ F → (σ u v = true ↔ v ∈ F)

/-- Two fault sets are indistinguishable when one PMC syndrome is consistent
with both. -/
def Indistinguishable (G : SimpleGraph V) (F₁ F₂ : Finset V) : Prop :=
  ∃ σ : Syndrome V, Consistent G σ F₁ ∧ Consistent G σ F₂

def Distinguishable (G : SimpleGraph V) (F₁ F₂ : Finset V) : Prop :=
  ¬ Indistinguishable G F₁ F₂

omit [Fintype V] [DecidableEq V] in
lemma Indistinguishable.symm {G : SimpleGraph V} {F₁ F₂ : Finset V}
    (h : Indistinguishable G F₁ F₂) : Indistinguishable G F₂ F₁ := by
  obtain ⟨σ, h₁, h₂⟩ := h
  exact ⟨σ, h₂, h₁⟩

/- A directed edge from a common fault-free tester distinguishes any vertex in
the symmetric difference of two fault sets. -/
omit [Fintype V] [DecidableEq V] in
lemma not_consistent_both_of_edge {G : SimpleGraph V} {σ : Syndrome V} {F₁ F₂ : Finset V}
    (h₁ : Consistent G σ F₁) (h₂ : Consistent G σ F₂)
    {o d : V} (hadj : G.Adj o d) (ho₁ : o ∉ F₁) (ho₂ : o ∉ F₂)
    (hd : (d ∈ F₁ ∧ d ∉ F₂) ∨ (d ∈ F₂ ∧ d ∉ F₁)) : False := by
  have hc₁ := h₁ o d hadj ho₁
  have hc₂ := h₂ o d hadj ho₂
  rcases hd with ⟨hd₁, hd₂⟩ | ⟨hd₁, hd₂⟩
  · have ht : σ o d = true := hc₁.mpr hd₁
    exact hd₂ (hc₂.mp ht)
  · have ht : σ o d = true := hc₂.mpr hd₁
    exact hd₂ (hc₁.mp ht)

omit [Fintype V] in
/-- No PMC syndrome can be consistent with two fault sets having an edge from
outside their union to their symmetric difference. -/
lemma no_edge_of_indistinguishable {G : SimpleGraph V} {F₁ F₂ : Finset V}
    (h : Indistinguishable G F₁ F₂) {o d : V} (hadj : G.Adj o d)
    (ho : o ∉ F₁ ∪ F₂)
    (hd : (d ∈ F₁ ∧ d ∉ F₂) ∨ (d ∈ F₂ ∧ d ∉ F₁)) : False := by
  obtain ⟨σ, hσ₁, hσ₂⟩ := h
  have ho₁ : o ∉ F₁ := fun hmem => ho (Finset.mem_union_left _ hmem)
  have ho₂ : o ∉ F₂ := fun hmem => ho (Finset.mem_union_right _ hmem)
  exact not_consistent_both_of_edge hσ₁ hσ₂ hadj ho₁ ho₂ hd

/-- Explicit syndrome for a nested pair `F₁ ⊆ F₂` with no edge from `V \ F₂`
to `F₂ \ F₁`. -/
noncomputable def pairSyndrome (F₁ _F₂ : Finset V) : Syndrome V := by
  classical
  exact fun u v => if u ∈ F₁ then false else decide (v ∈ F₁)

omit [Fintype V] in
lemma consistent_pairSyndrome_left {G : SimpleGraph V} (F₁ F₂ : Finset V) :
    Consistent G (pairSyndrome F₁ F₂) F₁ := by
  classical
  intro u v _ huv
  simp [pairSyndrome, huv]

omit [Fintype V] in
lemma consistent_pairSyndrome_right {G : SimpleGraph V} {F₁ F₂ : Finset V}
    (hsub : F₁ ⊆ F₂)
    (hno : ∀ u v : V, G.Adj u v → u ∉ F₂ → v ∈ F₂ → v ∈ F₁) :
    Consistent G (pairSyndrome F₁ F₂) F₂ := by
  classical
  intro u v hadj hu₂
  have hu₁ : u ∉ F₁ := fun hu => hu₂ (hsub hu)
  simp only [pairSyndrome, ite_eq_right hu₁, decide_eq_true_eq]
  constructor
  · intro hv₁
    exact hsub hv₁
  · intro hv₂
    exact hno u v hadj hu₂ hv₂

omit [Fintype V] in
/-- If `F₁ ⊆ F₂` and there is no edge from `V \ F₂` to `F₂ \ F₁`, then
`F₁` and `F₂` are PMC-indistinguishable. -/
lemma indistinguishable_of_subset_no_edges {G : SimpleGraph V} {F₁ F₂ : Finset V}
    (hsub : F₁ ⊆ F₂)
    (hno : ∀ u v : V, G.Adj u v → u ∉ F₂ → v ∈ F₂ → v ∈ F₁) :
    Indistinguishable G F₁ F₂ := by
  exact ⟨pairSyndrome F₁ F₂, consistent_pairSyndrome_left F₁ F₂,
    consistent_pairSyndrome_right hsub hno⟩

/-! ## The neighborhood pair `N(S)` and `N[S]` -/

private lemma no_edge_complement_closed_to_open {G : SimpleGraph V} {S : Finset V}
    {u v : V} (hadj : G.Adj u v) (hu : u ∉ closedNbr G S)
    (hv : v ∈ closedNbr G S) : v ∈ openNbr G S := by
  have hv' : v ∈ openNbr G S ∨ v ∈ S := Finset.mem_union.mp hv
  rcases hv' with hvopen | hvS
  · exact hvopen
  · exfalso
    have huv_open : u ∈ openNbr G S := by
      rw [mem_openNbr_iff]
      exact ⟨fun huS => hu (Finset.mem_union_right _ huS), v, hvS,
        SimpleGraph.adj_symm G hadj⟩
    exact hu (openNbr_subset_closedNbr huv_open)

/-- Core construction: for every nonempty `S`, the open and closed
neighborhoods `N(S)` and `N[S]` are indistinguishable in the PMC model. -/
lemma indistinguishable_neighborhoods {G : SimpleGraph V} {S : Finset V}
    (_hS : S.Nonempty) :
    Indistinguishable G (openNbr G S) (closedNbr G S) := by
  apply indistinguishable_of_subset_no_edges openNbr_subset_closedNbr
  intro u v hadj hu hv
  exact no_edge_complement_closed_to_open hadj hu hv

/-- The explicit common PMC syndrome for `N(S)` and `N[S]`. -/
lemma pairSyndrome_neighborhoods_consistent {G : SimpleGraph V} {S : Finset V}
    (_hS : S.Nonempty) :
    Consistent G (pairSyndrome (openNbr G S) (closedNbr G S)) (openNbr G S) ∧
    Consistent G (pairSyndrome (openNbr G S) (closedNbr G S)) (closedNbr G S) := by
  refine ⟨consistent_pairSyndrome_left _ _, ?_⟩
  apply consistent_pairSyndrome_right openNbr_subset_closedNbr
  intro u v hadj hu hv
  exact no_edge_complement_closed_to_open hadj hu hv

lemma openNbr_ne_closedNbr {G : SimpleGraph V} {S : Finset V} (hS : S.Nonempty) :
    openNbr G S ≠ closedNbr G S := by
  intro heq
  obtain ⟨s, hs⟩ := hS
  have : s ∈ openNbr G S := by
    rw [heq]
    exact Finset.mem_union_right _ hs
  exact (mem_openNbr_iff.mp this).1 hs

/-! ## Lower-bound reduction -/

omit [Fintype V] in
lemma reachIn_stays_of_no_cross {G : SimpleGraph V} {A P Q : Finset V}
    (hA : A ⊆ P ∪ Q) (_hdisj : Disjoint P Q)
    (hno : ∀ x y : V, G.Adj x y → x ∈ P → y ∈ Q → False)
    {u v : V} (hu : u ∈ P) (h : ReachIn G A u v) : v ∈ P := by
  induction h with
  | refl _ => exact hu
  | @step x y z hx hy hxy hrest ih =>
      have hxP : x ∈ P := hu
      have hyP : y ∈ P := by
        by_cases hyP : y ∈ P
        · exact hyP
        · have hyQ : y ∈ Q := by
            have hmem := hA hy
            rcases Finset.mem_union.mp hmem with h | h
            · exact absurd h hyP
            · exact h
          exact False.elim (hno x y hxy hxP hyQ)
      exact ih hyP

/-- Intersection of two distinct indistinguishable `g`-extra fault sets is a
`g`-extra cut, provided the common fault-free region is nonempty. -/
lemma isGExtraCut_inter_of_indistinguishable {G : SimpleGraph V} {g : ℕ}
    {F₁ F₂ : Finset V} (hF₁ : IsGExtraFaultSet G g F₁)
    (hF₂ : IsGExtraFaultSet G g F₂) (hne : F₁ ≠ F₂)
    (hO : ∃ o : V, o ∉ F₁ ∪ F₂)
    (hind : Indistinguishable G F₁ F₂) :
    IsGExtraCut G g (F₁ ∩ F₂) := by
  classical
  obtain ⟨o, ho⟩ := hO
  have ho₁ : o ∉ F₁ := fun h => ho (Finset.mem_union_left _ h)
  have ho₂ : o ∉ F₂ := fun h => ho (Finset.mem_union_right _ h)
  have hdiff : ∃ d : V, (d ∈ F₁ ∧ d ∉ F₂) ∨ (d ∈ F₂ ∧ d ∉ F₁) := by
    by_contra h
    apply hne
    ext x
    constructor
    · intro hx1
      by_contra hx2
      exact h ⟨x, Or.inl ⟨hx1, hx2⟩⟩
    · intro hx2
      by_contra hx1
      exact h ⟨x, Or.inr ⟨hx2, hx1⟩⟩
  obtain ⟨d, hd⟩ := hdiff
  have hdI : d ∉ F₁ ∩ F₂ := by
    rcases hd with ⟨_, hd2⟩ | ⟨_, hd1⟩
    · intro hmem
      exact hd2 (Finset.mem_inter.mp hmem).2
    · intro hmem
      exact hd1 (Finset.mem_inter.mp hmem).1
  have hoI : o ∉ F₁ ∩ F₂ := by
    intro hmem
    exact ho₁ (Finset.mem_inter.mp hmem).1
  have hreach : ¬ ReachIn G (Finset.univ \ (F₁ ∩ F₂)) o d := by
    intro hr
    let P : Finset V := Finset.univ \ (F₁ ∪ F₂)
    let Q : Finset V := (F₁ \ F₂) ∪ (F₂ \ F₁)
    have hA : Finset.univ \ (F₁ ∩ F₂) ⊆ P ∪ Q := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
      have hx' : x ∉ F₁ ∩ F₂ := hx
      simp only [P, Q, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hx1 : x ∈ F₁
      · have hx2 : x ∉ F₂ := by
          intro hx2
          exact hx' (Finset.mem_inter.mpr ⟨hx1, hx2⟩)
        exact Or.inr (Or.inl ⟨hx1, hx2⟩)
      · by_cases hx2 : x ∈ F₂
        · exact Or.inr (Or.inr ⟨hx2, hx1⟩)
        · exact Or.inl (by
            intro hxU
            rcases hxU with h | h
            · exact hx1 h
            · exact hx2 h)
    have hdisj : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro x hxP hxQ
      simp only [P, Finset.mem_sdiff, Finset.mem_univ, true_and] at hxP
      rcases Finset.mem_union.mp hxQ with hx | hx
      · exact hxP (Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1)
      · exact hxP (Finset.mem_union_right _ (Finset.mem_sdiff.mp hx).1)
    have hnoPQ : ∀ x y : V, G.Adj x y → x ∈ P → y ∈ Q → False := by
      intro x y hxy hxP hyQ
      simp only [P, Finset.mem_sdiff, Finset.mem_univ, true_and] at hxP
      have hxUnion : x ∉ F₁ ∪ F₂ := hxP
      rcases Finset.mem_union.mp hyQ with hy | hy
      · exact no_edge_of_indistinguishable hind hxy hxUnion
          (Or.inl ⟨(Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩)
      · exact no_edge_of_indistinguishable hind hxy hxUnion
          (Or.inr ⟨(Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩)
    have hoP : o ∈ P := by
      simp only [P, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ho
    have hdQ : d ∈ Q := by
      simp only [Q, Finset.mem_union, Finset.mem_sdiff]
      exact hd
    have hstays := reachIn_stays_of_no_cross hA hdisj hnoPQ hoP hr
    exact Finset.disjoint_left.mp hdisj hstays hdQ
  have hcomp : ∀ v : V, v ∉ F₁ ∩ F₂ → g < (componentOf G (F₁ ∩ F₂) v).card := by
    intro v hvI
    by_cases hvF₁ : v ∈ F₁
    · have hvF₂ : v ∉ F₂ := by
        intro hvF₂
        exact hvI (Finset.mem_inter.mpr ⟨hvF₁, hvF₂⟩)
      have hc := hF₂.2 v hvF₂
      have hsub : componentOf G F₂ v ⊆ componentOf G (F₁ ∩ F₂) v :=
        componentOf_subset_of_subset (G := G)
          (Finset.inter_subset_right : F₁ ∩ F₂ ⊆ F₂) hvF₂
      have hcard : (componentOf G F₂ v).card ≤ (componentOf G (F₁ ∩ F₂) v).card :=
        Finset.card_le_card hsub
      omega
    · have hc := hF₁.2 v hvF₁
      have hsub : componentOf G F₁ v ⊆ componentOf G (F₁ ∩ F₂) v :=
        componentOf_subset_of_subset (G := G)
          (Finset.inter_subset_left : F₁ ∩ F₂ ⊆ F₁) hvF₁
      have hcard : (componentOf G F₁ v).card ≤ (componentOf G (F₁ ∩ F₂) v).card :=
        Finset.card_le_card hsub
      omega
  exact ⟨⟨⟨o, hoI⟩, hcomp⟩, o, hoI, d, hdI, hreach⟩

/-- If `d ∈ F₁ \ F₂` for two indistinguishable `g`-extra fault sets, then the
difference `F₁ \ F₂` contains a full component of `G - F₂` and hence has at
least `g+1` vertices. -/
lemma card_sdiff_gt_of_indistinguishable {G : SimpleGraph V} {g : ℕ}
    {F₁ F₂ : Finset V} (hF₂ : IsGExtraFaultSet G g F₂)
    (_hO : ∃ o : V, o ∉ F₁ ∪ F₂)
    (hind : Indistinguishable G F₁ F₂) {d : V} (hd₁ : d ∈ F₁) (hd₂ : d ∉ F₂) :
    g < (F₁ \ F₂).card := by
  classical
  have hcomp := hF₂.2 d hd₂
  have hsub : componentOf G F₂ d ⊆ F₁ \ F₂ := by
    intro w hw
    have hw' := (mem_componentOf_iff hd₂).mp hw
    refine Finset.mem_sdiff.mpr ⟨?_, hw'.1⟩
    by_contra hw₁
    let P : Finset V := Finset.univ \ (F₁ ∪ F₂)
    let Q : Finset V := (F₁ \ F₂) ∪ (F₂ \ F₁)
    have hA : Finset.univ \ F₂ ⊆ P ∪ Q := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
      simp only [P, Q, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hx1 : x ∈ F₁
      · exact Or.inr (Or.inl ⟨hx1, hx⟩)
      · exact Or.inl (by
          intro hxU
          rcases hxU with h | h
          · exact hx1 h
          · exact hx h)
    have hdisjPQ : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro x hxP hxQ
      simp only [P, Finset.mem_sdiff, Finset.mem_univ, true_and] at hxP
      rcases Finset.mem_union.mp hxQ with hx | hx
      · exact hxP (Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1)
      · exact hxP (Finset.mem_union_right _ (Finset.mem_sdiff.mp hx).1)
    have hnoPQ : ∀ x y : V, G.Adj x y → x ∈ P → y ∈ Q → False := by
      intro x y hxy hxP hyQ
      simp only [P, Finset.mem_sdiff, Finset.mem_univ, true_and] at hxP
      have hxUnion : x ∉ F₁ ∪ F₂ := hxP
      rcases Finset.mem_union.mp hyQ with hy | hy
      · exact no_edge_of_indistinguishable hind hxy hxUnion
          (Or.inl ⟨(Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩)
      · exact no_edge_of_indistinguishable hind hxy hxUnion
          (Or.inr ⟨(Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩)
    have hdQ : d ∈ Q := by
      simp only [Q, Finset.mem_union, Finset.mem_sdiff]
      exact Or.inl ⟨hd₁, hd₂⟩
    have hwP : w ∈ P := by
      simp only [P, Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hw₁ h1
      · exact hw'.1 h2
    have hstays := reachIn_stays_of_no_cross hA hdisjPQ hnoPQ hwP (ReachIn.symm hw'.2)
    exact Finset.disjoint_left.mp hdisjPQ hstays hdQ
  have hcard : (componentOf G F₂ d).card ≤ (F₁ \ F₂).card :=
    Finset.card_le_card hsub
  omega

/-! ## Diagnosability and the main reductions -/

/-- `t`-diagnosability for `g`-extra fault sets: every two distinct `g`-extra
fault sets of size at most `t` are distinguishable in the PMC model. -/
def IsTDiagnosable (G : SimpleGraph V) (g t : ℕ) : Prop :=
  ∀ F₁ F₂ : Finset V, F₁ ≠ F₂ →
    IsGExtraFaultSet G g F₁ → IsGExtraFaultSet G g F₂ →
    F₁.card ≤ t → F₂.card ≤ t → Distinguishable G F₁ F₂

/-- `t` is the exact `g`-extra diagnosability: it is diagnosable at `t` but
not at `t+1`. -/
def IsExactGExtraDiagnosability (G : SimpleGraph V) (g t : ℕ) : Prop :=
  IsTDiagnosable G g t ∧ ¬ IsTDiagnosable G g (t + 1)

/-- **Lower bound.** If `|V| > 2 (kappa_g + g)`, then `G` is
`(kappa_g + g)`-diagnosable for `g`-extra fault sets. -/
theorem tDiagnosable_kappa_add_g {G : SimpleGraph V} {g : ℕ}
    (hV : 2 * (kappaG G g + g) < Fintype.card V) :
    IsTDiagnosable G g (kappaG G g + g) := by
  classical
  intro F₁ F₂ hne hF₁ hF₂ hc₁ hc₂ hind
  have hO : ∃ o : V, o ∉ F₁ ∪ F₂ := by
    by_contra hnone
    have hcover : (Finset.univ : Finset V) ⊆ F₁ ∪ F₂ := by
      intro x _
      by_contra hxnot
      exact hnone ⟨x, hxnot⟩
    have hcard_union : (Finset.univ : Finset V).card ≤ (F₁ ∪ F₂).card :=
      Finset.card_le_card hcover
    have hunion_le : (F₁ ∪ F₂).card ≤ F₁.card + F₂.card := Finset.card_union_le F₁ F₂
    rw [Finset.card_univ] at hcard_union
    omega
  have hcut : IsGExtraCut G g (F₁ ∩ F₂) :=
    isGExtraCut_inter_of_indistinguishable hF₁ hF₂ hne hO hind
  have hkappa_le : kappaG G g ≤ (F₁ ∩ F₂).card := kappaG_le hcut
  have hdiff : ∃ d : V, (d ∈ F₁ ∧ d ∉ F₂) ∨ (d ∈ F₂ ∧ d ∉ F₁) := by
    by_contra h
    apply hne
    ext x
    constructor
    · intro hx1
      by_contra hx2
      exact h ⟨x, Or.inl ⟨hx1, hx2⟩⟩
    · intro hx2
      by_contra hx1
      exact h ⟨x, Or.inr ⟨hx2, hx1⟩⟩
  obtain ⟨d, hd⟩ := hdiff
  rcases hd with ⟨hdF₁, hdF₂⟩ | ⟨hdF₂, hdF₁⟩
  · have hD : g < (F₁ \ F₂).card :=
      card_sdiff_gt_of_indistinguishable hF₂ hO hind hdF₁ hdF₂
    have hcard : F₁.card = (F₁ ∩ F₂).card + (F₁ \ F₂).card :=
      (Finset.card_inter_add_card_sdiff F₁ F₂).symm
    omega
  · have hO' : ∃ o : V, o ∉ F₂ ∪ F₁ := by
      obtain ⟨o, ho⟩ := hO
      exact ⟨o, by simpa [Finset.union_comm] using ho⟩
    have hD : g < (F₂ \ F₁).card :=
      card_sdiff_gt_of_indistinguishable hF₁ hO' hind.symm hdF₂ hdF₁
    have hcard : F₂.card = (F₁ ∩ F₂).card + (F₂ \ F₁).card := by
      have h := Finset.card_inter_add_card_sdiff F₂ F₁
      rw [Finset.inter_comm] at h
      exact h.symm
    omega


/-! ## Neighborhood fault sets under the closed-neighborhood hypothesis -/

/-- Hypothesis on `G`: deleting the closed neighborhood of every connected
`(g+1)`-set leaves a connected graph with more than `g` vertices. -/
def ClosedNbrCondition (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ S : Finset V, IsConnectedSet G S → S.card = g + 1 →
    IsConnectedSet G (Finset.univ \ closedNbr G S) ∧
      g < (Finset.univ \ closedNbr G S).card

lemma componentOf_eq_of_connected_complement {G : SimpleGraph V} {F : Finset V}
    {v : V} (hconn : IsConnectedSet G (Finset.univ \ F)) (hv : v ∉ F) :
    componentOf G F v = Finset.univ \ F := by
  ext w
  constructor
  · intro hw
    exact (mem_componentOf_iff hv).mp hw |>.1 |> fun hwF =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwF⟩
  · intro hw
    have hwF : w ∉ F := (Finset.mem_sdiff.mp hw).2
    rw [mem_componentOf_iff hv]
    refine ⟨hwF, ?_⟩
    exact hconn.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
      w hw

/-- Under `ClosedNbrCondition`, `N[S]` is a `g`-extra fault set. -/
lemma isGExtraFaultSet_closedNbr {G : SimpleGraph V} {S : Finset V} {g : ℕ}
    (_hS : IsConnectedSet G S) (_hScard : S.card = g + 1)
    (hclosed : IsConnectedSet G (Finset.univ \ closedNbr G S) ∧
      g < (Finset.univ \ closedNbr G S).card) :
    IsGExtraFaultSet G g (closedNbr G S) := by
  classical
  have hnonempty := hclosed.1.1
  obtain ⟨v, hv⟩ := hnonempty
  have hvF : v ∉ closedNbr G S := (Finset.mem_sdiff.mp hv).2
  refine ⟨⟨v, hvF⟩, ?_⟩
  intro w hw
  have heq := componentOf_eq_of_connected_complement hclosed.1 hw
  rw [heq]
  exact hclosed.2

/-- Under `ClosedNbrCondition`, `N(S)` is a `g`-extra fault set. -/
lemma isGExtraFaultSet_openNbr {G : SimpleGraph V} {S : Finset V} {g : ℕ}
    (hS : IsConnectedSet G S) (hScard : S.card = g + 1)
    (hclosed : IsConnectedSet G (Finset.univ \ closedNbr G S) ∧
      g < (Finset.univ \ closedNbr G S).card) :
    IsGExtraFaultSet G g (openNbr G S) := by
  classical
  let F : Finset V := openNbr G S
  let A : Finset V := Finset.univ \ closedNbr G S
  have hFA_disj : Disjoint F A := by
    rw [Finset.disjoint_left]
    intro x hxF hxA
    have hxclosed : x ∈ closedNbr G S := openNbr_subset_closedNbr hxF
    exact (Finset.mem_sdiff.mp hxA).2 hxclosed
  have hSA_disj : Disjoint S A := by
    rw [Finset.disjoint_left]
    intro x hxS hxA
    have hxclosed : x ∈ closedNbr G S := Finset.mem_union_right _ hxS
    exact (Finset.mem_sdiff.mp hxA).2 hxclosed
  -- `G - N(S)` consists of the two parts `S` and `A`.
  have hcover : Finset.univ \ F ⊆ S ∪ A := by
    intro x hx
    have hxF : x ∉ F := (Finset.mem_sdiff.mp hx).2
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_left _ hxS
    · refine Finset.mem_union_right _ ?_
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      intro hxclosed
      rcases Finset.mem_union.mp hxclosed with hxF' | hxS'
      · exact hxF hxF'
      · exact hxS hxS'
  -- There are no edges between `S` and `A`.
  have hno_SA : ∀ x y : V, G.Adj x y → x ∈ S → y ∈ A → False := by
    intro x y hxy hxS hyA
    have hyF : y ∈ F := by
      rw [mem_openNbr_iff]
      refine ⟨?_, x, hxS, hxy⟩
      exact fun hyS => Finset.disjoint_left.mp hSA_disj hyS hyA
    exact Finset.disjoint_left.mp hFA_disj hyF hyA
  -- Component of a vertex of `S` is exactly `S`.
  have hcompS : ∀ v : V, v ∈ S → componentOf G F v = S := by
    intro v hvS
    ext w
    constructor
    · intro hw
      have hvF : v ∉ F := fun hvF =>
        Finset.disjoint_left.mp disjoint_openNbr_S hvF hvS
      have hw' := (mem_componentOf_iff hvF).mp hw
      have hwS_or : w ∈ S := by
        -- Use the reachability side S; if w were in A, the path would stay in S.
        by_contra hwS
        have hwA : w ∈ A := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
          intro hwclosed
          rcases Finset.mem_union.mp hwclosed with hwF | hwS'
          · exact hw'.1 hwF
          · exact hwS hwS'
        have hstays := reachIn_stays_of_no_cross hcover hSA_disj hno_SA hvS hw'.2
        exact Finset.disjoint_left.mp hSA_disj hstays hwA
      exact hwS_or
    · intro hwS
      have hwF : w ∉ F := fun hwF =>
        Finset.disjoint_left.mp disjoint_openNbr_S hwF hwS
      have hvF : v ∉ F := fun hvF =>
        Finset.disjoint_left.mp disjoint_openNbr_S hvF hvS
      rw [mem_componentOf_iff hvF]
      refine ⟨hwF, ?_⟩
      refine ReachIn.mono ?_ (hS.2 v hvS w hwS)
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxF =>
        Finset.disjoint_left.mp disjoint_openNbr_S hxF hx⟩
  -- Component of a vertex in `A` is exactly `A`.
  have hcompA : ∀ v : V, v ∈ A → componentOf G F v = A := by
    intro v hvA
    have hvclosed : v ∉ closedNbr G S := (Finset.mem_sdiff.mp hvA).2
    have hvF : v ∉ F := fun hvF => hvclosed (openNbr_subset_closedNbr hvF)
    ext w
    constructor
    · intro hw
      have hw' := (mem_componentOf_iff hvF).mp hw
      by_contra hwA
      have hwclosed : w ∈ closedNbr G S := by
        by_contra hwclosed
        exact hwA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwclosed⟩)
      have hwS : w ∈ S := by
        rcases Finset.mem_union.mp hwclosed with hwF | hwS
        · exact absurd hwF hw'.1
        · exact hwS
      exact False.elim (by
        -- Prove `w ∈ A` via a mirrored version using `hno_SA`.
        have hcoverA : Finset.univ \ F ⊆ A ∪ S := by
          rw [Finset.union_comm]
          exact hcover
        have hno_AS : ∀ x y : V, G.Adj x y → x ∈ A → y ∈ S → False := by
          intro x y hxy hxA hyS
          exact hno_SA y x (SimpleGraph.adj_symm G hxy) hyS hxA
        have hdisjAS : Disjoint A S := by
          rw [Finset.disjoint_left]
          intro x hxA hxS
          exact Finset.disjoint_left.mp hSA_disj hxS hxA
        have hstayA := reachIn_stays_of_no_cross hcoverA hdisjAS hno_AS hvA hw'.2
        exact Finset.disjoint_left.mp hdisjAS hstayA hwS)
    · intro hwA
      have hwF : w ∉ F := fun hwF =>
        (Finset.mem_sdiff.mp hwA).2 (openNbr_subset_closedNbr hwF)
      rw [mem_componentOf_iff hvF]
      refine ⟨hwF, ?_⟩
      refine ReachIn.mono ?_ (hclosed.1.2 v hvA w hwA)
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
        fun hxF => (Finset.mem_sdiff.mp hx).2 (openNbr_subset_closedNbr hxF)⟩
  -- Every vertex outside `N(S)` lies in `S` or `A`, and its component is big.
  obtain ⟨s, hs⟩ := hS.1
  refine ⟨⟨s, fun hsF => Finset.disjoint_left.mp disjoint_openNbr_S hsF hs⟩, ?_⟩
  intro v hvF
  by_cases hvS : v ∈ S
  · rw [hcompS v hvS, hScard]
    omega
  · have hvA : v ∈ A := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
      intro hvclosed
      rcases Finset.mem_union.mp hvclosed with hvF' | hvS'
      · exact hvF hvF'
      · exact hvS hvS'
    rw [hcompA v hvA]
    exact hclosed.2

/-- Under `ClosedNbrCondition`, `N(S)` is a `g`-extra vertex cut. -/
lemma isGExtraCut_openNbr {G : SimpleGraph V} {S : Finset V} {g : ℕ}
    (hS : IsConnectedSet G S) (hScard : S.card = g + 1)
    (hclosed : IsConnectedSet G (Finset.univ \ closedNbr G S) ∧
      g < (Finset.univ \ closedNbr G S).card) :
    IsGExtraCut G g (openNbr G S) := by
  classical
  let F : Finset V := openNbr G S
  let A : Finset V := Finset.univ \ closedNbr G S
  have hflat := isGExtraFaultSet_openNbr hS hScard hclosed
  obtain ⟨s, hsS⟩ := hS.1
  have hsF : s ∉ F := fun hsF => Finset.disjoint_left.mp disjoint_openNbr_S hsF hsS
  have hApos : 0 < A.card := by
    have hAcard : g < A.card := by simpa [A] using hclosed.2
    omega
  obtain ⟨a, haA⟩ := Finset.card_pos.mp hApos
  have haF : a ∉ F := fun haF =>
    (Finset.mem_sdiff.mp haA).2 (openNbr_subset_closedNbr haF)
  have hdisjSA : Disjoint S A := by
    rw [Finset.disjoint_left]
    intro x hxS hxA
    exact (Finset.mem_sdiff.mp hxA).2 (Finset.mem_union_right _ hxS)
  have hcover : Finset.univ \ F ⊆ S ∪ A := by
    intro x hx
    have hxF : x ∉ F := (Finset.mem_sdiff.mp hx).2
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_left _ hxS
    · refine Finset.mem_union_right _ ?_
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      intro hxclosed
      rcases Finset.mem_union.mp hxclosed with hxF' | hxS'
      · exact hxF hxF'
      · exact hxS hxS'
  have hnoSA : ∀ x y : V, G.Adj x y → x ∈ S → y ∈ A → False := by
    intro x y hxy hxS hyA
    have hyF : y ∈ F := by
      rw [mem_openNbr_iff]
      refine ⟨?_, x, hxS, hxy⟩
      exact fun hyS => Finset.disjoint_left.mp hdisjSA hyS hyA
    exact (Finset.mem_sdiff.mp hyA).2 (openNbr_subset_closedNbr hyF)
  have hreach : ¬ ReachIn G (Finset.univ \ F) s a := by
    intro hr
    have hstays := reachIn_stays_of_no_cross hcover hdisjSA hnoSA hsS hr
    exact Finset.disjoint_left.mp hdisjSA hstays haA
  exact ⟨hflat, s, hsF, a, haF, hreach⟩

/-- If `kappa_g` is attained by `|N(S)|` for a connected `(g+1)`-set `S` and
the complement of this witness's closed neighborhood is connected and larger
than `g`, then `(kappa_g + g + 1)`-diagnosability fails. -/
theorem not_tDiagnosable_kappa_add_g_succ {G : SimpleGraph V} {g : ℕ}
    (hW : ∃ S : Finset V, IsConnectedSet G S ∧ S.card = g + 1 ∧
      (openNbr G S).card = kappaG G g ∧
      IsConnectedSet G (Finset.univ \ closedNbr G S) ∧
        g < (Finset.univ \ closedNbr G S).card) :
    ¬ IsTDiagnosable G g (kappaG G g + g + 1) := by
  classical
  obtain ⟨S, hS, hScard, hopen, hcl⟩ := hW
  have hF₁ : IsGExtraFaultSet G g (openNbr G S) :=
    isGExtraFaultSet_openNbr hS hScard hcl
  have hF₂ : IsGExtraFaultSet G g (closedNbr G S) :=
    isGExtraFaultSet_closedNbr hS hScard hcl
  have hne : openNbr G S ≠ closedNbr G S := openNbr_ne_closedNbr hS.1
  have hind : Indistinguishable G (openNbr G S) (closedNbr G S) :=
    indistinguishable_neighborhoods hS.1
  have hc₁ : (openNbr G S).card ≤ kappaG G g + g + 1 := by
    rw [hopen]
    omega
  have hc₂ : (closedNbr G S).card ≤ kappaG G g + g + 1 := by
    rw [card_closedNbr, hopen, hScard]
    omega
  intro hdiag
  exact hdiag (openNbr G S) (closedNbr G S) hne hF₁ hF₂ hc₁ hc₂ hind

/-- **PMC `g`-extra conditional diagnosability bridge.** Under
`|V| > 2 (kappa_g + g)` and a connected `(g+1)`-set `S` attaining `kappa_g`
through `|N(S)|`, if the complement of this witness's closed neighborhood is
connected and larger than `g`, the exact PMC `g`-extra conditional
diagnosability is `kappa_g + g`. -/
theorem exact_diagnosability_eq_kappa_add_g {G : SimpleGraph V} {g : ℕ}
    (hV : 2 * (kappaG G g + g) < Fintype.card V)
    (hW : ∃ S : Finset V, IsConnectedSet G S ∧ S.card = g + 1 ∧
      (openNbr G S).card = kappaG G g ∧
      IsConnectedSet G (Finset.univ \ closedNbr G S) ∧
        g < (Finset.univ \ closedNbr G S).card) :
    IsExactGExtraDiagnosability G g (kappaG G g + g) :=
  ⟨tDiagnosable_kappa_add_g hV, not_tDiagnosable_kappa_add_g_succ hW⟩

end Arrangement.Diagnosability

namespace Arrangement.GeneralUpper

open Arrangement Arrangement.StarCut Arrangement.ExtraConnectivity Finset

variable {n k d : ℕ}

/-- The vertices at distance at least two from the Hamming ball are connected. -/
theorem hamming_ball_far_connected (hk : 3 ≤ k) (hn : k + 2 ≤ n)
    (hdk : d ≤ k) (hnk : k + d ≤ n) {r : ℕ} :
    ∀ x ∈ far (hamming_ball_subset r n k d hdk hnk),
      ∀ y ∈ far (hamming_ball_subset r n k d hdk hnk),
        ReachIn (far (hamming_ball_subset r n k d hdk hnk)) x y := by
  classical
  set H := hamming_ball_subset r n k d hdk hnk with hH
  let Far : ArrVertex n k → Prop := fun x =>
    ∀ w ∈ H, 2 ≤ (univ.filter (fun p => w.val p ≠ x.val p)).card
  have hfar_mem : ∀ x, Far x → x ∈ far H := by
    intro x hx
    rw [mem_far]
    constructor
    · intro hxH
      have := hx x hxH
      simp at this
    · intro u hu hadj
      have := hx u hu
      unfold arr_adjacent at hadj
      omega
  have hmem_far : ∀ x ∈ far H, Far x := by
    intro x hx w hw
    rw [mem_far] at hx
    by_contra hlt
    have h01 : (univ.filter (fun p => w.val p ≠ x.val p)).card = 0 ∨
        (univ.filter (fun p => w.val p ≠ x.val p)).card = 1 := by omega
    rcases h01 with h0 | h1
    · have hxw : x = w := by
        apply Subtype.ext
        funext p
        by_contra hne
        have hmem : p ∈ univ.filter (fun p => w.val p ≠ x.val p) := by
          simp [Ne.symm hne]
        have hempty := Finset.card_eq_zero.mp h0
        rw [hempty] at hmem
        simp at hmem
      exact hx.1 (hxw.symm ▸ hw)
    · have hadj : arr_adjacent w x := by
        unfold arr_adjacent
        exact h1
      exact hx.2 w hw hadj
  have hcorefar : ∀ x ∈ core n k d, Far x := by
    intro x hx w hw
    refine (mem_core.mp hx).trans (card_le_card fun p hp => ?_)
    rw [mem_off] at hp
    exact mem_filter.mpr ⟨mem_univ _, fun h => hp (h ▸ ball_inPool hdk hnk hw p)⟩
  have hcore_far : core n k d ⊆ far H := fun x hx => hfar_mem x (hcorefar x hx)
  have hwalk : ∀ x, Far x → ∃ c ∈ core n k d, ReachIn (far H) x c := by
    intro x
    induction hm : 2 - (off d x).card using Nat.strong_induction_on generalizing x with
    | _ m ih =>
      intro hx
      by_cases hc : 2 ≤ (off d x).card
      · exact ⟨x, mem_core.mpr hc, Relation.ReflTransGen.refl⟩
      · obtain ⟨q, hq⟩ : ∃ q, q ∉ off d x := by
          by_contra h
          push Not at h
          rw [eq_univ_iff_forall.mpr h, card_univ, Fintype.card_fin] at hc
          omega
        have hin : InPool d q (x.val q) := by rwa [mem_off, not_not] at hq
        obtain ⟨s, hs, hout⟩ := exists_leave hn x q hin
        have hfar : Far (setPos x q s hs) := by
          intro w hw
          refine (hx w hw).trans (card_le_card fun p hp => ?_)
          have hp' : w.val p ≠ x.val p := (mem_filter.mp hp).2
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          by_cases hpq : p = q
          · subst hpq
            rw [setPos_same]
            exact fun h => hout (h ▸ ball_inPool hdk hnk hw p)
          · rwa [setPos_other x q s hs hpq]
        have hcd : (off d (setPos x q s hs)).card = (off d x).card + 1 := by
          rw [off_setPos_leave x q s hs hout, card_insert_of_notMem hq]
        obtain ⟨c, hcc, hr⟩ := ih _ (by omega) _ rfl hfar
        exact ⟨c, hcc, (ReachIn.single (hfar_mem x hx) (hfar_mem _ hfar)
          (adj_setPos x q s hs)).trans hr⟩
  intro x hx y hy
  obtain ⟨cx, hcx, hrx⟩ := hwalk x (hmem_far x hx)
  obtain ⟨cy, hcy, hry⟩ := hwalk y (hmem_far y hy)
  have hcc : ReachIn (far H) cx cy :=
    ReachIn.mono hcore_far (core_connected hk hn hcx hcy)
  exact hrx.trans (hcc.trans (ReachIn.symm hry))

/-- The same region has more than `r - 1` vertices. -/
theorem hamming_ball_far_card_gt (hk : 2 ≤ k)
    (hdk : d ≤ k) (hnk : k + d ≤ n) {r : ℕ} (hrd : r ≤ 2 ^ d) :
    r - 1 < (far (hamming_ball_subset r n k d hdk hnk)).card := by
  classical
  set H := hamming_ball_subset r n k d hdk hnk with hH
  have hcorefar : ∀ x ∈ core n k d, ∀ w ∈ H,
      2 ≤ (univ.filter (fun p => w.val p ≠ x.val p)).card := by
    intro x hx w hw
    refine (mem_core.mp hx).trans (card_le_card fun p hp => ?_)
    rw [mem_off] at hp
    exact mem_filter.mpr ⟨mem_univ _, fun h => hp (h ▸ ball_inPool hdk hnk hw p)⟩
  have hcore_sub : core n k d ⊆ far H := by
    intro x hx
    rw [mem_far]
    constructor
    · intro hxH
      have := hcorefar x hx x hxH
      simp at this
    · intro w hw hadj
      have := hcorefar x hx w hw
      unfold arr_adjacent at hadj
      omega
  have hle := card_le_card hcore_sub
  have hpow := two_pow_le_core (n := n) (k := k) (d := d) hk hdk hnk
  have hfarpos : 0 < (far H).card :=
    lt_of_lt_of_le (Nat.two_pow_pos d) (hpow.trans hle)
  omega

end Arrangement.GeneralUpper

namespace Arrangement.Diagnosability

open Arrangement Arrangement.StarCut Arrangement.ExtraConnectivity Arrangement.GeneralUpper Finset

lemma openNbr_Ank_eq_boundary {n k : ℕ} (S : Finset (ArrVertex n k)) :
    openNbr (Ank n k) S = boundary S := by
  classical
  ext v
  rw [mem_openNbr_iff]
  simp [boundary, Ank]

lemma closedNbr_Ank_eq {n k : ℕ} (S : Finset (ArrVertex n k)) :
    closedNbr (Ank n k) S = boundary S ∪ S := by
  rw [closedNbr, openNbr_Ank_eq_boundary]

lemma sdiff_closedNbr_Ank_eq_far {n k : ℕ} (S : Finset (ArrVertex n k)) :
    Finset.univ \ closedNbr (Ank n k) S = far S := by
  rw [closedNbr_Ank_eq, far, Finset.union_comm]

lemma diagReach_of_starReach {n k : ℕ} {A : Finset (ArrVertex n k)} {x y : ArrVertex n k}
    (hx : x ∈ A) (h : StarCut.ReachIn A x y) :
    ReachIn (Ank n k) A x y := by
  induction h with
  | refl => exact ReachIn.refl hx
  | tail _ hstep ih =>
      obtain ⟨hb, hc, hadj⟩ := hstep
      exact ReachIn.append_edge ih hadj hc

lemma starReach_of_diagReach {n k : ℕ} {A : Finset (ArrVertex n k)} {x y : ArrVertex n k}
    (h : ReachIn (Ank n k) A x y) : StarCut.ReachIn A x y := by
  induction h with
  | refl hv => exact Relation.ReflTransGen.refl
  | step hu hv hadj _ ih =>
      exact Relation.ReflTransGen.head ⟨hu, hv, hadj⟩ ih

lemma componentOf_Ank_eq_componentIn_of_not_mem {n k : ℕ}
    {F : Finset (ArrVertex n k)} {v : ArrVertex n k} (hv : v ∉ F) :
    componentOf (Ank n k) F v = componentIn (Finset.univ \ F) v := by
  classical
  ext w
  rw [mem_componentOf_iff hv]
  simp only [componentIn, Finset.mem_filter]
  constructor
  · rintro ⟨hwF, hreach⟩
    have hwT : w ∈ Finset.univ \ F := by simp [hwF]
    exact ⟨hwT, starReach_of_diagReach hreach⟩
  · rintro ⟨hwT, hreach⟩
    have hwF : w ∉ F := (Finset.mem_sdiff.mp hwT).2
    refine ⟨hwF, diagReach_of_starReach ?_ hreach⟩
    simp [hv]

lemma isGExtraCut_Ank_iff {n k g : ℕ} (F : Finset (ArrVertex n k)) :
    IsGExtraCut (Ank n k) g F ↔ ExtraConnectivity.IsGExtraCut F g := by
  classical
  constructor
  · intro h
    obtain ⟨hnonempty, hcomp⟩ := h.1
    obtain ⟨u, hu, w, hw, hsep⟩ := h.2
    have huT : u ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
    have hwT : w ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
    refine ⟨⟨u, huT, w, hwT, ?_⟩, ?_⟩
    · intro hs
      exact hsep (diagReach_of_starReach huT hs)
    · intro x hxT
      have hxF : x ∉ F := (Finset.mem_sdiff.mp hxT).2
      have hc := hcomp x hxF
      rw [componentOf_Ank_eq_componentIn_of_not_mem hxF] at hc
      omega
  · intro h
    obtain ⟨u, huT, w, hwT, hsep⟩ := h.1
    have huF : u ∉ F := (Finset.mem_sdiff.mp huT).2
    have hwF : w ∉ F := (Finset.mem_sdiff.mp hwT).2
    refine ⟨⟨⟨u, huF⟩, ?_⟩, u, huF, w, hwF, ?_⟩
    · intro x hxF
      have hxT : x ∈ Finset.univ \ F :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxF⟩
      have hc := h.2 x hxT
      rw [componentOf_Ank_eq_componentIn_of_not_mem hxF]
      omega
    · intro hreach
      exact hsep (starReach_of_diagReach hreach)

/-- Lower bound for the generic `kappaG` from lower bounds on all cuts. -/
lemma le_kappaG {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g m : ℕ}
    (hcut : ∃ F : Finset V, IsGExtraCut G g F)
    (h : ∀ F : Finset V, IsGExtraCut G g F → m ≤ F.card) :
    m ≤ kappaG G g := by
  classical
  have hex : ∃ m' : ℕ, ∃ F : Finset V, IsGExtraCut G g F ∧ F.card = m' := by
    obtain ⟨F, hF⟩ := hcut
    exact ⟨F.card, F, hF, rfl⟩
  unfold kappaG
  split
  · rename_i hex'
    obtain ⟨F, hF, hcard⟩ := Nat.find_spec hex'
    rw [← hcard]
    exact h F hF
  · rename_i hno
    exact absurd hex hno

lemma kappaG_Ank_eq_of_eq_kappa {n k g : ℕ} {F : Finset (ArrVertex n k)}
    (hF : ExtraConnectivity.IsGExtraCut F g)
    (hk : ExtraConnectivity.kappa g n k = (F.card : ℕ∞)) :
    kappaG (Ank n k) g = F.card := by
  classical
  have hgen : IsGExtraCut (Ank n k) g F := (isGExtraCut_Ank_iff F).mpr hF
  refine le_antisymm (kappaG_le hgen) ?_
  refine le_kappaG ⟨F, hgen⟩ ?_
  intro F' hF'
  have harr : ExtraConnectivity.IsGExtraCut F' g := (isGExtraCut_Ank_iff F').mp hF'
  have hle : (F.card : ℕ∞) ≤ (F'.card : ℕ∞) := by
    rw [← hk]
    exact ExtraConnectivity.kappa_le_of_isGExtraCut harr
  exact_mod_cast hle

/-- The Hamming-ball witness satisfies the arrangement closed-neighborhood
condition for `g = r - 1`. -/
theorem hamming_ball_closedNbr_condition {n k d r : ℕ}
    (hk : 3 ≤ k) (hn : k + 2 ≤ n) (hdk : d ≤ k) (hnk : k + d ≤ n)
    (_hr : 1 ≤ r) (hrd : r ≤ 2 ^ d)
    (_hcard : (hamming_ball_subset r n k d hdk hnk).card = r) :
    IsConnectedSet (Ank n k)
        (Finset.univ \ closedNbr (Ank n k) (hamming_ball_subset r n k d hdk hnk)) ∧
      r - 1 < (Finset.univ \ closedNbr (Ank n k)
        (hamming_ball_subset r n k d hdk hnk)).card := by
  classical
  set H := hamming_ball_subset r n k d hdk hnk with hH
  have hfar_conn := Arrangement.GeneralUpper.hamming_ball_far_connected hk hn hdk hnk (r := r)
  have hfar_card := Arrangement.GeneralUpper.hamming_ball_far_card_gt (n := n) (k := k) (d := d)
    (by omega) hdk hnk hrd
  rw [sdiff_closedNbr_Ank_eq_far]
  constructor
  · refine ⟨?_, ?_⟩
    · exact Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le (r - 1)) hfar_card)
    · intro x hx y hy
      exact diagReach_of_starReach hx (hfar_conn x hx y hy)
  · simpa using hfar_card

/-- **Hamming-ball PMC diagnosability.** If the Hamming-ball boundary at
`r = g + 1` realizes `κ_g(A(n,k))` (with `k ≥ 3`, `n ≥ k + 2`), then the
exact PMC `g`-extra conditional diagnosability is `κ_g(A(n,k)) + g`. -/
theorem exact_diagnosability_hamming_ball {n k g : ℕ}
    (hk : 3 ≤ k) (hn : k + 2 ≤ n)
    (hcond : can_embed_hypercube (g + 1) n k)
    (hmin : ExtraConnectivity.kappa g n k =
      (hamming_profile (g + 1) n k : ℕ∞))
    (hV : 2 * (hamming_profile (g + 1) n k + g) < Fintype.card (ArrVertex n k)) :
    IsExactGExtraDiagnosability (Ank n k) g (kappaG (Ank n k) g + g) := by
  classical
  set d := bit_length g with hd
  have hcond' := hcond
  simp only [can_embed_hypercube, Nat.add_sub_cancel] at hcond'
  obtain ⟨hnk, hdk⟩ := hcond'
  have hr : 1 ≤ g + 1 := by omega
  have hrd : g + 1 ≤ 2 ^ d := by
    have hlt := Nat.lt_size_self g
    have hsize : Nat.size g = d := by rw [hd]; rfl
    rw [hsize] at hlt
    omega
  have hcard : (hamming_ball_subset (g + 1) n k d hdk hnk).card = g + 1 := by
    exact hamming_ball_card (R := g + 1) hdk hnk (by simp)
  set H := hamming_ball_subset (g + 1) n k d hdk hnk with hH
  have hcut : ExtraConnectivity.IsGExtraCut (boundary H) g :=
    Arrangement.GeneralUpper.ball_boundary_isGExtraCut hk hn hdk hnk hr hrd hcard
  have hext := hamming_ball_eval (R := g + 1) hdk hnk (by simp)
    (Arrangement.hb_cross_collisions_closed (g + 1) hr d rfl hdk hnk)
  have hboundary_card : (boundary H).card = hamming_profile (g + 1) n k := by
    rw [card_boundary]
    unfold hamming_profile
    exact hext
  have hkappa_eq : ExtraConnectivity.kappa g n k = ((boundary H).card : ℕ∞) := by
    rw [hmin, hboundary_card]
  have hKG : kappaG (Ank n k) g = (boundary H).card :=
    kappaG_Ank_eq_of_eq_kappa hcut hkappa_eq
  have hopen : (openNbr (Ank n k) H).card = kappaG (Ank n k) g := by
    rw [openNbr_Ank_eq_boundary, hKG, hboundary_card]
  have hcl := hamming_ball_closedNbr_condition hk hn hdk hnk hr hrd hcard
  have hV' : 2 * (kappaG (Ank n k) g + g) < Fintype.card (ArrVertex n k) := by
    rw [hKG, hboundary_card]
    exact hV
  have hclg : IsConnectedSet (Ank n k)
        (Finset.univ \ closedNbr (Ank n k) H) ∧
      g < (Finset.univ \ closedNbr (Ank n k) H).card := by
    simpa using hcl
  refine exact_diagnosability_eq_kappa_add_g hV' ?_
  have hconnSet : IsConnectedSet (Ank n k) H := by
    have hconn := hamming_ball_connected (R := g + 1) hdk hnk (by omega) hrd
    refine ⟨Finset.card_pos.mp (by omega), ?_⟩
    intro x hx y hy
    exact diagReach_of_starReach hx (hconn x hx y hy)
  exact ⟨H, hconnSet, hcard, hopen, hclg⟩

/-- **Partial-star PMC diagnosability.** Any connected partial star `S` of
size `g + 1` whose open neighborhood attains `kappa_g(A(n,k))` gives the exact
PMC `g`-extra conditional diagnosability `kappa_g(A(n,k)) + g`. -/
theorem exact_diagnosability_partialStar {n k g : ℕ} (hk : 3 ≤ k) (hkn : k < n)
    {v : ArrVertex n k} {S : Finset (ArrVertex n k)}
    (hS : PartialStar v S) (hScard : S.card = g + 1)
    (hopen : (openNbr (Ank n k) S).card = kappaG (Ank n k) g)
    (hV : 2 * (kappaG (Ank n k) g + g) < Fintype.card (ArrVertex n k)) :
    IsExactGExtraDiagnosability (Ank n k) g (kappaG (Ank n k) g + g) := by
  classical
  obtain ⟨hSconn, hfarconn, hno, hdisj, hunion, hSne, hcardle⟩ :=
    Arrangement.StarCut.star_cut_two_components hk hkn hS
  have hSgen : IsConnectedSet (Ank n k) S := by
    refine ⟨hSne, ?_⟩
    intro x hx y hy
    exact diagReach_of_starReach hx (hSconn x hx y hy)
  have hcl : IsConnectedSet (Ank n k)
        (Finset.univ \ closedNbr (Ank n k) S) ∧
      g < (Finset.univ \ closedNbr (Ank n k) S).card := by
    rw [sdiff_closedNbr_Ank_eq_far]
    constructor
    · refine ⟨?_, ?_⟩
      · exact Finset.card_pos.mp
          (lt_of_lt_of_le (Finset.card_pos.mpr hSne) hcardle)
      · intro x hx y hy
        exact diagReach_of_starReach hx (hfarconn x hx y hy)
    · omega
  exact exact_diagnosability_eq_kappa_add_g hV
    ⟨S, hSgen, hScard, hopen, hcl⟩

end Arrangement.Diagnosability
