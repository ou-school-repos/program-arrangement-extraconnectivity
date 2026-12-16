import Arrangement.HullK2All
import Arrangement.ExtraConnectivity

/-!
# `g`-extra connectivity of `A(n,2)`: the lower bound

Two non-adjacent disjoint vertex sets of `A(n,2)` have disjoint projections in
each coordinate, so their projection totals add to at most `2n`; the one with
total `≤ n` has at most `G(n) = ⌊n²/4⌋` vertices.  Hence every `g`-extra cut
contains the boundary of a component of size in `[g+1, G(n)]`, and
`κ_g(A(n,2)) ≥ min_{g+1 ≤ r ≤ G(n)} Φ_{n,2}(r)`.
-/

namespace Arrangement.ExtraConnectivity

open Arrangement Arrangement.StarCut Finset

/-- Non-adjacent disjoint sets have disjoint projections in both coordinates. -/
lemma k2_disjoint_projections {n : ℕ} (C D : Finset (ArrVertex n 2))
    (hCD : Disjoint C D) (hna : ∀ c ∈ C, ∀ d ∈ D, ¬ arr_adjacent c d) :
    Disjoint (C.image (fun v => v.1 (0 : Fin 2))) (D.image (fun v => v.1 (0 : Fin 2))) ∧
    Disjoint (C.image (fun v => v.1 (1 : Fin 2))) (D.image (fun v => v.1 (1 : Fin 2))) := by
  classical
  have key : ∀ c ∈ C, ∀ d ∈ D, ∀ p q : Fin 2, p ≠ q → c.1 p = d.1 p → c.1 q ≠ d.1 q →
      False := by
    intro c hc d hd p q hpq hp hq
    apply hna c hc d hd
    unfold arr_adjacent
    have : (Finset.univ.filter (fun r : Fin 2 => c.val r ≠ d.val r)) = {q} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hr
        by_contra hrq
        apply hr
        have : r = p := by omega
        rw [this]; exact hp
      · intro hr; rw [hr]; exact hq
    rw [this]; simp
  have ne : ∀ c ∈ C, ∀ d ∈ D, ∀ p q : Fin 2, p ≠ q → c.1 p = d.1 p → c.1 q ≠ d.1 q := by
    intro c hc d hd p q hpq hp hq
    apply Finset.disjoint_left.mp hCD hc
    have : c = d := by
      apply Subtype.ext
      funext r
      by_cases hr : r = p
      · rw [hr]; exact hp
      · have : r = q := by omega
        rw [this]; exact hq
    rw [this]; exact hd
  constructor
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨d, hd, hcd⟩ := Finset.mem_image.1 hx'
    exact key c hc d hd 0 1 (by decide) hcd.symm (ne c hc d hd 0 1 (by decide) hcd.symm)
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨d, hd, hcd⟩ := Finset.mem_image.1 hx'
    exact key c hc d hd 1 0 (by decide) hcd.symm (ne c hc d hd 1 0 (by decide) hcd.symm)

/-- A set whose projection total is at most `n` has at most `G n` vertices. -/
lemma k2_card_le_G_of_total {n : ℕ} (W : Finset (ArrVertex n 2))
    (h : (W.image (fun v => v.1 (0 : Fin 2))).card +
      (W.image (fun v => v.1 (1 : Fin 2))).card ≤ n) : W.card ≤ G n := by
  obtain ⟨_, h2, h3⟩ := k2_set_bounds W rfl
  have h4 := Hn_le_G n ((W.image (fun v => v.1 (0 : Fin 2))).card +
      (W.image (fun v => v.1 (1 : Fin 2))).card)
  have h5 := G_mono _ n h
  omega

/-- Every `g`-extra cut of `A(n,2)` contains the boundary of a component with
`g+1 ≤ |C| ≤ ⌊n²/4⌋`. -/
theorem gExtraCut_k2_small_component {n g : ℕ} {F : Finset (ArrVertex n 2)}
    (hcut : IsGExtraCut F g) :
    ∃ C : Finset (ArrVertex n 2), g + 1 ≤ C.card ∧ C.card ≤ G n ∧ boundary C ⊆ F := by
  classical
  obtain ⟨x, hx, y, hy, hsep⟩ := hcut.1
  let T := Finset.univ \ F
  let Cx := componentIn T x
  let Cy := componentIn T y
  have hxT : x ∈ T := hx
  have hyT : y ∈ T := hy
  have hCx : g + 1 ≤ Cx.card := hcut.2 x hx
  have hCy : g + 1 ≤ Cy.card := hcut.2 y hy
  have hdisj : Disjoint Cx Cy := by
    rw [Finset.disjoint_left]
    intro z hzCx hzCy
    have hxz : ReachIn T x z := (Finset.mem_filter.mp hzCx).2
    have hyz : ReachIn T y z := (Finset.mem_filter.mp hzCy).2
    exact hsep (hxz.trans (ReachIn.symm hyz))
  have hna : ∀ c ∈ Cx, ∀ d ∈ Cy, ¬ arr_adjacent c d := by
    intro c hc d hd hadj
    have hcT : c ∈ T := (Finset.mem_filter.mp hc).1
    have hdT : d ∈ T := (Finset.mem_filter.mp hd).1
    have hxc : ReachIn T x c := (Finset.mem_filter.mp hc).2
    have hyd : ReachIn T y d := (Finset.mem_filter.mp hd).2
    have hxd : ReachIn T x d := hxc.trans (ReachIn.single hcT hdT hadj)
    exact hsep (hxd.trans (ReachIn.symm hyd))
  obtain ⟨hd0, hd1⟩ := k2_disjoint_projections Cx Cy hdisj hna
  have hs0 := Finset.card_union_of_disjoint hd0
  have hs1 := Finset.card_union_of_disjoint hd1
  have hu0 : ((Cx.image (fun v => v.1 (0 : Fin 2))) ∪ (Cy.image (fun v => v.1 (0 : Fin 2)))).card
      ≤ n := by
    have := Finset.card_le_univ
      ((Cx.image (fun v => v.1 (0 : Fin 2))) ∪ (Cy.image (fun v => v.1 (0 : Fin 2))))
    simpa using this
  have hu1 : ((Cx.image (fun v => v.1 (1 : Fin 2))) ∪ (Cy.image (fun v => v.1 (1 : Fin 2)))).card
      ≤ n := by
    have := Finset.card_le_univ
      ((Cx.image (fun v => v.1 (1 : Fin 2))) ∪ (Cy.image (fun v => v.1 (1 : Fin 2))))
    simpa using this
  by_cases hsm : (Cx.image (fun v => v.1 (0 : Fin 2))).card +
      (Cx.image (fun v => v.1 (1 : Fin 2))).card ≤ n
  · exact ⟨Cx, hCx, k2_card_le_G_of_total Cx hsm, boundary_component_subset_cut F hxT⟩
  · refine ⟨Cy, hCy, k2_card_le_G_of_total Cy (by omega),
      boundary_component_subset_cut F hyT⟩

/-- **Lower bound for `κ_g(A(n,2))`.** -/
theorem kappa_two_ge {n g LB : ℕ}
    (hprof : ∀ r : ℕ, g + 1 ≤ r → r ≤ G n → LB ≤ boundary_profile r n 2) :
    (LB : ℕ∞) ≤ kappa g n 2 := by
  unfold kappa
  apply le_iInf
  intro F
  apply le_iInf
  intro hcut
  obtain ⟨C, h1, h2, h3⟩ := gExtraCut_k2_small_component hcut
  have : LB ≤ F.card :=
    (hprof C.card h1 h2).trans (by
      calc boundary_profile C.card n 2 ≤ external_neighbors C := boundary_profile_le C rfl
        _ = (boundary C).card := (card_boundary C).symm
        _ ≤ F.card := Finset.card_le_card h3)
  exact_mod_cast this


/-- Boundary size of the balanced `s`-pool rectangle in `A(n,2)`. -/
def rectBoundary (n s : ℕ) : ℕ := (n - 1) * s - 2 * G s

/-- Every admissible volume has profile at least `rectBoundary` at its own `s*`,
and that `s*` lies in `[s*(g+1), n]`. -/
lemma profile_ge_rect {n g r : ℕ} (hn : 2 ≤ n) (hg : g + 1 ≤ r) (hrG : r ≤ G n) :
    sStar (g + 1) ≤ sStar r ∧ sStar r ≤ n ∧
      rectBoundary n (sStar r) ≤ boundary_profile r n 2 := by
  have hr : 1 ≤ r := by omega
  have h1 : sStar (g + 1) ≤ sStar r := by
    apply sStar_min
    have := sStar_spec r
    omega
  have h2 : sStar r ≤ n := by
    apply sStar_min
    unfold G at hrG
    have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).1 hrG
    omega
  refine ⟨h1, h2, ?_⟩
  have h := boundary_profile_two_small hn hrG
  have h3 := R_le_G_sStar r
  unfold rectBoundary
  omega

/-- `κ_g(A(n,2)) ≥ min_{s*(g+1) ≤ s ≤ n} h_n(s)`. -/
theorem kappa_two_ge_rect {n g : ℕ} (hn : 2 ≤ n) (hgn : g + 1 ≤ G n) :
    ∃ s0 ∈ Finset.Icc (sStar (g + 1)) n,
      (∀ s ∈ Finset.Icc (sStar (g + 1)) n, rectBoundary n s0 ≤ rectBoundary n s) ∧
      ((rectBoundary n s0 : ℕ) : ℕ∞) ≤ kappa g n 2 := by
  have hne : (Finset.Icc (sStar (g + 1)) n).Nonempty := by
    refine ⟨n, Finset.mem_Icc.2 ⟨?_, le_refl _⟩⟩
    apply sStar_min
    unfold G at hgn
    have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).1 hgn
    omega
  obtain ⟨s0, hs0, hmin⟩ := Finset.exists_min_image _ (rectBoundary n) hne
  refine ⟨s0, hs0, hmin, ?_⟩
  apply kappa_two_ge
  intro r h1 h2
  obtain ⟨a, b, c⟩ := profile_ge_rect hn h1 h2
  exact (hmin _ (Finset.mem_Icc.2 ⟨a, b⟩)).trans c

end Arrangement.ExtraConnectivity
