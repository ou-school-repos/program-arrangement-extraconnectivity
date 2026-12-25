import Arrangement.FreshSymbolCut
import Arrangement.FractureGap
import Arrangement.ProfileBridge

/-!
# Extra-connectivity upper bound from `d`-boxes (all `k ≥ 2`)

A `d`-box `B` of size `2^d` is graph-connected, uses at most `k + d` symbols, and has
boundary size `2^d·k·(n−k) − (n−k+1)·E(2^d)`.  By `boundary_isGExtraCut_of_connected`,
for `n ≥ 2k + d + 2^d` its boundary is a `(2^d − 1)`-extra cut, so
`κ_{2^d−1}(A(n,k)) ≤ 2^d·k·(n−k) − (n−k+1)·E(2^d)`.
-/

namespace Arrangement

open Arrangement.StarCut Arrangement.ExtraConnectivity Finset

variable {n k : ℕ}

/-- A box of size `2^d` is graph-connected. -/
theorem box_connected {d : ℕ} {S : Finset (ArrVertex n k)} {J : Finset (Fin k)}
    {P : Fin k → Finset (Fin n)} (hJ : J.card = d) (h2 : ∀ p ∈ J, (P p).card = 2)
    (h1 : ∀ p ∉ J, (P p).card = 1) (hmem : ∀ v : ArrVertex n k, v ∈ S ↔ ∀ p, v.1 p ∈ P p)
    (hS : S.card = 2 ^ d) : ∀ x ∈ S, ∀ y ∈ S, ReachIn S x y := by
  classical
  have hinj := box_combos_injective hJ h2 h1 hmem hS
  intro x hx y hy
  induction hc : (Finset.univ.filter (fun p : Fin k => x.1 p ≠ y.1 p)).card using
    Nat.strong_induction_on generalizing x with
  | _ c ih =>
    by_cases h0 : c = 0
    · have : x = y := by
        apply Subtype.ext; funext p
        by_contra hp
        have : p ∈ Finset.univ.filter (fun p : Fin k => x.1 p ≠ y.1 p) := by simpa using hp
        have := Finset.card_pos.mpr ⟨p, this⟩
        omega
      subst this; exact Relation.ReflTransGen.refl
    · obtain ⟨p, hp⟩ : (Finset.univ.filter (fun p : Fin k => x.1 p ≠ y.1 p)).Nonempty :=
        Finset.card_pos.mp (by omega)
      have hpne : x.1 p ≠ y.1 p := by simpa using hp
      set f : Fin k → Fin n := Function.update x.1 p (y.1 p) with hf
      have hfP : ∀ q, f q ∈ P q := by
        intro q
        by_cases hq : q = p
        · subst hq; simpa [hf] using (hmem y).mp hy q
        · simpa [hf, Function.update_of_ne hq] using (hmem x).mp hx q
      let x' : ArrVertex n k := ⟨f, hinj f hfP⟩
      have hx'S : x' ∈ S := (hmem x').mpr hfP
      have hadj : arr_adjacent x x' := by
        unfold arr_adjacent
        have : (Finset.univ.filter (fun r : Fin k => x.val r ≠ x'.val r)) = {p} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hr; by_contra hrp
            exact hr (by simp [x', hf, Function.update_of_ne hrp])
          · rintro rfl; simpa [x', hf] using hpne
        rw [this]; simp
      have hlt : (Finset.univ.filter (fun r : Fin k => x'.1 r ≠ y.1 r)).card < c := by
        rw [← hc]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨p, hp, ?_⟩
          simp [x', hf]
        · intro r hr
          have hr' : x'.1 r ≠ y.1 r := by simpa using hr
          by_cases hrp : r = p
          · subst hrp; simpa using hpne
          · have : x.1 r ≠ y.1 r := by simpa [x', hf, Function.update_of_ne hrp] using hr'
            simpa using this
      exact (ReachIn.single hx hx'S hadj).trans (ih _ hlt x' hx'S rfl)

/-- A box uses at most `k + d` symbols. -/
theorem box_usedSyms_card {d : ℕ} {S : Finset (ArrVertex n k)} {J : Finset (Fin k)}
    {P : Fin k → Finset (Fin n)} (hJ : J.card = d) (h2 : ∀ p ∈ J, (P p).card = 2)
    (h1 : ∀ p ∉ J, (P p).card = 1) (hmem : ∀ v : ArrVertex n k, v ∈ S ↔ ∀ p, v.1 p ∈ P p) :
    (usedSyms S).card ≤ k + d := by
  classical
  have hsub : usedSyms S ⊆ Finset.univ.biUnion P := by
    intro s hs
    obtain ⟨v, hv, hs'⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hs'
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, (hmem v).mp hv p⟩
  have h3 : (Finset.univ.biUnion P).card ≤ ∑ p, (P p).card := Finset.card_biUnion_le
  have h4 : ∑ p, (P p).card = ∑ p ∈ J, (P p).card + ∑ p ∈ Jᶜ, (P p).card :=
    (Finset.sum_add_sum_compl J _).symm
  have h5 : ∑ p ∈ J, (P p).card = 2 * d := by
    rw [Finset.sum_congr rfl h2]; simp [hJ, mul_comm]
  have h6 : ∑ p ∈ Jᶜ, (P p).card = k - d := by
    rw [Finset.sum_congr rfl (fun p hp => h1 p (Finset.mem_compl.mp hp))]
    simp [Finset.card_compl, hJ]
  have hdk : d ≤ k := hJ ▸ (Finset.card_le_univ J).trans (by simp)
  have := Finset.card_le_card hsub
  omega

/-- Boundary size of a box via the score identity. -/
theorem box_external_neighbors {d : ℕ} {B : Finset (ArrVertex n k)}
    (hB : Claims.PaperLevel.IsBox d B) (hcard : B.card = 2 ^ d) (hnk : k ≤ n) :
    external_neighbors B + (n - k + 1) * E_seq (2 ^ d) = 2 ^ d * k * (n - k) := by
  have hid := score_identity B hcard hnk
  have hX0 := Claims.Conditional.IsBox.cross_collisions_eq_zero hB
  have hdef := box_defect B hcard hB
  unfold Claims.PaperLevel.defect at hdef
  rw [hcard] at hdef
  rw [hdef, hX0] at hid
  omega

/-- **Extra-connectivity upper bound from a box.** -/
theorem kappa_le_box (hk : 2 ≤ k) {d : ℕ} {B : Finset (ArrVertex n k)}
    (hB : Claims.PaperLevel.IsBox d B) (hcard : B.card = 2 ^ d) (hn : 2 * k + d + 2 ^ d ≤ n) :
    kappa (2 ^ d - 1) n k ≤ (external_neighbors B : ℕ∞) := by
  obtain ⟨J, P, hJ, h2, h1, hmem⟩ := hB
  have hconn := box_connected hJ h2 h1 hmem hcard
  have hU := box_usedSyms_card hJ h2 h1 hmem
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hcut := boundary_isGExtraCut_of_connected (g := 2 ^ d - 1) hk hconn
    (by omega) (by omega)
  have := kappa_le_of_isGExtraCut hcut
  rwa [card_boundary] at this

end Arrangement
