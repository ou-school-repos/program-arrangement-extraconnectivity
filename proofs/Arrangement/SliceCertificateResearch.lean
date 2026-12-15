import Arrangement.Capstone
import Arrangement.SliceIdentityResearch
import Mathlib.Tactic

/-!
# Certificate interfaces for the slice-bound route

This module defines the graph-level interfaces for a rooted local certificate
and a final state certificate, and proves the assembly theorem: a lower
certificate and a matching explicit witness determine `boundary_profile`.
-/

namespace Arrangement
open Finset

noncomputable section
open Classical

variable {n k : ℕ}

/-- Number of neighbours of `v` inside `Q`. -/
def internalDegree (Q : Finset (ArrVertex n k)) (v : ArrVertex n k) : ℕ :=
  (Q.filter (fun w => arr_adjacent v w)).card

/-- `d` is the maximum internal degree of a nonempty set `Q`. -/
def IsMaxInternalDegree (Q : Finset (ArrVertex n k)) (d : ℕ) : Prop :=
  (∃ v ∈ Q, internalDegree Q v = d) ∧
    ∀ v ∈ Q, internalDegree Q v ≤ d

/-- A rooted local certificate at level `A(n,k)`: a function of slice size and
maximum internal degree that is a valid lower bound on the external boundary. -/
structure LocalCert (n k : ℕ) where
  rootedBound : ℕ → ℕ → ℕ
  sound : ∀ (Q : Finset (ArrVertex n k)) (d : ℕ),
    IsMaxInternalDegree Q d → rootedBound Q.card d ≤ external_neighbors Q

lemma localCert_bound {C : LocalCert n k} {Q : Finset (ArrVertex n k)} {d : ℕ}
    (hd : IsMaxInternalDegree Q d) :
    C.rootedBound Q.card d ≤ external_neighbors Q :=
  C.sound Q d hd

/-- A final state certificate separating the finite arithmetic lower bound from
the graph-theoretic soundness inequality. -/
structure StateCert (n k R T : ℕ) where
  stateBound : Finset (ArrVertex n k) → ℕ
  arithmetic : ∀ S : Finset (ArrVertex n k), S.card = R → T ≤ stateBound S
  sound : ∀ S : Finset (ArrVertex n k), S.card = R →
    stateBound S ≤ external_neighbors S

lemma stateCert_lower {R T : ℕ} (C : StateCert n k R T) (S : Finset (ArrVertex n k))
    (hS : S.card = R) : T ≤ external_neighbors S := by
  exact (C.arithmetic S hS).trans (C.sound S hS)

/-- An explicit witness attaining the upper-bound value. -/
structure WitnessCert (n k R T : ℕ) where
  witness : Finset (ArrVertex n k)
  card_witness : witness.card = R
  boundary_witness : external_neighbors witness = T

/-- Assembly theorem: a state lower certificate plus a matching witness proves
the exact fixed-volume profile value. -/
theorem boundary_profile_eq_of_certs {R T : ℕ}
    (C : StateCert n k R T) (W : WitnessCert n k R T) :
    boundary_profile R n k = T := by
  have hle : boundary_profile R n k ≤ T := by
    rw [← W.boundary_witness]
    exact boundary_profile_le W.witness W.card_witness
  have hge : T ≤ boundary_profile R n k := by
    obtain ⟨S, hS, heq⟩ := boundary_profile_attained
      ⟨W.witness, W.card_witness⟩
    rw [← heq]
    exact stateCert_lower C S hS
  omega

end

end Arrangement
