import Arrangement.ArrangementExtraconnectivity

/-!
# Fracture definitions below `Claims`

The paper-level fracture predicates and the conditional `IsBox` collision lemma
live here so the geometric proof (`FractureGap`) and `Claims` can both import
them without an import cycle.
-/

namespace Arrangement

open Finset

/-- A combinatorial product box: a subset determined coordinatewise by allowed
symbol sets `P p` (without requiring the pools to have size `1` or `2`). -/
def IsProductBox {n k : ℕ} (B : Finset (ArrVertex n k)) : Prop :=
  ∃ P : Fin k → Finset (Fin n),
    ∀ v : ArrVertex n k, v ∈ B ↔ ∀ p, v.1 p ∈ P p

/-- Every combinatorial product box has zero cross-collisions. The coordinate
boundaries are pairwise disjoint: a vertex reached from the box by changing
coordinate `p` agrees with a member off `p`, and, if also reached by changing
`q ≠ p`, agrees with another member at `p`; then every coordinate lies in its
allowed pool, so it is in the box. -/
theorem IsProductBox.cross_collisions_eq_zero {n k : ℕ}
    {B : Finset (ArrVertex n k)} (hB : IsProductBox B) :
    cross_collisions B = 0 := by
  obtain ⟨P, hmem⟩ := hB
  exact cross_collisions_eq_zero_of_forall_mem_iff hmem

end Arrangement

namespace Arrangement.Claims

open Finset

namespace PaperLevel

/-- Defect `D(S) = |S|·k − Σ_p |π_p(S)|`. -/
def defect {n k : ℕ} (S : Finset (ArrVertex n k)) : ℕ :=
  S.card * k - sum_unique_roots S

/-- A `d`-box: choose `d` coordinates with two allowed symbols each, fix the
rest to one symbol, and take every injective combination. -/
def IsBox {n k : ℕ} (d : ℕ) (S : Finset (ArrVertex n k)) : Prop :=
  ∃ (J : Finset (Fin k)) (P : Fin k → Finset (Fin n)),
    J.card = d ∧ (∀ p, p ∈ J → (P p).card = 2) ∧
    (∀ p, p ∉ J → (P p).card = 1) ∧
    ∀ v : ArrVertex n k, v ∈ S ↔ ∀ p, v.1 p ∈ P p

/-- **Power-of-two fracture gap and equality** (paper Thm `fracture`).
A `2^d`-set has maximum defect `E(2^d)` iff it is a `d`-box; otherwise its
defect is at most `E(2^d) − (d−1)`, so the band below the maximum is empty. -/
def PowerOfTwoFractureGap : Prop :=
  ∀ (n k d : ℕ) (S : Finset (ArrVertex n k)), S.card = 2 ^ d →
    (defect S = E_seq (2 ^ d) ↔ IsBox d S) ∧
    (¬ IsBox d S → defect S + (d - 1) ≤ E_seq (2 ^ d))

/-- **Power-of-two partition gap** (paper Lem `fracture-arith`), additive form:
every partition of `2^d` into ≥ 2 parts other than `(h,h)`, `h = 2^(d-1)`,
loses at least `d − 1` against `E(2^d)`. -/
def PartitionGapArithmetic : Prop :=
  ∀ (d : ℕ) (l : List ℕ), 1 ≤ d → (∀ a ∈ l, 0 < a) → 2 ≤ l.length →
    l.sum = 2 ^ d → l ≠ [2 ^ (d - 1), 2 ^ (d - 1)] →
    (l.map E_seq).sum + 2 ^ d + (d - 1) ≤ E_seq (2 ^ d) + l.foldr max 0

/-- **Secondary fracture gap** (paper Conj `secondary-gap`). **Open.** -/
def SecondaryFractureGap : Prop :=
  ∀ (n k d : ℕ) (S : Finset (ArrVertex n k)), 3 ≤ d → S.card = 2 ^ d - 1 →
    E_seq (2 ^ d - 2) + 2 ≤ defect S →
    ∃ B : Finset (ArrVertex n k), IsBox d B ∧ ∃ v ∈ B, S = B.erase v

end PaperLevel

namespace Conditional

open PaperLevel

/-- **A `d`-box has zero cross-collisions**, being a product box. -/
theorem IsBox.cross_collisions_eq_zero {n k d : ℕ} {B : Finset (ArrVertex n k)}
    (h : IsBox d B) : cross_collisions B = 0 := by
  obtain ⟨_, P, -, -, -, hmem⟩ := h
  exact IsProductBox.cross_collisions_eq_zero ⟨P, hmem⟩

end Conditional

end Arrangement.Claims

namespace Arrangement

/-- The defect of the empty set is `0`. -/
lemma defect_empty {n m : ℕ} :
    Claims.PaperLevel.defect (∅ : Finset (ArrVertex n m)) = 0 := by
  simp [Claims.PaperLevel.defect]

end Arrangement
