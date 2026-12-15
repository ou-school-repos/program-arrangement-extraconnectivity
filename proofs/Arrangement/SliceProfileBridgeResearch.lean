import Arrangement.A83ProfileResearch
import Arrangement.SliceEnvelopeResearch

/-!
# Graph-level slice-profile bridge

This module connects the partition-free `plainBound 8 3 ... ≥ 157` theorem to
actual sets in `A(9,4)` via `plainBound_le_external_neighbors`.

The bridge is stated under the slice-size cap `a_s ≤ 22` (the `P` cap is
automatic because every slice is contained in the projection pool).  It is a
graph-level boundary lower bound for states satisfying that cap, not yet an
unrestricted `A(9,4)` profile bound.
-/

namespace Arrangement
open Finset

/-- Pointwise `A(8,3)` child-profile envelope for `phi83better` on sizes
`1..22`.  This is a short finite evaluation of the existing profile function;
all profile-soundness work is in `phi83better_sound`. -/
lemma phi83better_two_piece_envelope :
    (15 ≤ phi83better 1) ∧ (24 ≤ phi83better 2) ∧
      (∀ q, 3 ≤ q → q ≤ 22 → 2 * q + 26 ≤ phi83better q) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · intro q h3 h22
    interval_cases q <;> decide

/-- Graph-level `A(9,4)` external-boundary lower bound for a set of size at
least `27` whose nine slices all have size at most `22`. -/
theorem A94_external_neighbors_ge_157_of_slice_cap
    (S : Finset (ArrVertex 9 4))
    (hcard27 : 27 ≤ S.card)
    (hcap22 : ∀ s : Fin 9, (sliceAt S s).card ≤ 22) :
    157 ≤ external_neighbors S := by
  let R := S.card
  let P := (projectionPool S).card
  let a : Fin 9 → ℕ := fun s => (sliceAt S s).card
  have hRsum : R = ∑ s, a s := by
    dsimp only [R, a]
    exact (sum_sliceAt_card S).symm
  have hPcap : ∀ s : Fin 9, a s ≤ P := by
    intro s
    dsimp only [a, P]
    exact Finset.card_le_card (sliceAt_subset_pool S s)
  have henv := phi83better_two_piece_envelope
  have hge := plainBound_8_3_ge_157 R P a phi83better hRsum hcard27 hcap22
    hPcap henv.1 henv.2.1 henv.2.2
  have hplain := plainBound_le_external_neighbors (N := 8) (K := 3)
    (R := R) (P := P) S rfl rfl phi83better phi83better_sound
  have hplainZ : (plainBound 8 3 R P a phi83better : ℤ) ≤
      (external_neighbors S : ℤ) := by
    exact_mod_cast hplain
  exact_mod_cast le_trans hge hplainZ

/-- Pool-size corollary: if the projection pool has at most `22` words, the
slice cap is automatic because every slice is contained in the pool. -/
theorem A94_external_neighbors_ge_157_of_pool_cap
    (S : Finset (ArrVertex 9 4))
    (hcard27 : 27 ≤ S.card)
    (hP22 : (projectionPool S).card ≤ 22) :
    157 ≤ external_neighbors S := by
  apply A94_external_neighbors_ge_157_of_slice_cap S hcard27
  intro s
  exact (Finset.card_le_card (sliceAt_subset_pool S s)).trans hP22

/-- Conditional profile form: if every `R`-set in `A(9,4)` obeys the slice cap
(and such an `R`-set exists), then the `A(9,4)` boundary profile is at least
`157`.

**Caution: the hypothesis is unsatisfiable for `R ≥ 27`.** For
`27 ≤ R ≤ 336` an `R`-set whose members all end in one symbol has a slice of
size `R > 22`; for `R > 198` nine slices of size `≤ 22` cannot hold `R`
vertices.  Use `boundary_profile_9_4_ge_157_of_minimizer_slice_cap` below, which
asks for the cap only on boundary minimizers. -/
theorem boundary_profile_9_4_ge_157_of_slice_cap
    {R : ℕ} (hex : ∃ V : Finset (ArrVertex 9 4), V.card = R)
    (hcard27 : 27 ≤ R)
    (hcap22 : ∀ S : Finset (ArrVertex 9 4), S.card = R →
      ∀ s : Fin 9, (sliceAt S s).card ≤ 22) :
    157 ≤ boundary_profile R 9 4 := by
  obtain ⟨S, hS, hprof⟩ := boundary_profile_attained hex
  have hge := A94_external_neighbors_ge_157_of_slice_cap S (by omega)
    (hcap22 S hS)
  rw [hprof] at hge
  exact hge

/-- Profile form with the cap required only of boundary **minimizers**: if every
minimum-boundary `R`-set in `A(9,4)` has all slices `≤ 22`, then
`Φ_{9,4}(R) ≥ 157`.  This is the satisfiable form; discharging its hypothesis
(ruling out minimizers with a heavy slice) is the remaining task. -/
theorem boundary_profile_9_4_ge_157_of_minimizer_slice_cap
    {R : ℕ} (hex : ∃ V : Finset (ArrVertex 9 4), V.card = R)
    (hcard27 : 27 ≤ R)
    (hcap22 : ∀ S : Finset (ArrVertex 9 4), S.card = R →
      external_neighbors S = boundary_profile R 9 4 →
      ∀ s : Fin 9, (sliceAt S s).card ≤ 22) :
    157 ≤ boundary_profile R 9 4 := by
  obtain ⟨S, hS, hprof⟩ := boundary_profile_attained hex
  have hge := A94_external_neighbors_ge_157_of_slice_cap S (by omega)
    (hcap22 S hS hprof)
  rw [hprof] at hge
  exact hge

end Arrangement
