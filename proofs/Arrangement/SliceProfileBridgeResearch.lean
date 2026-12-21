import Experimental.A83ProfileResearch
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

/-- One-slice telescope: the ambient boundary pays for the slice boundary,
with one factor of the parent slack transferred to the slice volume.  For
`A(n,k+1)`, the coefficient `n-k` is the parent slack plus one. -/
theorem external_neighbors_add_card_ge_slice_boundary
    {n k : ℕ} (S : Finset (ArrVertex n (k + 1))) (s : Fin n)
    (hk : k < n) :
    external_neighbors S + S.card ≥
      (n - k) * (sliceAt S s).card + (sliceBoundary s (sliceAt S s)).card := by
  classical
  let Pset := projectionPool S
  let Q := sliceAt S s
  let B := sliceBoundary s Q
  let O := sliceBdryOutside S s
  have hQsub : Q ⊆ Pset := by
    exact sliceAt_subset_pool S s
  have hintersection_sub : B ∩ Pset ⊆ Pset \ Q := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hwB, hwP⟩
    refine Finset.mem_sdiff.mpr ⟨hwP, ?_⟩
    intro hwQ
    exact (Finset.mem_filter.mp hwB).2.2.1 hwQ
  have hintersection : (B ∩ Pset).card ≤ Pset.card - Q.card := by
    calc
      (B ∩ Pset).card ≤ (Pset \ Q).card := Finset.card_le_card hintersection_sub
      _ = Pset.card - Q.card := by
        rw [Finset.card_sdiff]
        have hinter : Q ∩ Pset = Q := Finset.inter_eq_left.mpr hQsub
        simp [hinter]
  have hcardQP : Q.card ≤ Pset.card := Finset.card_le_card hQsub
  have hsplit : (sliceBdryOutside S s).card =
      B.card - (B ∩ Pset).card := by
    change (B \ Pset).card = B.card - (B ∩ Pset).card
    rw [Finset.card_sdiff]
    simp [Finset.inter_comm]
  have houtside : O.card + Pset.card ≥ B.card + Q.card := by
    rw [hsplit]
    omega
  have hsum : O.card ≤
      ∑ t : Fin n, (sliceBdryOutside S t).card := by
    exact Finset.single_le_sum
      (f := fun t : Fin n => (sliceBdryOutside S t).card)
      (fun t _ => Nat.zero_le _) (Finset.mem_univ s)
  have hslice := slice_identity S
  have hbase : external_neighbors S + S.card ≥
      (n - k) * Pset.card + O.card := by
    rw [hslice]
    dsimp [Pset, O] at hsum ⊢
    omega
  have hP : Q.card ≤ Pset.card := hcardQP
  have hc : 1 ≤ n - k := by omega
  have hscale : (n - k - 1) * Q.card ≤ (n - k - 1) * Pset.card :=
    Nat.mul_le_mul_left _ hP
  have hcombine : (n - k) * Pset.card + O.card ≥
      (n - k) * Q.card + B.card := by
    rw [show n - k = (n - k - 1) + 1 by omega]
    rw [Nat.add_mul, Nat.add_mul]
    omega
  exact le_trans hcombine hbase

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
