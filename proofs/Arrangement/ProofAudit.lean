import Arrangement.EventualProfile
import Arrangement.StarCut
import Arrangement.ExtraConnectivity
import Arrangement.FullStarBasic
import Arrangement.A43ExtraConnectivity
import Arrangement.A105HammingCut

/-!
# Public theorem trust audit

This file checks the elaborated proof terms of the public capstone theorems.
Unlike a source scan, it follows imported declarations transitively; unlike a
build-log scan, it is independent of Lake's incremental-build behaviour.
-/

open Lean Elab Command

/-- Fail if a declaration's transitive proof term depends on Lean's `sorryAx`. -/
elab "assert_no_sorry " id:ident : command => do
  let names ← liftCoreM <| realizeGlobalConstWithInfos id
  for name in names do
    let axioms ← collectAxioms name
    if axioms.contains ``sorryAx then
      throwError "{name} depends on sorryAx"

assert_no_sorry Arrangement.hb_cross_collisions_closed
assert_no_sorry Arrangement.arrangement_boundary_sandwich
assert_no_sorry Arrangement.hamming_linear_le_profile_add_error
assert_no_sorry Arrangement.hamming_witness_roots
assert_no_sorry Arrangement.eventual_max_defect
assert_no_sorry Arrangement.eventual_minimizer_max_collision
assert_no_sorry Arrangement.eventual_profile_formula
assert_no_sorry Arrangement.eventual_hamming_exact_iff
assert_no_sorry external_neighbors_lower_bound_global
assert_no_sorry Arrangement.StarCut.star_cut_two_components
assert_no_sorry Arrangement.ExtraConnectivity.star_boundary_isGExtraCut
assert_no_sorry Arrangement.ExtraConnectivity.kappa_le_star_boundary
assert_no_sorry Arrangement.ExtraConnectivity.kappa_eq_of_star_boundary_of_profile_lower
assert_no_sorry Arrangement.ExtraConnectivity.kappa_eq_of_cut_of_profile_lower
assert_no_sorry Arrangement.ExtraConnectivity.kappa_ge_iInf_profile_lower
assert_no_sorry Arrangement.ExtraConnectivity.kappa_ge_hamming_sandwich_lower
assert_no_sorry Arrangement.ExtraConnectivity.gExtraCut_has_small_component
assert_no_sorry Arrangement.ExtraConnectivity.boundary_profile_le_gExtraCut
assert_no_sorry Arrangement.ExtraConnectivity.kappa_ge_of_profile_lower
assert_no_sorry Arrangement.FullStar.fullStar_partialStar
assert_no_sorry Arrangement.FullStar.card_fullStar
assert_no_sorry Arrangement.FullStar.kappa_le_fullStar
assert_no_sorry Arrangement.FullStar.card_boundary_fullStar
assert_no_sorry Arrangement.FullStar.kappa_le_fullStar_formula
assert_no_sorry Arrangement.FullStar.kappa_le_fullStar_A10_5
assert_no_sorry Arrangement.FullStar.kappa_eq_fullStar_formula_of_profile_lower
assert_no_sorry Arrangement.A43.checkDeletions_true
assert_no_sorry Arrangement.A43.deletion_connected
assert_no_sorry Arrangement.A43.boundary_profile_ge_three
assert_no_sorry Arrangement.A43.kappa_zero_A43
assert_no_sorry Arrangement.A105.hamming_boundary_isGExtraCut
assert_no_sorry Arrangement.A105.kappa_le_hamming_cut
assert_no_sorry Arrangement.A105.kappa_eq_298_A10_5_of_profile_lower
