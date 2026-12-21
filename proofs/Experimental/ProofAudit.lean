import Experimental.A105WindowBootstrap
import Experimental.A105BootstrapWalk
import Experimental.A105SymbolExclusion
import Experimental.A105FrequencyCoupled
import Experimental.SliceCascade
import Experimental.SliceIncidenceGraph

/-! Trust checks for the finite cascade and bootstrap research lane. -/

open Lean Elab Command

elab "assert_no_sorry " id:ident : command => do
  let names ← liftCoreM <| realizeGlobalConstWithInfos id
  for name in names do
    let axioms ← collectAxioms name
    if axioms.contains ``sorryAx then
      throwError "{name} depends on sorryAx"

assert_no_sorry Arrangement.Cascade.a105_cascade_remainder_cap
assert_no_sorry Arrangement.plainBoundListFull_eq_two_branch
assert_no_sorry Arrangement.Bootstrap.profile_105_window
assert_no_sorry Arrangement.Bootstrap.kappa25_A105_ge_298_of_window_26_32
assert_no_sorry Arrangement.Cascade.kappa25_A105_ge_298_of_profile_window
assert_no_sorry Arrangement.Cascade.boundary_profile_A94_ge_107_of_range
assert_no_sorry Arrangement.Bootstrap.rung_sound
assert_no_sorry Arrangement.Bootstrap.symbol_exclusion
assert_no_sorry Arrangement.Bootstrap.coupledRung_sound
assert_no_sorry Arrangement.Bootstrap.kappa25_A105_ge_298_of_window_26_29
assert_no_sorry Arrangement.Bootstrap.f0_sound
assert_no_sorry Arrangement.Bootstrap.coupledRungF0_sound
assert_no_sorry Arrangement.Bootstrap.profile_94_22_ge_161
assert_no_sorry Arrangement.Bootstrap.profile_105_29
assert_no_sorry Arrangement.Bootstrap.kappa25_A105_ge_298_of_window_26_28
assert_no_sorry Arrangement.incidence_sum_le_available_minus_one
