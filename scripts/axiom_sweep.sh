#!/usr/bin/env bash
# Print every theorem in Arrangement/Claims.lean that depends on anything beyond
# propext, Classical.choice and Quot.sound (sorryAx, native_decide, ...).
# Run after `lake build Arrangement.Claims`.
set -euo pipefail
cd "$(dirname "$0")/../proofs"
tmp=$(mktemp --suffix=.lean)
trap 'rm -f "$tmp"' EXIT
cat >"$tmp" <<'LEAN'
import Arrangement.Claims
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Arrangement.Claims | throwError "no Claims"
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  let mut total : Nat := 0
  let mut bad : Nat := 0
  for (name, info) in env.constants.toList do
    if env.getModuleIdxFor? name == some idx && !name.isInternalDetail then
      if let .thmInfo _ := info then
        total := total + 1
        let extra := (← liftCoreM (collectAxioms name)).filter (!ok.contains ·)
        unless extra.isEmpty do
          bad := bad + 1
          logInfo m!"{name}: {extra.toList}"
  logInfo m!"{total} theorems checked, {bad} use extra axioms"
LEAN
lake env lean "$tmp"
