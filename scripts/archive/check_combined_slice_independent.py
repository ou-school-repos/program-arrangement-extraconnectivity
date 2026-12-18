"""Independent comparison of every top-level state and every extra-stage state."""

import sys
from functools import lru_cache

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
import combined_slice_residue as mod  # noqa: E402
import independent_bound_audit as ind  # noqa: E402


@lru_cache(None)
def root(a, e):
    return ind.root_g(a, e)


counts = {"plain": 0, "unified": 0, "degree-delta": 0, "extra": 0}
mismatches = []
state_vals = {}
extra_vals = []
orig_plain = mod.slice_lower_bound
orig_unified = mod.unified_slice_bound
orig_extra = mod.extra_budget_bound
orig_deg = mod.degree_augmented_slice_lower_bound


def wrap_plain(m, k, R, part, terms, P):
    got = orig_plain(m, k, R, part, terms, P)
    if (m, k, R) == (5, 5, 26):
        want = ind.plain_bound(part, P, terms)
        counts["plain"] += 1
        state_vals.setdefault((part, P), {})["plain"] = got
        state_vals.setdefault((part, P), {})["plain_terms"] = list(terms)
        if got != want:
            mismatches.append(("plain", part, P, got, want))
    return got


def wrap_unified(m, k, R, part, terms, P, rb):
    got = orig_unified(m, k, R, part, terms, P, rb)
    if (m, k, R) == (5, 5, 26):
        want = ind.ordinary_bound(part, P, terms)
        counts["unified"] += 1
        state_vals.setdefault((part, P), {})["unified"] = got
        if got != want:
            mismatches.append(("unified", part, P, got, want))
    return got


def wrap_deg(m, k, R, part, terms, P, rb, delta):
    got = orig_deg(m, k, R, part, terms, P, rb, delta)
    if (m, k, R) == (5, 5, 26):
        want = ind.degree_aug_one(part, P, terms, delta)
        counts["degree-delta"] += 1
        key = (part, P)
        dvals = state_vals.setdefault(key, {}).setdefault("degreevals", [])
        dvals.append(got)
        if got != want:
            mismatches.append(("degree-delta", part, P, delta, got, want))
    return got


def wrap_extra(part, P, terms, rb):
    got = orig_extra(part, P, terms, rb)
    want = ind.extra_bound(part, P, terms)
    counts["extra"] += 1
    extra_vals.append((part, P, got, want))
    if got != want:
        mismatches.append(("extra", part, P, got, want))
    return got


mod.slice_lower_bound = wrap_plain
mod.unified_slice_bound = wrap_unified
mod.degree_augmented_slice_lower_bound = wrap_deg
mod.extra_budget_bound = wrap_extra
mod.main()
# Compare state final maxima using values actually observed in source and
# independent formulas.
final_mismatches = []
below = []
for (part, P), v in state_vals.items():
    plain = v.get("plain")
    unified = v.get("unified")
    ds = [z for z in v.get("degreevals", []) if z is not None]
    actual_old = min(ds) if ds else None
    independent_old = ind.degree_aug_bound(part, P, [ind.PHI94[a] for a in part])
    if actual_old != independent_old:
        final_mismatches.append((part, P, "old", actual_old, independent_old))
    valid = [x for x in (plain, unified, actual_old) if x is not None]
    actual_final = max(valid) if valid else None
    plain_terms = v.get("plain_terms", [ind.PHI94[a] for a in part])
    indep_values = [
        x
        for x in (
            ind.plain_bound(part, P, plain_terms),
            ind.ordinary_bound(part, P, [ind.PHI94[a] for a in part]),
            independent_old,
        )
        if x is not None
    ]
    indep_final = max(indep_values) if indep_values else None
    if actual_final != indep_final:
        final_mismatches.append((part, P, "final", actual_final, indep_final))
    if actual_final is not None and actual_final < 298:
        below.append((actual_final, part, P))
print("CALL COUNTS", counts)
print("FUNCTION MISMATCHES", len(mismatches), mismatches[:20])
print("FINAL MISMATCHES", len(final_mismatches), final_mismatches[:20])
print("ORDINARY BELOW 298", len(below), sorted(below))
print("EXTRA CALLS", len(extra_vals), sorted(extra_vals, key=lambda z: (z[0], z[1])))
if mismatches or final_mismatches:
    sys.exit(1)
