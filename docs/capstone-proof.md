# A(10,5) at volume 26: benchmark and open lower bound

Status: **the exact value is not proved**. The Hamming-ball construction gives
\(\Phi*{10,5}(26)\le 298\). Its boundary is also a valid 25-extra cut, proving
\(\kappa*{25}(A(10,5))\le298\). No matching lower bound is currently known.
Treat 298 as a finite benchmark and conjecture, not as a theorem to be assumed.

**Active lower-bound work:** `scripts/check_a105_residual_profiles.py` now
audits all 1,761 sorted ten-slice partitions of 26 against the certified
`closedTargetsAll` list. It finds 88 uncovered profiles, with maximum slice
sizes from 12 through 25. The remaining profile cases and the component-volume
range `26 ≤ r ≤ 15120` for the `κ25` lower bound are being worked on; neither
lower bound is proved yet.

## Exact identities and the unresolved term

Slice a set \(S\subseteq A(10,5)\) by its last symbol. Let \(O\) be the occupied
symbols, \(U\) the unused symbols, \(P\) the set of distinct four-coordinate
projections, and \(Q_i\) the slice at symbol \(i\). The exact slice identity is

```text
|N(S)| = 6 |P| - |S| + sum_{i in O} |∂Q_i \ P|.
```

The boundary points in unused slices are exactly the extensions \(\{(x,u):x\in
P, u\in U, u\notin x\}\). They form a set disjoint from the boundary in occupied
slices. The Lean development proves this partition and the exact count of these
unused-slice extensions in `proofs/Arrangement/SliceIdentityResearch.lean`
(commits `483d586` and `c560e60`).

The identity is an accounting theorem, not a scalar recurrence: the remaining
sum depends on how each slice boundary meets the shared projection pool. The
unused-slice count is already part of the \(6|P|-|S|\) term, so it cannot be
added again as a new lower-bound contribution. To improve the current
relaxation, one must couple it to the occupied-slice overlap terms.

## What the current finite state audit says

The certified lower profile used by the Lean plain recursion is `phi94ext` in
`proofs/Arrangement/A105ProfileClosureResearch.lean`. Recomputing the omitted
states with exactly that table gives:

- 88 sorted slice-size shapes are omitted from `closedTargetsAll`;
- all 88 have at least one feasible projection-pool size \(P\) with plain bound
  below 298;
- there are 461 sub-298 \((\text{shape},P)\) states in total.

These are exact evaluations of a relaxation using the certified profile entries,
not boundary values of actual sets. The previous 31/57/307 counts came from
`scripts/independent_bound_audit.py`'s stronger Python profile, not from Lean's
`phi94ext`; they should not be described as the plain-recursion audit. The
separate rooted/combined Python pipeline is recorded in
`docs/combined-slice-residue.md` and has not been wired into the Lean residual
theorem. The weakest plain states using `phi94ext` are:

| Slice sizes    | \(P\) | Plain lower bound | Deficit to 298 |
| -------------- | ----: | ----------------: | -------------: |
| \((21,1^5)\)   |    21 |               244 |             54 |
| \((22,1^4)\)   |    22 |               258 |             40 |
| \((20,2,1^4)\) |    20 |               259 |             39 |
| \((21,2,1^3)\) |    21 |               259 |             39 |
| \((20,1^6)\)   |    20 |               265 |             33 |
| \((23,1^3)\)   |    23 |               269 |             29 |

Reproduce the enumeration with `make audit/plain-residual` (or
`./bin/audit_plain_residual_a105 plain-residue`). The C++ auditor reads the
explicit target list and parses Lean's `phi94small`/`phi94ext` definitions
directly, so the profile cannot drift from the Lean source. It audits arithmetic
state coverage, not graph subsets. `make audit/plain-residual` writes a
transient run log under `.tmp/logs/`; the committed snapshot is maintained by
`make audit-a105-slices`.

No concrete set below boundary 298 is recorded here. The state enumeration does
not search for such sets, so it does not falsify the benchmark either. The 88
shapes and 461 low states are the plain-recursion residue identified by this
audit. Stronger Python rooted/combined bounds may reduce that residue, but their
separate numerical output is not itself a Lean proof of `hres`.

## What is proved and what is open

| Claim                                                                                | Status                                                                                                                 |
| ------------------------------------------------------------------------------------ | ---------------------------------------------------------------------------------------------------------------------- |
| The Hamming-ball set has 26 vertices and external boundary 298.                      | Proved; gives \(\Phi\_{10,5}(26)\le298\).                                                                              |
| Its boundary is a valid 25-extra cut.                                                | Proved; gives \(\kappa\_{25}(A(10,5))\le298\).                                                                         |
| Exact set-level slice identity and unused/occupied slice partition.                  | Proved in Lean.                                                                                                        |
| Plain-recursion closures for listed slice states.                                    | Finite Lean certificates, using the stated profile lower bounds.                                                       |
| \(\Phi\_{10,5}(26)\ge298\).                                                          | Open; the residual states are not discharged.                                                                          |
| \(\kappa\_{25}(A(10,5))\ge298\).                                                     | Open; the unconditional heavy/light cascade reduces it to profile bounds on \(26\le r\le60\) (`SliceCascade.lean`).               |
| A scalar recurrence, mixed-box optimality, or a complete five-regime classification. | Conjectural; none is proved here.                                                                                      |

The unconditional heavy/light cascade in `proofs/Arrangement/SliceCascade.lean`
proves `a105_cascade_remainder_cap`: every fault set \(F\subseteq A(10,5)\)
with \(|F|\le297\) leaves a single component with at most \(60\) vertices
outside it. Consequently, if \(\Phi_{10,5}(r)\ge298\) for every
\(26\le r\le60\), then \(\kappa_{25}(A(10,5))\ge298\) by
`kappa25_A105_ge_298_of_profile_window`. The profile lower bounds over that
window would imply the extra-connectivity lower bound by applying them to a
secondary component of a valid extra cut. Proving only the \(r=26\) profile
cell is insufficient. The
complete spectrum in Table 5 of Chen, Ghorbani, and Wong gives the
second-largest eigenvalue of \(A(10,5)\) as 20. Expander mixing then yields
\(|\partial S|\ge \frac15 r(1-r/30240)\), which reaches 298 for \(r\ge1572\)
through 15120. This leaves the intermediate profile range \(27\le r\le1571\)
unresolved. See
[Chen, Ghorbani, and Wong, _Cyclic decomposition of \(k\)-permutations and eigenvalues of the arrangement graphs_, Table 5](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v20i4p22).

## Next finite steps

1. Search directly for a boundary below 298, especially among constructions
   compatible with the weakest residual slice shapes. A counterexample would
   refute the benchmark and save a fruitless lower-bound proof.
2. Derive one occupied-slice overlap inequality from the exact empty/occupied
   partition. Evaluate it first on the 307 low states; keep any additional
   structural hypothesis explicit.
3. Only if the finite benchmark survives those checks, package a complete state
   certificate in Lean and address the larger component-volume range for
   \(\kappa\_{25}\).

The full conjectural regime map belongs in the paper's outlook, not in this
finite proof obligation. See the conclusion for that separate research program.
