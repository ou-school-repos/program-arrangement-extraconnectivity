# A(10,5) at volume 26: benchmark and open lower bound

Status: **the exact value is not proved**. The Hamming-ball construction gives
$\Phi_{10,5}(26)\le 298$. Its boundary is also a valid 25-extra cut, proving
$\kappa_{25}(A(10,5))\le298$. No matching lower bound is currently known. Treat
298 as a finite benchmark and conjecture, not as a theorem to be assumed.

**Active lower-bound work:** `scripts/check_a105_residual_profiles.py` now
audits all 1,761 sorted ten-slice partitions of 26 against the certified
`closedTargetsAll` list. It finds 88 uncovered profiles, with maximum slice
sizes from 12 through 25. The volume-26 profile lower bound remains open. The
component-volume range for the `κ25` lower bound has since been reduced
unconditionally to `26 ≤ r ≤ 60` by `SliceCascade.lean`, and then to
`26 ≤ r ≤ 32` by the kernel-checked bootstrap in `A105BootstrapWalk.lean`, and
then to `26 ≤ r ≤ 28` by the symbol-exclusion and joint pool-frequency bounds.

## Exact identities and the unresolved term

Slice a set $S\subseteq A(10,5)$ by its last symbol. Let $O$ be the occupied
symbols, $U$ the unused symbols, $P$ the set of distinct four-coordinate
projections, and $Q_i$ the slice at symbol $i$. The exact slice identity is

```text
|N(S)| = 6 |P| - |S| + sum_{i in O} |∂Q_i \ P|.
```

The boundary points in unused slices are exactly the extensions
$\{(x,u):x\in
P, u\in U, u\notin x\}$. They form a set disjoint from the boundary
in occupied slices. The Lean development proves this partition and the exact
count of these unused-slice extensions in
`proofs/Arrangement/SliceIdentityResearch.lean` (commits `483d586` and
`c560e60`).

The identity is an accounting theorem, not a scalar recurrence: the remaining
sum depends on how each slice boundary meets the shared projection pool. The
unused-slice count is already part of the $6|P|-|S|$ term, so it cannot be added
again as a new lower-bound contribution. To improve the current relaxation, one
must couple it to the occupied-slice overlap terms.

## What the current finite state audit says

The certified lower profile used by the Lean plain recursion is `phi94ext` in
`proofs/Arrangement/A105ProfileClosureResearch.lean`. Recomputing the omitted
states with exactly that table gives:

- 88 sorted slice-size shapes are omitted from `closedTargetsAll`;
- all 88 have at least one feasible projection-pool size $P$ with plain bound
  below 298;
- there are 461 sub-298 $(\text{shape},P)$ states in total.

These are exact evaluations of a relaxation using the certified profile entries,
not boundary values of actual sets. The previous 31/57/307 counts came from
`scripts/independent_bound_audit.py`'s stronger Python profile, not from Lean's
`phi94ext`; they should not be described as the plain-recursion audit. The
separate rooted/combined Python pipeline is recorded in
`docs/combined-slice-residue.md` and has not been wired into the Lean residual
theorem. The weakest plain states using `phi94ext` are:

| Slice sizes  | $P$ | Plain lower bound | Deficit to 298 |
| ------------ | --: | ----------------: | -------------: |
| $(21,1^5)$   |  21 |               244 |             54 |
| $(22,1^4)$   |  22 |               258 |             40 |
| $(20,2,1^4)$ |  20 |               259 |             39 |
| $(21,2,1^3)$ |  21 |               259 |             39 |
| $(20,1^6)$   |  20 |               265 |             33 |
| $(23,1^3)$   |  23 |               269 |             29 |

Reproduce the enumeration with `make audit/plain-residual` (or
`./bin/audit_plain_residual_a105 plain-residue`). The C++ auditor reads the
explicit target list and parses Lean's `phi94small`/`phi94ext` definitions
directly and rejects any line it cannot parse (or any missing or duplicate
entry), so a profile edit fails the audit instead of being silently skipped. It
does not re-prove that the parsed profile is the one Lean verifies. It audits
arithmetic state coverage, not graph subsets. `make audit/plain-residual` writes
a transient run log under `.tmp/logs/`; the committed snapshot is maintained by
`make audit-a105-slices`.

No concrete set below boundary 298 is recorded here. The state enumeration does
not search for such sets, so it does not falsify the benchmark either. The 88
shapes and 461 low states are the plain-recursion residue identified by this
audit. Stronger Python rooted/combined bounds may reduce that residue, but their
separate numerical output is not itself a Lean proof of `hres`.

## What is proved and what is open

| Claim                                                                                | Status                                                                                                                              |
| ------------------------------------------------------------------------------------ | ----------------------------------------------------------------------------------------------------------------------------------- |
| The Hamming-ball set has 26 vertices and external boundary 298.                      | Proved; gives $\Phi_{10,5}(26)\le298$.                                                                                              |
| Its boundary is a valid 25-extra cut.                                                | Proved; gives $\kappa_{25}(A(10,5))\le298$.                                                                                         |
| Exact set-level slice identity and unused/occupied slice partition.                  | Proved in Lean.                                                                                                                     |
| Plain-recursion closures for listed slice states.                                    | Finite Lean certificates, using the stated profile lower bounds.                                                                    |
| $\Phi_{10,5}(26)\ge298$.                                                             | Open; the residual states are not discharged.                                                                                       |
| $\kappa_{25}(A(10,5))\ge298$.                                                        | Open; the cascade and certified walk reduce it to profile bounds on $26\le r\le32$ (`SliceCascade.lean`, `A105BootstrapWalk.lean`). |
| A scalar recurrence, mixed-box optimality, or a complete five-regime classification. | Conjectural; none is proved here.                                                                                                   |

The unconditional heavy/light cascade in `proofs/Arrangement/SliceCascade.lean`
proves `a105_cascade_remainder_cap`: every fault set $F\subseteq A(10,5)$ with
$|F|\le297$ leaves a single component with at most $60$ vertices outside it.
`A105WindowBootstrap.lean` proves the exact two-branch identity
`plainBoundListFull_eq_two_branch` for the plain recursion. The pruned
slice-shape walk in `A105BootstrapWalk.lean` then certifies in Lean
$\Phi_{8,3}(r)\ge45$ and $\Phi_{9,4}(r)\ge170$ on $27\le r\le60$, and
$\Phi_{10,5}(r)\ge298$ on $33\le r\le60$. Hence
`kappa25_A105_ge_298_of_window_26_32` reduces $\kappa_{25}(A(10,5))\ge298$ to
the profile window `26 ≤ r ≤ 32`. Symbol exclusion closes `r = 30, 31, 32`
(`..._window_26_29`), and the joint pool-frequency bound in
`A105FrequencyCoupled.lean` (`profile_94_22_ge_161`, `profile_105_29`) closes
`r = 29`. The current statement is `kappa25_A105_ge_298_of_window_26_28`: only
the three volumes `26, 27, 28` remain, and they are treated as an open benchmark
rather than a goal of the general theory. The cascade removes the need for a
spectral tail in this reduction: components larger than 60 are already excluded
when the cut has at most 297 vertices.

The theorem `boundary_profile_A94_ge_107_of_range` proves $\Phi_{9,4}(r)\ge107$
for every $22\le r\le1512$, directly from the formal cascade. An independent
bottom-up C++ chain in `src/a105_window_states.cpp` gives the sharper arithmetic
bound $\Phi_{9,4}(q)\ge173$ on $27\le q\le60$ and eliminates every sub-$298$
state on $33\le r\le60$ (minimum $299$ at $r=33$); those sharper numerical
certificates are not formalized in Lean. Using local-search upper bounds for the
$\Phi_{9,4}$ table still leaves $468$ plain states open on $26\le r\le30$, so
those five volumes cannot be closed by improving the $A(9,4)$ profile table
alone; they need a finer slice state tracking symbol overlap with the shared
projection pool. Volumes $31$ and $32$ have only a few residual shapes and may
close with sharper $A(9,4)$ bounds below $27$.

A seeded local search (`hb_conjecture_check anneal 10 5 26 60 2000 15`) found
the Hamming-ball boundary for each `R=26..32`; for `R=33..60`, its best-found
boundaries were all above 298 (from 336 at `R=33` to 603 at `R=60`). This is
heuristic search evidence only: it gives upper bounds on the minimum profile,
not lower bounds, and does not discharge any of the Lean residual states.

## Window `27 ≤ r ≤ 60` arithmetic sweep

An exact C++ enumeration of the plain bound `plainBound 9 4 r P a phi94ext`
(padded ten-slice shapes, feasible pools `P ≥ max slice`, `6P ≥ r`) gives:

- using only the currently certified `phi94ext` values on `1..26` and profile
  value `0` above `26`, every volume `r ≥ 33` has states below `298`;
- the bottom-up chain $\Phi_{7,2}\to\Phi_{8,3}\to\Phi_{9,4}$ gives the
  arithmetic lower bound $\Phi_{9,4}(q)\ge173$ on `27..60`, which eliminates all
  sub-`298` plain states on `33 ≤ r ≤ 60` (minimum `299` at `r=33`);
- using local-search upper bounds for the `A(9,4)` table (which can only
  overestimate the true profile) still leaves `468` plain states open on
  `26 ≤ r ≤ 30`; those volumes therefore cannot be closed by any improvement of
  the `A(9,4)` profile table alone and require a finer state tracking overlap
  with the shared projection pool. Volumes `31` and `32` may yet close with
  sharper `A(9,4)` bounds below `27`.

The `Φ_{9,4}(q) ≥ 173` bound is a finite arithmetic consequence, not yet a Lean
theorem. A route toward formalizing it is: prove plain recursion in `A(9,4)`
with `φ = phi83better` for slice cap `22` (computed arithmetic minimum `173` on
`27..60`), and handle a slice of size `23..26` or `≥ 27` via
`external_neighbors_add_card_ge_slice_boundary` and the corresponding `A(8,3)`
lower profile. The finite arithmetic checks above are evidence and a roadmap;
they do not discharge the Lean residual.

## Next finite steps

1. Search directly for a boundary below 298, especially among constructions
   compatible with the weakest residual slice shapes. A counterexample would
   refute the benchmark and save a fruitless lower-bound proof.
2. Derive one occupied-slice overlap inequality from the exact empty/occupied
   partition. Evaluate it first on the 307 low states; keep any additional
   structural hypothesis explicit.
3. The remaining window is `26 ≤ r ≤ 28` (paused as an open benchmark); for
   `r=26`, combine the existing plain recursion with the rooted residual
   inequalities. The cascade plus certified walk already handles `r ≥ 33`.

This benchmark is one instance of the broader open problem of determining
$\Phi_{n,K}(R)$ and $\kappa_g(A(n,K))$ for finite alphabets where injectivity
couples coordinates. Closing $A(10,5)$ would test the slice method on a
significant instance, but would not settle the general problem.
