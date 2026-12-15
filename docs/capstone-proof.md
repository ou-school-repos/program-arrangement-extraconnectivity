# A(10,5) at volume 26: benchmark and open lower bound

Status: **the exact value is not proved**. The Hamming-ball construction gives
\(\Phi*{10,5}(26)\le 298\). Its boundary is also a valid 25-extra cut, proving
\(\kappa*{25}(A(10,5))\le298\). No matching lower bound is currently known.
Treat 298 as a finite benchmark and conjecture, not as a theorem to be assumed.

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

The certified lower profile used by the plain recursion is `phi94ext` in
`proofs/Arrangement/A105ProfileClosureResearch.lean`. An arithmetic enumeration
of its plain bound at \(R=26\) finds:

- 88 sorted slice-size shapes are omitted from `closedTargetsAll`;
- 31 of those nevertheless clear 298 under the plain bound for every feasible
  projection-pool size \(P\);
- the remaining 57 shapes have 307 \((\text{shape},P)\) states whose plain lower
  bound is below 298.

These are exact evaluations of a relaxation using the certified profile entries,
not boundary values of actual sets. The weakest states are:

| Slice sizes    | \(P\) | Plain lower bound | Deficit to 298 |
| -------------- | ----: | ----------------: | -------------: |
| \((21,1^5)\)   |    21 |               263 |             35 |
| \((20,2,1^4)\) |    20 |               270 |             28 |
| \((22,1^4)\)   |    22 |               272 |             26 |
| \((20,1^6)\)   |    20 |               276 |             22 |
| \((21,2,1^3)\) |    21 |               278 |             20 |
| \((19,3,1^4)\) |    19 |               279 |             19 |

Reproduce the enumeration with `python3 scripts/audit_plain_residual_a105.py`.
It reads the explicit target list and uses the certified profile table copied in
`scripts/independent_bound_audit.py`; it audits arithmetic state coverage, not
graph subsets.

No concrete set below boundary 298 is recorded here. The state enumeration does
not search for such sets, so it does not falsify the benchmark either. The 31
easy omissions should be added to the plain-closed list if that list is used as
a proof interface; the 57 shapes and 307 low states are the actual
plain-recursion residue identified by this audit.

## What is proved and what is open

| Claim                                                                                | Status                                                                                                                 |
| ------------------------------------------------------------------------------------ | ---------------------------------------------------------------------------------------------------------------------- |
| The Hamming-ball set has 26 vertices and external boundary 298.                      | Proved; gives \(\Phi\_{10,5}(26)\le298\).                                                                              |
| Its boundary is a valid 25-extra cut.                                                | Proved; gives \(\kappa\_{25}(A(10,5))\le298\).                                                                         |
| Exact set-level slice identity and unused/occupied slice partition.                  | Proved in Lean.                                                                                                        |
| Plain-recursion closures for listed slice states.                                    | Finite Lean certificates, using the stated profile lower bounds.                                                       |
| \(\Phi\_{10,5}(26)\ge298\).                                                          | Open; the residual states are not discharged.                                                                          |
| \(\kappa\_{25}(A(10,5))\ge298\).                                                     | Open; requires a lower bound over component volumes \(26\le r\le15120\), or a structural reduction to a smaller range. |
| A scalar recurrence, mixed-box optimality, or a complete five-regime classification. | Conjectural; none is proved here.                                                                                      |

The profile lower bounds over \(26\le r\le15120\) would imply the
extra-connectivity lower bound by applying them to a smallest component of a
valid extra cut. Proving only the \(r=26\) profile cell is insufficient. A
spectral estimate may handle a large-volume tail, but the transition range still
needs arrangement-specific control.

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
