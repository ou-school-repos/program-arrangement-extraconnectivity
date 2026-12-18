# Lean 4 proof status

Status reviewed 2026-12-13. This file distinguishes proved boundary statements
from the still-open exact profile and extra-connectivity questions.

## Claims digest

`Arrangement/Claims.lean` restates every public result of the default build by
its full type (each is discharged by the existing declaration, so the digest
cannot drift from the proofs), lists the open problems as unassumed `Prop`s, and
is covered by `ProofAudit.lean`. `Arrangement/ClaimsResearch.lean` does the same
for the `Research` library and the `Refuted` counterexample. Read those two
files first; this document is the long-form commentary.

## Current capstone

`Arrangement/Capstone.lean` proves `arrangement_boundary_sandwich`. For every
volume `R` and every `(n,k)` satisfying the Boolean-cube embedding gate, it
states

$$
\Phi_{n,k}(R) \le H(R,n,k) \le \Phi_{n,k}(R)+E(R)+R(R-1).
$$

and supplies an `R`-vertex set attaining `H`. Here `\Phi` is the minimum
external vertex boundary over all `R`-subsets, `H` is the exact boundary of the
embedded Hamming-ball witness, and `E` is the cumulative-popcount term. The
per-set lower bound needs only `k ≤ n`; the exact witness requires the embedding
gate. This is not an exact-isoperimetric theorem and makes no claim about `κ_g`.

The additive error is not removable as a universal zero-error assertion: Star
and other finite witnesses beat the Hamming value in some arrangement graphs.
The theorem is designed to remain valid in those cases.

## Main proved components

| Component                          | Lean declaration                                                                         | Status                                                                    |
| ---------------------------------- | ---------------------------------------------------------------------------------------- | ------------------------------------------------------------------------- |
| Popcount partition inequality      | `E_add_min_le`, `E_seq_list_sum_le`                                                      | Proved                                                                    |
| Arrangement vertices and adjacency | `ArrVertex`, `arr_adjacent`                                                              | Proved definitions/instances                                              |
| Defect bound                       | `sum_unique_roots_lower_bound`                                                           | Proved                                                                    |
| Coordinate-fiber identity          | `total_coord_edges_eq`                                                                   | Proved                                                                    |
| Collision charging bound           | `cross_collision_bound_factor_one` and `restricted_lower_bound_up_to_error`              | Proved                                                                    |
| Hamming witness and evaluation     | `hamming_ball_subset`, `hamming_ball_eval`, `hb_cross_collisions_closed`                 | Proved                                                                    |
| Fixed-volume boundary capstone     | `arrangement_boundary_sandwich`                                                          | Proved, additive-error sandwich                                           |
| Exact penalty identities           | `Arrangement/PenaltyExact.lean`                                                          | Proved                                                                    |
| Pairwise phase comparisons         | `Arrangement/Phase.lean`                                                                 | Proved from exact penalty identity; family signatures remain separate     |
| Partial-star residual components   | `Arrangement.StarCut.star_cut_two_components`                                            | Proved: two connected residual pieces and `\|S\| ≤ \|W\|`                 |
| `g`-extra-cut corollary            | `Arrangement.ExtraConnectivity.star_boundary_isGExtraCut`                                | Proved: the partial-star boundary is a valid `g`-extra cut                |
| `A(10,5)` Hamming-ball cut         | `Arrangement.A105.hamming_boundary_isGExtraCut`, `Arrangement.A105.kappa_le_hamming_cut` | Proved: valid cut of size `298`, giving `κ_g(A(10,5)) ≤ 298` for `g ≤ 25` |

Build with `make lean` from the repository root. The legacy conditional
exact-minimum interfaces and the disproved universal/restricted zero-error
claims are historical only; they are not premises of
`arrangement_boundary_sandwich`. Refuted statements belong under
`proofs/Arrangement/refuted/` and should not be described as active capstone
hypotheses.

## What is not proved

- No general exact formula for `\Phi_{n,k}(R)` is known from this development.
- No theorem says the Hamming ball minimizes boundary for every feasible
  `(n,k,R)`; computational counterexamples rule out that blanket claim.
- The literal finite-alphabet Hamming-ball formula for `κ_g(A(n,k))` is proved
  for `k = 2` and has a proved upper bound for every `k ≥ 3`, but it is false
  for every `k ≥ 6` (`not_generalKappaConjectureAt_two_mul`, already at
  `(n,k,g)=(11,6,30)` and `(n,g)=(2k,k²)` generally). Pure Hamming optimality
  remains open for `3 ≤ k ≤ 5`; `A(10,5)` is the benchmark.
- The connected-pattern catalogue in `src/arrangement.cpp` is computational, and
  does not certify the unrestricted profile. The small-profile enumerator
  results are also computational certificates, not Lean theorems.
- No general formula for `g`-extra-connectivity `κ_g` is proved. A boundary
  profile theorem alone does not automatically give an extra-connectivity
  theorem; component-size and valid-cut conditions must also be handled.
- `κ_g` is defined in Lean and the partial-star boundary corollary is proved
  (`star_boundary_isGExtraCut`, `kappa_le_star_boundary`). The full-star
  boundary formula is now formalized (`FullStar.card_boundary_fullStar`), giving
  the parameterized upper bound `FullStar.kappa_le_fullStar_formula` and its
  `A(10,5)` instance `FullStar.kappa_le_fullStar_A10_5`. For `A(10,5)`, the
  size-26 Hamming-ball set gives a valid `g`-extra cut of size `298` for every
  `g ≤ 25` (`Arrangement.A105.hamming_boundary_isGExtraCut`), improving the
  full-star bound to `Arrangement.A105.kappa_le_hamming_cut`:
  `κ_g(A(10,5)) ≤ 298`. No matching lower bound for `A(10,5)` is proved, so
  exactness at `298` is not claimed. The general schema
  `kappa_eq_of_cut_of_profile_lower` makes the remaining lower-bound obligation
  an explicit profile hypothesis; the A(10,5) instance is
  `Arrangement.A105.kappa_eq_298_A10_5_of_profile_lower`. Pointwise profile
  lower bounds transfer via `ExtraConnectivity.kappa_ge_iInf_profile_lower`, and
  `kappa_ge_hamming_sandwich_lower` gives an explicit unconditional lower bound
  from the proved Hamming sandwich. The first unconditional exact
  extra-connectivity value is now proved for `A(4,3)`:
  `Arrangement.A43.kappa_zero_A43 : κ₀(A(4,3)) = 3`. Its lower bound uses a
  kernel-checked finite certificate (`A43Connectivity.lean`) that deleting any
  at most two vertices leaves `A(4,3)` connected, together with the general
  extra-cut-to-profile bridge. The written proof's stronger numerical lower
  bound `|W| ≥ k(k-1)m`, matching exact lower bounds for `A(10,5)` or general
  `A(n,k)`, and non-star families are still not in Lean.
- The full characterization of intermediate `(D,X,budget)` phases is not
  formalized in Lean.

The PMC diagnosability bridge is now in the default `Proofs` library:
`DiagnosabilityBridge.lean` weakens the closed-neighborhood hypothesis to the
single attaining witness `S`, wires it to `ArrVertex n k` using connectivity of
the Hamming-ball far region (`k ≥ 3`, `n ≥ k + 2`), and is instantiated at
`A(4,3)` (`exact_gExtraDiagnosability_A_4_3`, giving `t̃₀(A(4,3)) = 3`).
`DiagnosabilityInstances.lean` combines this bridge with the unconditional exact
`κ_g` theorem on the binary range: for every non-plateau volume `g + 1 ≤ 2^k`
(`g + 1 ≠ 2^k - 1`) at large slack and large vertex count,
`exact_diagnosability_binary_nonplateau` proves `t̃_g(A(n,k)) = κ_g(A(n,k)) + g`.
In particular this gives infinite families for arbitrarily large `g ≤ 2^k - 3`
and for `g = 2^k - 1`, extending the direct `g ≤ 3` range. The unconditional
`A(10,5)` cascade (`SliceCascade.lean`) and its `A(9,4)` profile bound
(`A94ProfileCascade.lean`) are likewise in the default library.

## Research modules (not in the capstone)

`Arrangement/EseqEqualityResearch.lean` is now a root of the `Research` library
(`lake build Research`) alongside `CrossCollisionsResearch`,
`CollisionIncrementResearch`, and `CollisionSplitResearch`. These modules are
checked but are outside `make lean`/`ProofAudit`; they contain the arithmetic
behind the written shellability proof.

A 2026-12-08 proof review established a new paper lemma, **symbol rigidity**:

\[ \sum_q (|\pi_q(S)|-1) = \operatorname{bit_length}(m-1) \]

for every maximum-defect `S` of size `m`. It gives Lemma (A)
(`box_mates(x) ≤ bit_length(m-1)`) and the exact non-power remainder lemma as
corollaries, and it eliminates the large-slice-witness route. It is **not yet
formalized**: it needs the exact slice identity, its tightness/nesting
consequences, a two-slice bit-length lemma, and an equality-partition lemma. The
tied-largest three-slice collision case reduces to Lemma F (existence of a
favourable shared-root coordinate), supported by finite scans but unproved.

A 2026-12-13 structure theorem in
[`maximum-defect-classification.md`](maximum-defect-classification.md)
classifies all maximum-defect sets: they are either binary balls `I_m` in `Q_d`
or ternary lifts `Q_{j-1}×{0,1} ∪ I_a×{2}`. The classification proves every
maximum-defect set is shellable, which removes the shellability hypothesis
behind the `R ≤ 32` collision audit, and it proves the equality half of the
power-of-two fracture theorem. It is paper-level and not formalized; its inputs
are the equality case of the classical hypercube edge-isoperimetric theorem and
the arithmetic lemmas, and it recovers symbol rigidity as a corollary.

## Remaining research targets

1. Prove or refute the budgeted pattern-envelope characterization, including
   completeness of pattern enumeration and the alphabet/coordinate embedding
   criteria.
2. Extend exact unrestricted profile computations beyond the current small
   cells, with reproducible witnesses and disconnected-set split checks.
3. Classify the phase transitions among Hamming, folded-box, Star, and hybrid
   patterns. Pairwise crossings are affine in `n-k` once a family's defect and
   collision counts are known, but these observed families are not exhaustive.
4. Prove lower bounds matching the partial-star/full-star upper bounds, or find
   non-star families that improve them. The full-star boundary count itself is
   now formalized.

## Reproducibility

The key public theorem is in `proofs/Arrangement/Capstone.lean`; its imported
boundary and charging lemmas are in
`Arrangement/ArrangementExtraconnectivity.lean` and `Arrangement/CrossTop.lean`.
Refuted historical propositions are isolated in the `refuted` subtree. Do not
cite a successful build as evidence for any computational profile value: those
require the enumerator output and its independent witness/boundary checks.
