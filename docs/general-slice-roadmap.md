# Roadmap: from the `A(10,5), R=26` capstone to a parameterized theorem

Status 2026-12-14. The current capstone instance has only the upper bound
\(\Phi\_{10,5}(26)\le298\) proved; the matching lower bound is the open goal
(see [`lean-proof-status.md`](lean-proof-status.md)). This note separates what
is already parameterized from what is specialized, states the general theorem
schema, and records the proof path and formalization milestones.

## General target

Write \(A(n,k)\) for the arrangement/Hamming graph of injective length-\(k\)
words over \(n\) symbols, with \(m=n-k\), and let

```text
Phi_{m,k}(R) = min { |N(S)| : S subset A(m+k,k), |S|=R }.
```

The general target is a theorem of the form

```text
for every (m,k,R,T) satisfying a finite local certificate,
Phi_{m,k}(R) = T.
```

The `A(10,5), R=26` capstone is the target certificate instance
`(m,k,R,T) = (5,5,26,298)`. A full uniform formula for every `(m,k,R)` would be
stronger still: it would require symbolic local bounds for all `(m,k)` and a
uniform state-closure argument, not just a parameterized certificate checker.

## What is already general

| Ingredient                                                  | Current status                                                                                         | Parameterization                                                               |
| ----------------------------------------------------------- | ------------------------------------------------------------------------------------------------------ | ------------------------------------------------------------------------------ |
| Slice identity `\|N(S)\| = (m+1)P - R + sum_i \|dQ_i \ P\|` | Proved mathematically; Python check `check_slice_identity.py`; not yet in Lean                         | General `m,k,R`                                                                |
| Plain recursion `L_{m,k}(R)`                                | General code `slice_induction_bound.make_bounds(m,k,Rmax)`                                             | General `m,k,R`                                                                |
| Incidence allocation                                        | General formula; Lean arithmetic theorem `sum_slice_residual_lower_bound`                              | General finite slice family                                                    |
| Degree absorption cap                                       | General code `degree_augmented_slice_lower_bound(m,k,R,part,terms,P,...)`                              | General `m,k,R`, root degree `delta`                                           |
| Rooted layer inequality                                     | Parameterized by layer data and `B_min`; certificates currently tabulated for fixed levels             | Needs general `RootedLayerData(n,k)` or symbolic formulas                      |
| Outward `H`-boundary LP                                     | LP template parameterized by low/high counts and degrees; concrete tables fixed for `A(9,4)`, `A(8,3)` | Needs general certificate predicate and parametric layer structure             |
| Extra-word symbol budget                                    | Same DP pattern; constants `m` and `m+1` in general                                                    | Source correction is general: `M0=max(0,min(r,m)-1)`, `M1=max(0,min(r,m+1)-1)` |
| State closure                                               | Evaluated at `(m,k,R)=(5,5,26)` with target 298                                                        | Needs certificate record parameterized by `(m,k,R,T)`                          |
| Binary-box case                                             | General box-shadow formula; edge-isoperimetric estimate currently small-cube                           | Needs general cube edge-isoperimetric lemma `E_k(t)`                           |
| Hamming-ball witness                                        | General Lean theorem `arrangement_boundary_sandwich`; exact witness `hamming_witness`                  | General on embedding range                                                     |

The genuinely fixed constants in the current proof are therefore the rooted
layer data, the `H`-boundary dual tables, the particular state list at
`A(10,5),R=26`, and the explicit small-cube bounds. The arithmetic framework is
already reusable.

## General theorem schema

Define a **local rooted certificate** for level `A(n,k)` to consist of:

1. the root-distance layer sizes and degeneracy facts;
2. lower bounds on the number of layer-3 neighbours of layer-2 vertices;
3. the shadow/codegree constants;
4. the exceptional swap or outside-root case data;
5. a dual-feasible table `h_{n,k}(t)` for outward `H`-boundary vertices.

If these data satisfy the finite predicate `LocalCert(n,k)`, then the rooted
layering argument proves a function `G_{n,k}(a,d)` with:

```text
for every Q subset A(n,k) with |Q|=a and maximum internal degree d,
|dQ| >= G_{n,k}(a,d).
```

Now define a **state certificate** `StateCert(m,k,R,T)` to consist of:

1. for every size `a <= verts(m+k-1,k-1)`, a lower bound `L(a)` proved either by
   recurrence or by a supplied certificate;
2. for every partition `lambda` of `R` and projection size `P`, a lower bound
   `B_{lambda,P}` obtained by the exact incidence allocation, rooted bound,
   degree absorption, global maximum-degree bound, and source-corrected
   extra-word budget;
3. a finite proof that either `B_{lambda,P} >= T` for every feasible
   `(lambda,P)`, or each exceptional state has a separate closure proof.

Then the general slicing theorem has the form

```text
theorem slice_lower_bound_of_cert
    (hLocal : LocalCert(m+k-1,k-1))
    (hState : StateCert(m,k,R,T)) :
    Phi_{m,k}(R) >= T.
```

Exactness adds the Hamming-ball (or other) witness:

```text
theorem exact_profile_of_cert
    (hLocal : LocalCert(m+k-1,k-1))
    (hState : StateCert(m,k,R,T))
    (W : Finset (ArrVertex (m+k) k), |W|=R, external_neighbors W = T) :
    Phi_{m,k}(R) = T.
```

For `A(10,5), R=26, T=298`, the required witness is the Hamming-ball
construction already formalized generally by `hamming_witness` on its embedding
range, which gives the upper bound. The candidate state certificate for the
lower bound is `combined_slice_residue.py` plus the `(16,10), P=16` closure; it
is not yet a complete certificate, since no formal bridge bounds actual sets in
the other states by that evaluator.

## Branches of mathematics and where they converge

```text
combinatorial slicing/double counting
        |
        +--> exact slice identity --> plain recursion --+
        |                                               |
local graph layers/codegrees --> rooted inequalities --+--> state bounds
        |                                               |       |
LP duality / rational certificates --> h tables -------+       |
        |                                                       |
small-cube / cube edge-isoperimetric bounds --> box closure ---+
                                                                |
extra-word symbol budget ---------------------------------------+
                                                                |
finite state certificate + Hamming witness ---------------------+
                                                                v
                                               exact profile theorem
```

The branches converge at two points:

1. **Arithmetic convergence:** slice identity, rooted bounds, LP tables,
   absorption caps, and extra-word budget all feed the single state-bound
   formula `B_{lambda,P}`.
2. **Extremal convergence:** the universal lower bound from state certificates
   and the constructive upper bound from the Hamming witness meet at the same
   integer `T`.

## Formalization phases and estimated size

1. **General slice definitions and identity** — define coordinate slices,
   projection union, and prove the exact slice identity in Lean. Estimated 10–15
   lemmas.
2. **General incidence arithmetic** — extend the existing
   `SliceArithmeticResearch.lean` to the full state-bound formula and
   source-corrected budget. Estimated 15–20 lemmas.
3. **Rooted local certificate abstraction** — define `LocalCert`, prove the
   generic rooted bound from it, and formalize the swap/outside cases. Estimated
   20–30 lemmas.
4. **LP certificate checker** — exact rational dual inequalities and the
   graph-to-relaxation feasibility lemma, generic over the LP template.
   Estimated 15–25 lemmas.
5. **State certificate and closure** — prove `slice_lower_bound_of_cert`;
   packages the finite state enumeration as a kernel-checked certificate rather
   than manually proving thousands of states. Estimated 15–25 lemmas.
6. **Cube edge-isoperimetric bound** — prove the `Q_4` six-vertex edge bound
   and, for generalization, the recursive cube bound `E_k(t)`. Estimated 8–15
   lemmas.
7. **Final assembly** — combine with the existing general witness theorem and
   `ProofAudit`. Estimated 5–10 lemmas.

Total formalization estimate: roughly **90–140 Lean lemmas/definitions**, of
which the repository currently has a small arithmetic bridge (about 4 theorems).
The exact number depends on how much finite computation is kernel-checked versus
packaged as rational/integer certificates.

## Practical attack order

1. Formalize the slice identity and the generic state-bound theorem in Lean;
   this gives the general spine independent of any fixed `(m,k)`.
2. Define `LocalCert` and prove the rooted bound from it; then keep the
   `A(9,4)`/`A(8,3)` tables as certificate instances.
3. Package the `A(10,5), R=26` state enumeration as a `StateCert` and prove
   `Phi_{10,5}(26)=298` in Lean.
4. Generalize local layer formulas and cube bounds as far as possible (first
   fixed `m=5` across `k`, then arbitrary `m,k` where symbolic layer formulas
   can be proved).
5. Add other exact cells where the same computed lower bound meets the Hamming
   witness, turning the route into a reusable profile theorem on a growing
   family of `(m,k,R)`.

The first milestone is therefore not "formalize 30,295 states by hand"; it is
the parameterized `LocalCert`/`StateCert` theorem, with `(10,5,26,298)` as its
first target certificate.
