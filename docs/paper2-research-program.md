# Paper 2: active research program

Paper 2 develops the exact extra-connectivity and extremal-defect theory for
arrangement graphs beyond the special cases already proved. This is an active
program: the large proofs and the unresolved slope problem remain in scope.

## Main proof tracks

1. **Projection-sum theorem and maximum defect at every volume.** Formalize the
   Lev–Rudnev cube order and prove their partition inequality (Theorem 2.4),
   rather than importing it as a hypothesis. Translate it to the arrangement
   defect recurrence using the injective encoding `x_p ↦ K*x_p+p` in `A(KR,K)`.
   Prove the cube-order construction attains the resulting bound for every
   dimension and volume. The existing recursion upper bound `defect_le_Fk` is
   unconditional; exact attainment is currently established for `K=2,3` and
   checked by C++ for `K≤5, R≤120`.

2. **Exact large-slack extra-connectivity through the ternary band.** Complete
   the witness and lower-bound arguments for `2^K < R ≤ 3*2^(K-1)`, including
   connectedness and exact collision count of the ternary lift, and the second
   mixed-box plateau. Keep the distinction between the binary Hamming witness
   and the ternary witness explicit.

3. **Collision optimality beyond the ternary band.** For mixed boxes with
   unequal side lengths, the maximizing orientation of a partial slice can
   differ from the cube-order orientation. The `K=3, R=14` example is a concrete
   test case for this anisotropy. Develop and prove the weighted slice-boundary
   inequality needed to track collision counts in this regime.

4. **Sub-quadratic slope stability.** Continue investigating a quantitative
   collision-versus-defect estimate for `K≥3`, with the target scale
   `mu*(K,R)=O(R/log R)` where evidence supports it. The proved quadratic bound,
   codimension-two identities, exact slice recurrences, and frozen-hull scans
   are tools for the proof, not substitutes for it. Record candidate local
   inequalities, test them with the C++ audit tools, and formalize only after
   checking their hypotheses and edge cases.

5. **Finite connectivity lower bounds.** Continue the `A(10,5)` lower-bound
   certification as an active track. The finite residual windows and spectral
   tail are documented in `docs/capstone-proof.md`; this is not being
   reclassified as a later-paper problem.

## Theorem 2.4 formalization boundary

The source is Lev and Rudnev, _Minimising the Sum of Projections of a Finite
Set_, Theorem 2.4. Their theorem is equivalent to the cube-order minimization
Theorem 2.1, so a proof of the partition inequality is itself a substantive
proof, not a short corollary. The Lean development should formalize the
recursive cube-order projection function, the algebraic redistribution lemma,
and the induction that proves the partition inequality. Any intermediate
recurrence theorem about `Fk` must be labeled as such until it is connected to
actual cube-order projection sizes.

## Current known results and open targets

- `defect_le_Fk` is proved for every `K,R`; equality is proved for all `R` at
  `K=2,3` and remains to be established in general.
- Maximum defect `E(R)` is attained exactly through `R≤3*2^(K-1)`; the top
  collision bound `Xi` is proved over this range.
- The binary-range profile and large-slack `kappa_g` theorem are proved. The
  ternary-band exact profile and connectivity theorem are active work.
- The sub-quadratic slope conjecture remains open and actively investigated. Its
  status is not inferred from small hull scans or from the fracture gap.
