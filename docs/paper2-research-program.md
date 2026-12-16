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
   dimension and volume. **Done in Lean:** `T24_all`, `Fk_eq_cube`, and
   `maxRealizedDefect_eq_cube` are proved for all `K,R ≥ 1` in `Proofs`
   (`LevRudnevThm24.lean`, `LevRudnevAttain.lean`), with `Claims` wrappers and
   `ProofAudit` checks.

2. **Exact large-slack extra-connectivity through the ternary band.** Complete
   the witness and lower-bound arguments for `2^K < R ≤ 3*2^(K-1)`, including
   connectedness and exact collision count of the ternary lift, and the second
   mixed-box plateau. **Done in Lean:** `exists_ternary_lift_strong`,
   `kappa_ternary_range_closed`, and `kappa_ternary_plateau` are proved for all
   `K ≥ 3` (`KappaTernaryClosed.lean`), with `Claims` wrappers and `ProofAudit`
   checks. Keep the distinction between the binary Hamming witness and the
   ternary witness explicit.

3. **Collision optimality beyond the ternary band.** For mixed boxes with
   unequal side lengths, the maximizing orientation of a partial slice can
   differ from the cube-order orientation. The `K=3, R=14` example is a concrete
   test case for this anisotropy. **Proved in Lean:** the exact mixed-box fiber
   identity `mixed_box_fiber_exact` (`MixedBoxFiberExact.lean`), with a `Claims`
   wrapper and `ProofAudit` check. Global `C_max(K,R)` for arbitrary
   `R > 3*2^(K-1)` remains open.

4. **Sub-quadratic slope stability.** **Proved in Lean:**
   `slopeThreshold_power_two` gives
   `mu*(K,2^d) ≤ ceil((4^d-2^d)/(d-1)) = O(R^2/log R)`, and
   `LevRudnevSlope.lean` proves the fixed-`K` bounds `2X ≤ (Σ_p |π_p|)^2`,
   `mu* = Ω(R/K)` and `mu* = O(R^(2-2/K))`. Note that `O(R/log R)` cannot hold
   at fixed `K`; it can only hold in a regime such as `K` growing with `log R`.
   Closing the gap between `R/K` and `R^(2-2/K)` for fixed `K ≥ 3`, and finding
   a uniform-in-`K` bound, remain open. Record candidate local inequalities,
   test them with the C++ audit tools, and formalize only after checking their
   hypotheses and edge cases.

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

- `defect_le_Fk` is proved for every `K,R`; equality `Fk K R = cube K R` and
  all-K attainment `maxRealizedDefect_eq_cube` are now proved for every
  `K,R ≥ 1` (including `K=4` and all `K>4`).
- Maximum defect `E(R)` is attained exactly through `R≤3*2^(K-1)`; the top
  collision bound `Xi` is proved over this range.
- The binary-range profile and large-slack `kappa_g` theorem are proved. The
  ternary-band exact profile, connectedness/collision of the ternary lift, and
  second plateau are also proved in Lean for every `K≥3`.
- The exact mixed-box fiber identity is proved in Lean; global collision
  optimality beyond the ternary band remains open.
- The sub-quadratic slope bounds above are proved in Lean. The sharper fixed-`K`
  target `O(R)` (equivalently closing `R/K` to `R^(2-2/K)`) and any
  uniform-in-`K` bound remain open and are not inferred from small hull scans.
