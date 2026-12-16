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
   `mu* = Ω(R/K)` and `mu* = O(R^(2-2/K))` (exposed in `Claims` and audited).
   The unified two-regime scale for the diagonal threshold is the target

   ```text
   mu_diag(K,R) = ceil((R^2 - R - C_max(K,R)) / cube(K,R))
                = Theta(R / min(K, log_2 R)),
   ```

   which reconciles `Theta(R / log_2 R)` in the binary/ternary range
   (`R ≤ 3·2^(K-1)`, where `C_max` is bounded by `Xi`) with `Theta(R / K)` for
   fixed `K` as `R -> infinity`. This formula is a research target, not a Lean
   theorem: `C_max(K,R)` is not determined globally. Closing the gap between
   `R/K` and `R^(2-2/K)` for fixed `K ≥ 3`, and finding a uniform-in-`K` bound,
   remain open. Record candidate local inequalities, test them with the C++
   audit tools, and formalize only after checking their hypotheses and edge
   cases.
   Only small deficits block `O(R)`: when `σ_K(R)^2 ≤ R Δ`,
   `collisionMax_le_of_large_deficit` gives `C_d/Δ = O(K R)`. Observed, not
   proved: `C_max(K,R) < σ_K(R)` for `K = 2,3,4`, `R ≤ 40`
   (`src/cmax_exact.cpp`).
   The all-volume slice identity
   `sigma_deficit_decomposition` now writes
   `U(S)-σ_{K}(R)` as pool excess, the nonnegative Theorem 2.4 partition
   slack, and the sum of child `σ`-deficits. This identifies the remaining
   task more precisely: bound the cross-slice overlap in the exact `X`-slice
   recurrence by those same terms when `0 < Δ < σ_K(R)^2/R`. No such local
   inequality is proved yet; begin with `K=3` and check candidate bounds before
   formalizing them.

5. **Finite connectivity lower bounds.** Continue the `A(10,5)` lower-bound
   certification as an active track. The finite residual windows and spectral
   tail are documented in `docs/capstone-proof.md`; this is not being
   reclassified as a later-paper problem.

## Theorem 2.4 and all-volume attainment: completed

The source is Lev and Rudnev, _Minimising the Sum of Projections of a Finite
Set_, Theorems 2.1 and 2.4. Their partition inequality is equivalent to the
cube-order minimization theorem, so this was a substantive proof rather than a
short imported corollary. The Lean development now formalizes the recursive
cube-order projection function, the redistribution inequality, its induction,
and the realization of the initial segments as arrangement-graph families. The
unconditional results are `T24_all`, `Fk_eq_cube`, and
`maxRealizedDefect_eq_cube`, exposed through `Claims` and checked by
`ProofAudit`. There is no remaining conditional hypothesis in this spine.

## Current known results and open targets

- `defect_le_Fk` is proved for every `K,R`; equality `Fk K R = cube K R` and
  all-K attainment `maxRealizedDefect_eq_cube` are now proved for every
  `K,R ≥ 1` (including `K=4` and all `K>4`).
- Maximum defect `E(R)` is attained exactly through `R≤3*2^(K-1)`; the top
  collision bound `Xi` is proved over this range. The bridge corollary
  `sigma K R + E_seq R = K*R ↔ R ≤ 3*2^(K-1)` is exposed in `Claims` as
  `sigma_add_E_seq_eq_mul_iff` and audited.
- The binary-range profile and large-slack `kappa_g` theorem are proved. The
  ternary-band exact profile, connectedness/collision of the ternary lift, and
  second plateau are also proved in Lean for every `K≥3`.
- The exact mixed-box fiber identity is proved in Lean; global collision
  optimality beyond the ternary band remains open.
- The sub-quadratic slope bounds above are proved in Lean. The sharper fixed-`K`
  target `O(R)` (equivalently closing `R/K` to `R^(2-2/K)`) and any
  uniform-in-`K` bound remain open and are not inferred from small hull scans.

## All-`g` large-slack leading coefficient: proved

The completed cube-order theorem gave a direct capstone using `Fam_all`,
`FreshSymbolCut`, and `BaseConnectivity`. For fixed `K ≥ 3` and `g ≥ 0`, put
`A=g+1`, `B₀=KA`, `M=floor(B₀²/4)`, and `kappaError K g = M(M+K)`. For slack
`m ≥ B₀^4` (`B₀=KA`),

```text
(m+1) σ_K(A) - kappaError K g ≤ κ_g(A(K+m,K))
                               ≤ (m+1) σ_K(A) - AK.
```

This is `kappa_all_g_sandwich` in `KappaAllG.lean` (now promoted to `Proofs`,
with `Claims` wrappers `sigma_mono` and `kappa_all_g_sandwich`, and `ProofAudit`
checks). Hence `κ_g(A(n,K))/n → σ_K(g+1)` for each fixed `K ≥ 3` and `g ≥ 0`
(the limit itself is a paper-level remark, not a separate Lean statement). It is
a leading-coefficient theorem, not an exact formula for finite slack.

## Finite-alphabet theory remains a separate active problem

The all-volume cube-order result applies to the frozen alphabet `A(KR,K)`; it
does not yield an exact profile for `A(n,K)` when `n<KR`. The latter requires a
theory of partial-permutation shadows or a compression that preserves
injectivity and controls root-fiber intersections. The exact slice recurrences
and `mixed_box_fiber_exact` provide local state equations, including weighted
side lengths, but no global finite-alphabet extremal theorem follows yet. The
`A(10,5)` lower-bound certification is a concrete small-alphabet problem and
continues in parallel rather than waiting for that general theory.
