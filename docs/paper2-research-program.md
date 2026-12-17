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

   **Semi-cube plateaus are closed for all `K ≥ 2`:** `SemicubeKappa.lean`
   proves the plateau for `K ≥ 3` at large slack, using `SemicubeList`,
   `SemicubeBox`, and the erasure bound; `SemicubeKappaTwo.lean` handles `K=2`
   separately. The remaining global collision question is the orientation of
   partial slices on unequal-side mixed boxes above the ternary range.

4. **Slope stability: linear upper bound for every fixed `K`.** The
   coordinate-summed one-slice diagnostic was refuted as a bounded-constant
   route: single-star sets at `R=K+1` make the averaged `CL` ratio grow (`10/7`
   at `K=16`, `31/19` at `K=32`); see
   `docs/2026-12-16-coordinate-averaged-slice-probe.md`. **Proved in Lean**
   (`LevRudnevSlopeLinear.lean`): every pair of coordinates satisfies
   `I_pq(W) ≤ 4|W| + Δ²`, where `Δ = U(W) - σ_K(|W|)` (`overlap_le`), so
   `2X ≤ K(K-1)(4R + Δ²)` and `mu*(K,R) ≤ ceil(K(K-1)(4R + cube(K,R))/2)`
   (`slope_linear_upper_bound`). Lean proves the matching linear lower bound at
   every sufficiently large volume: for `K ≥ 2` and `R > (K·2^K)^K`,
   `R ≤ 2K·mu*(K,R)` (`slope_linear_lower_bound`, `LevRudnevSlopeSharp.lean`).
   Thus `mu* = Θ_K(R)` for every fixed `K` is now unconditional in Lean. Also
   `C_max(K,R)` at maximum defect is `O_K(R)`: `C_max ≤ 2(K²−K)R`
   (`collisionMax_top_le_linear`). In the binary range,
   `slopeThreshold_power_two` (`mu*(K,2^d) = O(R^2/log R)`, no `K`-dependence)
   is stronger than the new bound when `K^3` is large against `R/log R`. The
   proof slices down to two coordinates and uses that the child deficits in
   `sigma_deficit_decomposition` sum to at most `Δ`. The constants are far apart
   (`R/K` against about `K³R/2`). The unified two-regime scale for the diagonal
   threshold remains a target:

   ```text
   mu_diag(K,R) = ceil((R^2 - R - C_max(K,R)) / cube(K,R))
                = Theta(R / min(K, log_2 R)),
   ```

   It is not a Lean theorem: the uniform-in-`K` bound now available is `O(K³R)`,
   and `C_max(K,R)` is not determined globally. Observed, not proved:
   `C_max(K,R) < σ_K(R)` for `K = 2,3,4`, `R ≤ 40` (`src/cmax_exact.cpp`). The
   bounds are exposed in `Claims` and audited.

5. **Finite connectivity lower bounds.** Continue the `A(10,5)` lower-bound
   certification as an active track. The unconditional cascade in
   `SliceCascade.lean` (`a105_cascade_remainder_cap`,
   `kappa25_A105_ge_298_of_profile_window`) reduces `κ₂₅(A(10,5)) ≥ 298` to
   profile bounds on the surviving window `26 ≤ r ≤ 60`. The exact two-branch
   formula for the plain recursion (`plainBoundListFull_eq_two_branch`) and the
   pruned slice-shape walk in `A105BootstrapWalk.lean` formally certify
   `Φ_{8,3}(r) ≥ 45` and `Φ_{9,4}(r) ≥ 170` on `27≤r≤60`, and
   `Φ_{10,5}(r) ≥ 298` on `33≤r≤60`. Thus
   `kappa25_A105_ge_298_of_window_26_32` reduces the benchmark to
   `r=26..32`. An independent bottom-up C++ chain gives the sharper arithmetic
   bound `Φ_{9,4}(q) ≥ 173` on `27≤q≤60`, not formalized in Lean;
   local-search upper bounds for `A(9,4)` still leave `468` states on
   `r=26..30`, which require a finer coupled slice state, while `r=31..32` may
   close with sharper `A(9,4)` bounds below `27`. See `docs/capstone-proof.md`;
   this is not being reclassified as a later-paper problem.

6. **General finite-alphabet Hamming--Star envelope.** Beyond the `A(10,5)`
   benchmark, the program target is a general theorem for `Φ_{n,K}(R)` and
   `κ_g(A(n,K))` when injectivity couples coordinates (`n<KR`). Paper 2 now
   states the Hamming--Star envelope problem. The Hamming-ball upper bound
   `κ_g ≤ min H_{n,K}(r)` is proved for all `K≥3` (`GeneralKappaUpper.lean`),
   and `K=2` is exact, but the literal equality conjecture is false for `K≥6`:
   at `(11,6,30)` the full star gives a 30-extra cut of size `450 < 476`
   (`StarPhaseTransition.lean`). The open problem is the lower envelope and
   critical-slack threshold `m_crit(K,g)`; pure Hamming optimality remains open
   for `3≤K≤5`, with `A(10,5)` (`298` versus star `300`) the benchmark. A
   generic PMC conditional-diagnosability bridge from `κ_g` is formalized in
   `Arrangement/DiagnosabilityBridge.lean` (Proofs library): the exact formula
   `κ_g+g` follows from the connectivity of `V \ N[S]` for the single attaining
   witness `S` (`r* = g+1`), and is wired to `ArrVertex n K` via the
   Hamming-ball far region. It is instantiated concretely at `A(4,3)`
   (`exact_gExtraDiagnosability_A_4_3`), and combining it with the
   unconditional binary-range `κ_g` theorem yields the infinite family
   `t̃_g(A(n,k)) = κ_g(A(n,k)) + g` for all non-plateau `g + 1 ≤ 2^k`
   (`g + 1 ≠ 2^k - 1`) at large slack and vertex count
   (`exact_diagnosability_binary_nonplateau`, including arbitrarily large `g`
   and `g = 2^k - 1`).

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
- The exact mixed-box fiber identity is proved in Lean, together with the
  erasure bound `cross_collisions (poolBox Pbox \ T) ≤ |T|(K−1)`
  (`cross_collisions_erase_poolBox_le`). Global collision optimality beyond the
  ternary band remains open.
- The fixed-`K` two-sided linear bound `mu* = Θ_K(R)` is proved in Lean
  (`slope_linear_upper_bound`, `slope_linear_lower_bound`), as is the linear
  top-collision bound `C_max ≤ 2(K²−K)R` and the exact profile at linear slack
  `n ≥ max(KR, K−1+ceil(K(K−1)(4R+cube)/2))` (`exact_profile_linear_slack`).
  Sharp constants and the sharp uniform-in-`K` scale remain open.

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
checks). Dividing this explicit sandwich by `n=K+m` gives the manuscript
corollary `κ_g(A(n,K))/n → σ_K(g+1)` for each fixed `K ≥ 3` and `g ≥ 0`. There
is no separate Lean declaration for the limit notation; its proof is the
two-line squeeze from the audited inequalities. This is a leading-coefficient
theorem, not an exact formula for finite slack.

## Finite-alphabet theory remains a separate active problem

The all-volume cube-order result applies to the frozen alphabet `A(KR,K)`; it
does not yield an exact profile for `A(n,K)` when `n<KR`. The latter requires a
theory of partial-permutation shadows or a compression that preserves
injectivity and controls root-fiber intersections. The exact slice recurrences
and `mixed_box_fiber_exact` provide local state equations, including weighted
side lengths, but no global finite-alphabet extremal theorem follows yet. The
`A(10,5)` lower-bound certification is a concrete small-alphabet problem and
continues in parallel rather than waiting for that general theory.
