# Paper 2 frontiers: status (2026-12-16)

For folding into `paper2/sections/06-frontiers.tex` and `04`/`05`.

## 1. Dimension-uniform slope

- `src/uniform_slope_search.cpp` (local search, K = 3..20, R = 8..64, one seed,
  small symbol pools): the largest `2X / (R log2(R+1) + Δ²)` found was 0.834 and
  it is flat in K at R = 8; at R = 32 it is still rising slowly at K = 16. The
  largest `X / (R Δ)` found was 0.53. These are short-search lower bounds on the
  supremum.
- Conjecture: `2X ≤ R log2(R+1) + Δ²`. Not proved.
- **What it would give.** With `X ≤ R² − R` it yields uniform `μ* = O(R log R)`.
  It yields `O(R)` only where small positive deficits are excluded, for example
  `R = 2^d` through the fracture gap (`Δ ≥ d−1`). It does not yield uniform
  `O(R)` at general R. The stronger `X ≤ C R Δ` for `Δ ≥ 1` would.

### One-slice step (tested, not proved)

`src/slice_step_search.cpp` (`800 1` / `4000 2`), R = 2..64. With `b_s` the
slice-boundary terms of `cross_collisions_slice_recurrence` along coordinate p,
and f any function with f(1) = 0, the step

    2 Σ b_s ≤ C (f(R) − Σ f(r_s) + Δ² − Σ Δ_s²)   for some p

telescopes to `2X ≤ C (f(R) + Δ²)`: `Δ² ≥ Σ Δ_s²` because
`sigma_deficit_decomposition` gives `Δ ≥ Σ Δ_s`, and singletons have
`X = Δ = 0`.

**C = 1 is false** (an earlier version of this note said otherwise; its search
started at R = 8). `{(0,1,2), (3,4,2)}` has K = 3, R = 2, Δ = 1, X = 2, so
`2X = 4 > 2 lg 2 + 1 = 3`.

Largest ratios seen (exhaustive for K·R ≤ 12, otherwise hill-climbed and seeded
with box-plus-one-point sets, so lower bounds there). `BL` is `sum_bit_length`,
`CL` is `R·clog₂R`; their columns come from one `800 1` run.

| quantity               | R lg R | 2E(R) | BL(R) | CL(R) |
| ---------------------- | ------ | ----- | ----- | ----- |
| global `2X / (f + Δ²)` | 1.37   | 1.50  | 2.0   | 1.33  |
| step, best p           | 1.67   | 3.0   | 2.0   | 1.33  |

**Superseded:** the single-star family below refutes the step form of this 4/3
candidate. The global form is still open.

The best candidate was `f = R·clog₂R`: it is ℕ-valued, and its observed maximum
4/3 is the value already forced by the R = 2 example. The conjectured step is

    3 Σ b_s ≤ 2 (CL(R) − Σ CL(r_s) + Δ² − Σ Δ_s²)   for some p.

Not proved. `R lg R` and `BL` also stay within C = 2; `2E(R)` and the variant
with `R − (largest slice)` (ratio 6) do not.

### Coordinate-summed variant (search evidence only)

For each active coordinate `p`, let `B_p = Σ_s b_s^(p)` and let `D_{p,s}` be the
child σ-deficit. The recurrence search now records the ratio of sums

    2 Σ_p B_p / Σ_p (f(R) − Σ_s f(r_{p,s}) + Δ² − Σ_s D_{p,s}²),

where `p` ranges over nonconstant coordinates. The counting identity behind this
diagnostic is `Σ_p B_p = Σ_{z outside S, mult(z)≥2} mult(z)`: an exterior vertex
reached in `c` coordinate directions contributes once for each of its `c`
directions. Hence `X ≤ Σ_p B_p ≤ 2X`. Averaging avoids choosing one coordinate
first, but does not prove the potential inequality.

The extended probe (`slice_step_search 800 1/2`, including non-power-of-two `R`
and `K=32`; see `docs/2026-12-16-coordinate-averaged-slice-probe.md`) rules out
a bounded constant for the coordinate-summed `LG`, `E` and `BL` steps (`CL`
tends to 2 on the star family and survives at constant 2). At the single-star
sizes `R=K+1`, the summed ratios grow with `K`: for `K=16,R=17` one has
`AVG_CL=10/7` and for `K=32,R=33` one has `AVG_CL=31/19`, while `AVG_LG` and
`AVG_BL` grow like `2(K-1)/log K` and `AVG_E=K-1`.

Because the single star is symmetric under all `K` coordinate directions, its
individual-coordinate ratios are all equal to the averaged ratio:
`STEP_* = AVG_*` on this family. Hence the same family refutes the surviving
best-coordinate candidates as well: `STEP_LG <= 2`, `STEP_BL <= 2`, and
`STEP_CL <= 4/3` are false (the `K=32,R=33` star gives `STEP_LG=9.590`,
`STEP_BL=10.333`, `STEP_CL=31/19`). The candidates `STEP_CL <= 2` and
`AVG_CL <= 2` were not crossed on the tested range, but that is evidence only,
not a proof; pigeonhole over an average does not supply the one-slice step.
Non-power-of-two composite sizes `18=9+9` and `34=17+17` showed no new
inflation. The global `ALL_CL` ratio still has maximum `4/3` at `K=2,R=2` on
this search, but that is evidence only; global `ALL_LG=1` is already refuted at
`K=2,R=3` (`X=6, Δ=2`).

### Proved: no logarithm up to the ternary band

For `R ≤ 3·2^(K−1)` and `defect S = E(R)`: `3 X(S) ≤ 2R`
(`three_mul_cross_collisions_le`, `XiTwoThirds.lean`). The arithmetic half
`3·Ξ ≤ 2R` (`three_mul_Xi_le`) uses only the standard axioms, and a
`#print axioms` check on both `three_mul_Xi_le` and
`three_mul_cross_collisions_le` reports only
`[propext, Classical.choice, Quot.sound]`; the `native_decide` examples
elsewhere in `MaxDefectCollisions` are not in this dependency chain and
`CollisionBoundClosed.lean` itself has no `native_decide`.

## 2. Semi-cube plateaus: closed for K ≥ 3 (K = 2 for sizes ≤ `G n`)

`M = (s+1)^i s^(K−i)`, `0 ≤ i < K`, `0 ≤ d < s`.

Proved in Lean, with wrappers in `Claims`:

- `σ_K(M−d) = σ_K(M)` (`SemicubePlateau.lean`);
- the Theorem 2.4 equality list has `l ∈ {s, s+1}` parts and `l·A = M`
  (`list_rigidity`, `SemicubeList.lean`);
- a maximum-defect set of volume `M−d` lies in a disjoint-pool box of size `M`,
  so `C_max(K, M−d) = (K−1) d` (`SemicubeBox.lean`);
- for `m ≥ (MK)^4`: `Φ(M−d) = Φ(M) + d`, and `κ_g(A(K+m,K)) = (m+1) σ_K(M) − MK`
  for every `M−s ≤ g < M` (`SemicubeKappa.lean`).

The list argument needs K ≥ 3: with `d > 0` it is false for K = 2
(`semicube_rigidity_check 2 400 2`). The K = 2 plateau follows instead from the
exact formula (`kappa_two_semicube_plateau`, `SemicubeKappaTwo.lean`), for
`(s+1)^i s^(2−i) ≤ G n`, where `G n = ⌊n²/4⌋` (`HullK2Arith.lean`).

## 3. `κ_25(A(10,5)) ≥ 298`

The heavy/light slice cascade is now formalized unconditionally in
`proofs/Arrangement/SliceCascade.lean` (Proofs library), with heavy thresholds
`14 → 36 → 107` as the cascade rises in dimension:

- `a72_cascade_data`: `|F| ≤ 13` in `A(7,2)` leaves complement `≤ 1`,
  `10|R| ≤ |F|`;
- `a83_cascade_data`: `|F| ≤ 35` in `A(8,3)` leaves complement `≤ 3`,
  `32|R| ≤ 3|F|`;
- `a94_cascade_data`: `|F| ≤ 106` in `A(9,4)` leaves complement `≤ 21`,
  `10|R| ≤ |F|`;
- `a105_cascade_remainder_cap`: `|F| ≤ 297` in `A(10,5)` leaves a component with
  complement `≤ 60`.

Thus `kappa25_A105_ge_298_of_profile_window` reduces `κ_25(A(10,5)) ≥ 298` to
`Φ_{10,5}(r) ≥ 298` on `26 ≤ r ≤ 60`. The exact two-branch identity
(`plainBoundListFull_eq_two_branch`) and the pruned walk in
`A105BootstrapWalk.lean` certify `Φ_{8,3}(r) ≥ 45`, `Φ_{9,4}(r) ≥ 170` on
`27..60`, and `Φ_{10,5}(r) ≥ 298` on `33..60`; hence
`kappa25_A105_ge_298_of_window_26_32` leaves only `26 ≤ r ≤ 32` open. The
independent C++ chain in `src/a105_window_states.cpp` gives the sharper
unformalized arithmetic bound `Φ_{9,4}(q) ≥ 173` on `27..60`. With local-search
upper bounds for `A(9,4)` still leaving `468` states open on `26..30`, those
five volumes cannot be closed by improving the `A(9,4)` table alone; `31..32`
may still close with sharper `A(9,4)` bounds below `27`. A seeded
2,000-iteration local search found the Hamming-ball boundary for each
`R=26..32`, and best-found boundaries `336,364,360,375,...,603` for `R=33..60`;
none was below 298. These are heuristic upper bounds only and do not establish
profile lower bounds.

## 4. General finite-alphabet capstone

The general goal is to determine `Φ_{n,K}(R)` and `κ_g(A(n,K))` when injectivity
couples coordinates. For `d=min(K,n−K)` and `g+1≤2^d`, the Hamming-ball upper
bound `κ_g(A(n,K)) ≤ min_{g+1≤r≤2^d} H_{n,K}(r)` is proved for every `K≥3`
(`GeneralKappaUpper.lean`), and `K=2` is exact. The literal equality
`GeneralKappaConjecture` is false for `K≥6`: at `(11,6,30)` the full star gives
a valid 30-extra cut of size `450 < 476 = min(H(31), H(32))`
(`StarPhaseTransition.lean`). The open problem is now the Hamming–star–box lower
envelope / critical slack threshold, with pure Hamming optimality open for
`3≤K≤5`; `A(10,5)` (`298` versus star `300`) is the critical benchmark.
