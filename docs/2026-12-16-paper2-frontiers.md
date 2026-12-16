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

The best candidate is `f = R·clog₂R`: it is ℕ-valued, and its observed maximum
4/3 is the value already forced by the R = 2 example. The conjectured step is

    3 Σ b_s ≤ 2 (CL(R) − Σ CL(r_s) + Δ² − Σ Δ_s²)   for some p.

Not proved. `R lg R` and `BL` also stay within C = 2; `2E(R)` and the variant
with `R − (largest slice)` (ratio 6) do not.

### Proved: no logarithm up to the ternary band

For `R ≤ 3·2^(K−1)` and `defect S = E(R)`: `3 X(S) ≤ 2R`
(`three_mul_cross_collisions_le`, `XiTwoThirds.lean`). The arithmetic half
`3·Ξ ≤ 2R` (`three_mul_Xi_le`) uses only the standard axioms. The bound on
`X(S)` also trusts `native_decide`, inherited from `cross_collisions_le_Xi`.

## 2. Semi-cube plateaus: closed for K ≥ 2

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
`(s+1)^i s^(2−i) ≤ G n`.

## 3. `κ_25(A(10,5)) ≥ 298`

The heavy/light slice cascade is now formalized unconditionally in
`proofs/Arrangement/SliceCascade.lean` (Research library), with thresholds
`107 → 36 → 14`:

- `a72_cascade_data`: `|F| ≤ 13` in `A(7,2)` leaves complement `≤ 1`,
  `10|R| ≤ |F|`;
- `a83_cascade_data`: `|F| ≤ 35` in `A(8,3)` leaves complement `≤ 3`,
  `32|R| ≤ 3|F|`;
- `a94_cascade_data`: `|F| ≤ 106` in `A(9,4)` leaves complement `≤ 21`,
  `10|R| ≤ |F|`;
- `a105_cascade_remainder_cap`: `|F| ≤ 297` in `A(10,5)` leaves a component
  with complement `≤ 60`.

Thus `kappa25_A105_ge_298_of_profile_window` reduces
`κ_25(A(10,5)) ≥ 298` to `Φ_{10,5}(r) ≥ 298` on `26 ≤ r ≤ 60`. The `R = 26`
residual and the remaining window values are still open.
