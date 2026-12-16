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

## 2. Semi-cube plateaus

`M = (s+1)^i s^(K−i)`, `0 ≤ d < s`.

Proved in Lean (`SemicubePlateau.lean`, in `Claims`):

- `σ_K(M−d) = σ_K(M)`;
- `C_max(K, M−d) ≥ (K−1) d` (punctured boxes).

Also proved (`MixedBoxErase.lean`, the other session):
`cross_collisions (poolBox Pbox \ T) ≤ |T| (K−1)`. So a punctured semi-cube box
has exactly `(K−1) d` collisions, and the only open part is that every
maximum-defect set of that volume lies in such a box. Companion probe notes are
in `2026-12-16-paper2-frontier-probes.md`.

Conjectured: equality, `C_max(K, M−d) = (K−1) d` for `K ≥ 2`.

- `src/cmax_exact.cpp table 3 14 66` agrees at every semi-cube (M = 18, 27, 36,
  48, 64; width 4 at 64).
- **Reduction (paper argument, not formalized), K ≥ 3.** It suffices that every
  Theorem 2.4 equality list `A + Σ σ_{K−1}(a) = σ_K(M−d)` has exactly
  `l ∈ {s, s+1}` positive parts and `M/l − d ≤ A ≤ M/l`. Then `l·A ≥ M−d` and
  `d < l` force `A = M/l`, so the pool is a closed semi-cube of one dimension
  less, hence a box by the `d = 0` case, and the set lies in an `M`-point box.
  Inside such a box only removed points are reached from two directions, so
  `X ≤ (K−1) d`.
- `semicube_rigidity_check 6 700` (K = 3..6): no exception in 304 equality
  cases. The list condition is **false for K = 2**
  (`semicube_rigidity_check 2 400 2`: a line of 3 points has the projection sum
  of an L). That does not block K ≥ 3: the `d = 0` case in two dimensions
  follows directly from `r + c = σ_2(M)` and `rc ≥ M`. The K = 2 plateau itself
  needs its own argument.
- **Plateau consequence.** At large slack `Φ(M−d) = Φ(M) + dK − C_max(M−d)`
  (with `C_max(M) = 0` from the `d = 0` case), so the list lemma gives the
  profile plateau `Φ(M−d) = Φ(M) + d`. The `κ` plateau
  `κ_{M−s} = … = κ_{M−1} = |∂B_M|` needs a second step, not proved: a bridge
  from `κ_g` to the minimum of `Φ` over volumes above `g` at these `g`. The
  ternary proof of that step is specific to its band.

## 3. `κ_25(A(10,5)) ≥ 298`

Not worked on. The state is as in `docs/capstone-proof.md`: residual states at
`R = 26` and the component volumes up to 15120 are still open.
