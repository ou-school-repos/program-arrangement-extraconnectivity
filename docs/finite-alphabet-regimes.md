# Finite-alphabet regimes, collision–defect tradeoff, and slices

Status: research note (2026-12-17). Proved statements are labelled **Lean**;
finite scans are labelled **computed** and are evidence only.

## 1. Coordinates and exact identities

For `S ⊆ A(n,K)` with `|S| = R`, put `m = n - K`, let `N(S)` be the external
vertex boundary, `U(S) = Σ_p |π_p S|` the summed coordinate projection count,
`D(S) = R K - U(S)` the projection defect, and `X(S)` the cross-collision excess
(sum over `w ∈ N(S)` of `multiplicity(w) - 1`). **Lean**
(`Arrangement.score_identity`, `Arrangement.total_coord_edges_eq`):

    |N(S)| = R K m - (m+1) D(S) - X(S).                      (1)

Equivalently, minimizing `|N(S)|` at fixed `R,K,m` maximizes the score

    score(S) = (m+1) D(S) + X(S).                           (2)

The frozen defect ceiling is `Fk K R = K R - σ_K(R)` (**Lean**
`Arrangement.defect_le_Fk`). In the ternary range `R ≤ 3·2^(K-1)`,
`Fk K R = E(R)` (**Lean** `sigma_add_E_seq_eq_mul_iff`). Define the projection
excess

    Δ(S) = Fk K R - D(S) = U(S) - σ_K(R) ≥ 0.               (3)

If `S₀` is a maximum-defect, collision-maximizing frozen candidate, then

    |N(S)| - |N(S₀)| = (m+1) Δ(S) - (X(S) - X(S₀)).         (4)

So a positive-excess competitor can only win when its collision gain exceeds
`(m+1) Δ`. This gives the **slope threshold** `μ*(K,R)` already formalized in
Lean as `Arrangement.slopeThreshold`: every lower-defect set satisfies
`X(S) ≤ X(S₀) + μ*(K,R) Δ(S)`. If `μ*(K,R) ≤ m+1`, the maximum-defect candidate
wins (`max_defect_minimizer_at_slopeThreshold`). The remaining finite-alphabet
problem is that the frozen slope can be larger than `m+1` when `n < K R`.

## 2. Regime map

Write `d = bit_length(R-1) = ⌈log₂ R⌉` (with the Lean convention at `R=1`). The
Hamming-ball witness exists under the embedding gate
`can_embed_hypercube R n K`, i.e. `d ≤ K` and `K + d ≤ n`, equivalently
`d ≤ min(K,m)`.

| Regime                              | Inequality                                                             | What is known                                                                                                                                                                                                                                 |
| ----------------------------------- | ---------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Frozen / ample alphabet             | `n ≥ K R` (`m ≥ (K-1)R`)                                               | **Lean** `frozen_hull_exact`: exact reduction to maximum score over `A(KR,K)`. **Lean** `exact_profile_linear_slack` gives the exact profile once `m+1 ≥ ((K²−K)(4R+Fk K R)+1)/2`.                                                            |
| Hamming-uncontested finite alphabet | `n < K R`, gate `d ≤ min(K,m)`, and `μ*(K,R) ≤ m+1` (or witness+slope) | **Lean** `exact_profile_of_frozen_slope` / `exact_profile_at_slopeThreshold_of_witness`: exact profile equals the chosen witness. The `A(10,5)` benchmark `R=26` (`m=5`, `H=298`, full star `=300`) sits here; the window case is still open. |
| Large-slack connectivity            | `m ≥ ((g+1)K)^4`                                                       | **Lean** `kappa_all_g_sandwich`: `κ_g` is sandwiched between the profile and the Hamming value with explicit error.                                                                                                                           |
| Star / high-collision phase         | small slack where `C(K,2)m(m+1)` beats the Hamming floor               | **Lean** `not_generalKappaConjecture`: for every `K ≥ 6` at `(n,g)=(2K,K²)` the full star wins. Base witness `(11,6,30)`: star `450 < 476 = min H`.                                                                                           |
| Open small-`K` boundary             | `K ∈ {3,4,5}`, intermediate `m`                                        | Pure Hamming optimality open; closest scanned competitors are `(10,5)` (`298` vs star `300`) and `(11,5)` (`401` vs star `420`).                                                                                                              |

For full stars at volume `R = K m + 1` (and `g = K m`), the **Lean** star
formula is

    |∂star| = C(K,2) m (m+1);    H = (K R - E(R)) m - C(R).    (5)

The finite scan `scripts/check_star_vs_hamming.py` (re-run 2026-12-17) checked
`K ≤ 40, m ≤ 400` where the Hamming gate is open and found `H ≤ star` only at
`(n,K) = (10,5)` and `(11,5)`. This is the unproved
`PaperLevel.StarVsHammingClassification` target, not a theorem.

A clean way to package the star–Hamming crossover for fixed `K,g` is

    m_crit(K,g) = least m₀ such that for all m ≥ m₀,
      min_{g+1 ≤ r ≤ 2^{min(K,m)}} H_{K+m,K}(r) ≤ C(K,2) m(m+1).   (6)

The window can be empty when `g+1 > 2^{min(K,m)}`; then no Hamming candidate
exists and the star or box class wins automatically. Including boxes, mixed
boxes, punctured boxes, and two-copy configurations in (6) gives the full
**Hamming–Star–Box lower-envelope threshold**.

## 3. Point 2: collision–defect probe

`src/arr.cpp` computes exact maximum `X(S)` for every `(R, Δ(S))` by exhaustive
subset enumeration. Reproduction:

    make bin/arr
    ./bin/arr xtable 5 3 4
    ./bin/arr xtable 6 3 4

Computed snapshots (not proofs):

- `A(5,3)`, `R ≤ 4`: at `Δ = 0` the maximum-collision sets are contained in (and
  for `R ≤ 3` anchored at) a radius-one star; e.g. `R=3, Δ=0` gives `X=1`;
  `R=4, Δ=0` gives `X=0`. At positive excess the extremizers are generally not
  stars. Selected entries:
  `(R,Δ,X) = (3,1,2), (3,2,4), (4,1,2), (4,2,3), (4,3,5), (4,4,8)`.
- `A(6,3)`, `R ≤ 4`:
  `(R,Δ,X) = (2,1,2), (3,0,1), (3,1,3), (3,2,5), (4,0,0), (4,1,3), (4,2,4), (4,3,6), (4,4,9)`.
- `A(4,2)`, `R ≤ 6`: max `X` rises to `8` at `R=4, Δ=4`; the full-grid diagonal
  bound `R(R-1)` is not reached because `n=4` does not realize the needed
  2R-symbol matching.

Interpretation:

1. At `Δ = 0`, maximum collision is attained by structured star/box families,
   with `X` small and governed by the frozen collision value `C_max`.
2. At large `Δ`, extremal `X` is a finite-alphabet distance-2 phenomenon. Any
   proof of `f(K,n,Δ)` needs **both** terms: the distance-1 fiber/clique
   collisions and the distance-2 cross terms (which have at most two common grid
   neighbors, fewer after injectivity).
3. The exact pair-counting inequality already available in the C++ spec layer is
   `X(S) ≤ #{(u,v,w) : d(u,v)=2, w ∉ S, w adjacent to u and v}` (checked in
   `collision_checks`). This is an inequality, not yet a bound in terms of `Δ`;
   the missing step is the stability/Turán count of distance-2 pairs in terms of
   root-excess `Δ`.

### Extended square_connected/open_square scans (computed)

The optimized `xtable` scan now tracks the square_connected and open_square
parts of `X` independently. Additional exact scans were run with
`./bin/arr xtable 7 3 5`, `./bin/arr xtable 6 4 5`, and
`./bin/arr xtable 6 3 6`. In all three graphs, and in the earlier `A(4,3)`,
`A(5,3)`, and `A(6,3)` scans, every tested `Δ=0` row has `maxOpenSquare = 0`.
This is computational evidence for a structural question, not a proof that every
maximum-defect set has this property.

Selected maximum-collision rows from the new scans are:

| Graph and volume | `maxX` by increasing `Δ`     | `m` |
| ---------------- | ---------------------------- | --: |
| `A(7,3)`, `R=5`  | `2, 5, 7, 9, 12, 16`         |   4 |
| `A(6,4)`, `R=5`  | `1, 4, 5, 7, 8, 11`          |   2 |
| `A(6,3)`, `R=6`  | `2, 4, 6, 8, 11, 14, 15, 18` |   3 |

The scan's per-volume slack summary computes `max_S (X(S) - (m+1) Δ(S))`
directly from the `xtable` cells. Its maxima are:

| Graph and scanned range | Maximum slack | Volumes attaining it |
| ----------------------- | ------------: | -------------------- |
| `A(4,3)`, `R≤12`        |             0 | `R=1,2,3`            |
| `A(5,3)`, `R≤7`         |             1 | `R=3,5`              |
| `A(6,3)`, `R≤6`         |             2 | `R=5,6`              |
| `A(7,3)`, `R≤5`         |             2 | `R=5`                |
| `A(6,4)`, `R≤5`         |             1 | `R=3,5`              |

In every listed volume with a `Δ=0` cell, the maximum slack is attained at
`Δ=0`; the `A(5,3)`, `R=7` scan has no `Δ=0` cell and has maximum slack `-2`.
These computations support a small-volume pattern, not a dimension-uniform
bound. The slope `m` is weaker: for example, the punctured radius-one star in
`A(10,5)` has `R=25`, `Δ=34` (`E(25)=54`), and `X=204`, so `X - m Δ = 34`. The
`A(4,3)`, `R=12` maximum-collision independent-set example has `X=24`, `Δ=20`,
and `m=1`, giving `X-mΔ=4`; it is not the boundary-minimizing complement
closure. Any proposed collision-defect inequality must state its parameter range
and account for these star and complement constructions.

For the `A(10,5)` benchmark, the exact identity (4) gives a useful calibrated
target without asserting a general collision conjecture. In the ternary range,
`|N(S)| = 5·5R - 6E(R) + 6Δ(S) - X(S)`. Thus `Φ_{10,5}(R) ≥ 298` at the
remaining volumes is equivalent to the following three inequalities for all
`R`-sets:

| `R` | `25R - 6E(R)` | Required bound      |
| --: | ------------: | ------------------- |
|  26 |           308 | `X(S) - 6Δ(S) ≤ 10` |
|  27 |           315 | `X(S) - 6Δ(S) ≤ 17` |
|  28 |           316 | `X(S) - 6Δ(S) ≤ 18` |

The cube-order Hamming witnesses have `Δ=0` and collision counts `10, 10, 8`,
respectively. These inequalities are targets equivalent to the open profile
lower bounds; the `xtable` scans above do not test `A(10,5)` at these volumes.

At `Δ=E(R)`, a useful source of examples lies in a single two-coordinate fiber
`A(m+2,2)`. If its `R` selected words use distinct first-coordinate symbols and
distinct second-coordinate symbols, and no selected word repeats a symbol, then
its collision count is `R(R-1)-|A∩B|`, where `A` and `B` are the two symbol
pools. Since their union has at most `m+2` symbols, the smallest possible
overlap is `max(0,2R-m-2)`; for `R≤m+2` this gives the fiber construction value
`R(R-1)-max(0,2R-m-2)`. The formula describes this fiber construction, not a
claim that it maximizes `X` over all sets in `A(n,K)`.

The natural conjecture to test next is a two-variable inequality

    X(S) ≤ C_max(K,R) + μ(K,R,n) Δ(S)   (or a piecewise version),   (7)

with `μ` matching the star family at small slack and `O(R)` in the frozen
regime. The Lean `slope_linear_upper_bound` gives `μ ≤ K(K-1)(4R+Δ)`-type
control and `2X ≤ K(K-1)(4R+Δ²)`, but the dimension-uniform sharp constant is
open.

### Boundary form of the collision-defect question

Write `m = n-k`, `E(R)` for the cube-order defect maximum and
`base(R) = mkR - (m+1)E(R)`. The exact identity `|N(S)| = (m+1)U - kR - X` with
`Δ = U - σ_k(R)` gives

    |N(S)| = base(R) + (m+1)Δ(S) - X(S).

So a bound `X(S) <= (m+1)Δ(S) + c` is _equivalent_ to `|N(S)| >= base(R) - c`
(no extra `Δ` term), and hence to `Φ_{n,k}(R) >= base(R) - c`. The relevant
slope is `m+1`, not `m`. The per-volume slack table above (`xtable`) measures
exactly `max(X-(m+1)Δ)`.

In every scanned volume with a `Δ=0` cell, the maximum slack is attained at
`Δ=0`, but `Δ>0` rows can tie it: in `A(6,4)`, `R=5` the folded box (`Δ=0`,
`X=1`) and the balanced 4-leaf star (`Δ=1`, `X=4`, witness
`0123,0124,0143,0523,5123`) both give slack 1 and boundary 24. `A(5,3)`, `R=7`
has no `Δ=0` cell because a 7-subset of a `2×2×2` box would be needed to reach
`D=E(7)=9`, while folded `2×2×2` boxes in `A(5,3)` hold at most 6 words; the
best is the folded `2×3×2` prefix (`Δ≥1`, boundary 17). All scans stop well
below `R = km`, so star-sized volumes (where `X - mΔ` is unbounded) and the
`A(10,5)` window are untested. Do not cite this as a conjecture until a scan or
proof reaches that regime.

## 4. Point 3: symbol-pair shifts fail unconditionally

The header `include/finite_alphabet.hpp` defines:

- `Graph::apply_symbol_transposition(S,a,b)` — global `S_n` automorphism;
- `Graph::symbol_shift(S,a,b)` — one-way shift C\_{b->a}: a word containing `b`
  but not `a` moves to its `(a b)` image unless that image is already in `S`;
  all other words stay (cardinality-preserving). An earlier version swapped in
  both directions, which is an involution and gave equal increase/decrease
  counts by symmetry;
- `Graph::guarded_b_to_a`, `Graph::push_repair_b_to_a` — the two compression
  operators from `scripts/dual_compression_check.py`.

The shift experiment is rerunnable:

    ./bin/arr shift 6 3 4 0 1
    ./bin/arr shift 7 3 2 2000 9
    ./bin/arr shift 7 4 2 1000 8

Computed results:

- **Smallest counterexample:** in `A(3,2)`, `S={01,02}` with pair `(0,1)` shifts
  to `{01,12}`; `|∂S|` increases from `2` to `3`.
- `A(6,3)`, exhaustive through `R=4` (`8,502,671` sets, `127,540,065` shifts):
  `29,043,000` increases and `29,043,000` decreases, so the effect is exactly
  balanced by symmetry; `69,454,065` equal.
- `A(7,3)`, exhaustive through `R=2` (`24,156` sets): `33,664` increases,
  `33,587` decreases.
- `A(7,4)`, exhaustive through `R=2` (`354,221` sets): `215,247` increases,
  `215,412` decreases.

Conclusion: there is **no** unconditional monotonicity theorem for the
symbol-pair shift. The productive next target is a conditional admissibility
theorem: split `S` into neither/one/both-symbol classes, count the induced edges
between them, and derive an occupation condition under which a shift conserves
or lowers `|∂S|`. Terminal configurations of admissible shifts can then be
compared with stars and boxes; failures directly identify the pool occupancy
data that a slice state must retain.

## 5. Point 4: representation theory (defer)

`A(n,K)` is the coset space `S_n / S_{n-K}`; its spectrum is studied by
Araujo–Bratten. Low-degree Fourier concentration and global hypercontractivity
on `S_n` (Ellis–Filmus–Friedgut; Keevash–Lifshitz–Long–Minzer) give junta
stability with non-effective constants and large-`n` hypotheses. Those tools are
useful for qualitative intermediate-regime structure (near-minimal sets must
look like unions of low-codimension cosets), but they do not resolve the exact
small-volume `A(10,5)` cut or the sharp `m_crit` constants. Keep this as a
literature remark and a long-term stability project, not a prerequisite for the
capstone.

## 6. Regime-aware slice recurrence

For `S ⊆ A(n,K)`, last-coordinate slices `Q_s ⊆ A(n,K-1)` (each avoiding `s`,
hence relabellable to `A(n-1,K-1)`) and pool `P = ∪_s Q_s`. **Lean**
(`slice_identity`, `defect_slice_recurrence`,
`cross_collisions_slice_recurrence`):

    |S| = Σ_s |Q_s|,
    |N(S)| = (n-K+1)|P| - |S| + Σ_s |B_s(Q_s) \ P|,          (8)
    D(S)  = (|S|-|P|) + Σ_s D(Q_s),
    X(S)  = Σ_s X(Q_s) + Σ_s |B_s(Q_s) ∩ P|.

Thus the exact finite-alphabet profile is the slice-state optimization

    Φ_{n,K}(R) = min_{Σ|Q_s|=R, ∪Q_s=P}
      [ (n-K+1)|P| - R + Σ_s |B_s(Q_s) \ P| ],             (9)

subject to injectivity/avoidance. A **regime-aware lower-bound recurrence**
replaces each exact term by the strongest certified register available:

    L_{n,K}(R) = min_{shape λ, P}
      [ (n-K+1)P - R
        + Σ_{x∈λ} max( plain_{n,K,P}(x),
                          symbol_exclusion_{n,K,P}(x),
                          rooted_layer_{n,K,P}(x) ) ],     (10)

where the registers are:

- `plain` — rooted slice allocation (`plainBound`, proved in
  `PlainRecursionResearch.lean`);
- `symbol_exclusion` — the coupled `K - (P - x₀)` / containing-case bound
  (`A105SymbolExclusion.lean`);
- `rooted_layer` — the two-level incidence/allocation bound
  (`RootedBoundsResearch.lean` + `extraClosedForm_le_allocation`), with the
  graph-level bridge still open.

For extra connectivity, the corresponding piecewise target is

    κ_g(A(n,K)) = min_{g+1 ≤ R ≤ |V|/2} Φ_{n,K}(R)            (11)

over **realizable connected cuts**, with the candidate lower envelope

    E_{K,m}(g) = min {
      min_{g+1 ≤ r ≤ 2^{min(K,m)}} H_{K+m,K}(r),            (Hamming)
      C(K,2) m(m+1)   (if g ≤ K m),                         (full star)
      box / semicube / mixed-box / punctured-box candidates (box phase)
    }.                                                       (12)

Proved Lean results pin the Hamming term, the full-star term, and the
large-slack sandwich; `A(10,5)` pins the remaining case where the Hamming term
is `2` below the star term. The open work is to prove (7) for the
finite-alphabet excess, which will certify that the remaining slice registers in
(10) dominate all competitors and determine the crossover in (12).

### K = 3: slice bound and all-n certificate

Status: **computed certificate over Lean inputs**; the assembly is not
formalized. Cut `S` by its last symbol into `Q_s`, a subset of `A(n-1,2)`, and
let `P = |∪Q_s|`, `q_s = |Q_s|`, `φ(q) = Φ_{n-1,2}(q)` (**Lean**
`boundary_profile_two_small/_large`). By `slice_identity`,

    |N(S)| >= min_{P, q} max( Σ φ(q_s),
                              (n-2)P - R + Σ max(0, φ(q_s) - (P - q_s)) ),

because a word of `P \ Q_s` lies in at most `c_s <= P - q_s` slice boundaries
and `Σ c_s <= (n-2)P - R` (`include/finite_slice_bound.hpp`, `arr slice3`).

**All-n step.** Take `n >= max(R+2, 7)`.

- _Branches._ The feasible `(P, q)` no longer depend on `n`, since
  `q_s, P <= R <= n-2`. Every slice is in the small-volume `K = 2` range
  (`R <= ⌊(n-1)²/4⌋`), each `max(0, ·)` term is positive, and the second sum
  exceeds the first by `P(n-2-k) >= 0` for `k` slices. So every branch equals
  `(n-2)(P + Σ s*(q_s)) - kP - R - Σ ⌊s*(q_s)²/4⌋`, with `s*(q) = ⌈2√q⌉` and
  `P = max q_s`: affine in `n`.
- _Witness._ A word using a new symbol in coordinate `p` can be adjacent to the
  fixed set `T` only through `p`. So `U(T)` and `X(T)` do not change with `n`,
  and by `score_identity` `|N(T)|` grows by exactly `U` per added symbol.

Hence if `T` meets the bound at `n0`, its `U` equals the least branch slope, and
the bound follows the same line up to `max(R+2, 7)`, the two agree for all
`n >= n0` (`test_slice_bound_three`).

**Projection refinement** (`slice_bound_three_projected`). Let `A_s`, `B_s` be
the coordinate projections of `Q_s`, of sizes `a, b`. In `A(n-1,2)` the set
`Q_s ∪ B_s(Q_s)` is exactly the words with first symbol in `A_s` or second in
`B_s`, so `|B_s(Q_s)| >= (n-2)(a+b) - q - ab + max(0, a+b-(n-1))`. If `∪Q_s` has
projections of sizes `α, β`, then `c_s <= min(P-q, αβ - (α-a)(β-b) - q)` and
`α-a, β-b <= P-q`.

The pool dimensions use the full `n`-symbol alphabet: `α, β <= min(P,n)` and
`P <= αβ - max(0, α+β-n)`. Slice dimensions instead use the `n-1` symbols
remaining after fixing `s`: `a,b <= min(q, α or β, n-1)` and
`q <= ab - max(0, a+b-(n-1))`. We impose `α <= β` by coordinate symmetry, but
retain both orientations of `(a,b)` in each slice.

Its all-`n` threshold is `max(2R+1, 7)`: there `a + b <= 2R <= n-1`, so no
overlap term or `max(0, ·)` truncation is active, the feasible set is
independent of `n`, and each branch is affine with coefficient
`P + Σ(a_s+b_s) >= P + Σ s*(q_s)`. The sum without the `P` term never decides
the maximum there: each slice has `outside_s >= all_s - (P - q_s)`, so the
forced sum exceeds it by at least `P(n-2-k) >= 0`.

The regular test checks the projected certificate through `max(2R+1,7)` for
every `R <= 27`; an opt-in exhaustive `4×4×4` stacked Young-downset sweep
(`ARR_RUN_SLOW_K3_CERT=1`) supplies sigma-root witnesses for `28 <= R <= 64`.
The column below records where the plain bound also suffices through 27. It is
the statement of the paper's Theorem `thm:three` (which now runs through
`R = 64`, with `n >= 16` for `R >= 28`): `Φ_{n,3}(R) = (n-2) σ_3(R) - c_R`, with
`c_R` pinned in `kCorrection`.

| `R`          | all `n >=` | lower bound |
| ------------ | ---------: | ----------- |
| 1–4          |          5 | plain       |
| 5            |          6 | projected   |
| 6–8          |          6 | plain       |
| 9            |          7 | projected   |
| 10–12        |          7 | plain       |
| 13, 19–22    |         10 | projected   |
| 14–18, 23–27 |         10 | plain       |

These are the bases tested, not proved least thresholds. Below them, the
exhaustive `A(4,3)` and `A(5,3)` scans give the values for `R <= 7`, so the
profile is known for every `n >= 4` there (not always by the formula:
`Φ_{5,3}(7) = 17`, the formula gives 13).

**`R = 20` is not a cube-order prefix.** On a `3×3×3` box with disjoint pools,
take the slices `8, 8, 4` (the `3×3` square less one corner, twice, then a `2×2`
square), i.e. the words with at most one coordinate at the top symbol of its
pool. Its boundary at `n = 10` is 126, while the best cube-order prefix
gives 127. Both have `U = 24 = σ_3(20)`, so the gap of one persists for every
`n >= 10`. `emit_boxes` now generates these in-box thickened balls, so
`arr slice3` has no gap at `R = 20`. The opt-in 4×4×4 Young-downset sweep
extends the matching projected-bound certificates through `R = 64` at `n0 = 16`;
for each volume, the test checks the witness line at every alphabet size through
`max(2R+1,7)`, after which the branches are affine with sufficient slope.

## 7. Provenance rule for C++ experiments

`include/finite_provenance.hpp` provides `Certified<T>` with
`Origin::LeanProved` (carrying a Lean declaration) and `Origin::Computed`
(carrying a source description). Only `LeanProved` values pass
`require_lean_proved`; finite scans and tables remain `Computed` until their
statement is proved in Lean. The C++ reference layer in
`include/finite_alphabet.hpp` names the Lean declaration next to each identity
and is checked by `tests/test_finite_alphabet.cpp`.

## Candidate lines in m (`arr lines n k max_r`)

For a fixed set, `|N(S)| = (m+1)U - KR - X` is a line in `m = n - k`, usable
once the alphabet holds the symbols `S` uses. `arr lines` prints, for each `R`,
which generated shape is least on each range of `m`, with `X` split into
square-connected and open-square parts. These are candidate envelopes (upper
bounds), not proved profiles.

`arr lines 9 3 20` (under a second):

- for large `m` every winner has `U = σ_3(R)`;
- winners with `m >= 3` have no open-square collisions;
- open squares appear only at `m <= 2`, in folded-cube shapes (`R = 5, 9, 10`);
- the last change of winner is at `m <= 6`, and moves later as `R` grows.

At `R = 20` the envelope has `U = 24` and `X = 6` for `m >= 6`: the stacked set
is generated by the per-pool thickened balls. The punctured star in `A(11,6)`,
`R = 30`, has `square_connected = 0` and `open_square = 305` (C++ test). On
`A(6,3)`, `R = 3..6`, the `m = 3` values agree with the exact scan
`arr regime 6 3 6`.
