# Frozen-hull and connectivity roadmap

Status: 2026-12-15. This diagram separates proved reductions, the open
collision-versus-defect problem, and the additional obligations needed for extra
connectivity. A computational check is evidence, not a Lean theorem.

## Boundary profile and frozen hull

```mermaid
flowchart TD
    Phi["GOAL: exact profile Φ(n,k,R)"] --> Score["PROVED: score identity, max (n-k+1)D + X"]
    Score --> Freeze["PROVED: localization and freezing"]
    Freeze --> Hull["PROVED: defect-collision hull, slope threshold μ*"]
    Hull --> Frozen["PROVED: frozen exact formula when n>=kR"]
    Hull --> K2["PROVED: k=2 profile and κg, all n and R"]
    Hull --> K3["PROVED: k>=3 slope is Theta_k(R) and top collisions O_k(R)"]
    K2 --> K2B["PROVED: k=2 bridge. A model to copy, does NOT imply k>=3"]
    K3 --> Codim["PROVED: codimension-2 slice identities (a)-(e) and the pair-sum bound I_pq + D_p + D_q <= sum of (|V_z|^2 - |V_z|). Tools, not yet the bound"]
    Codim --> Need["PROVED: I_pq <= 4R + Δ^2, so μ* = O(R) for fixed k"]
    Need --> Large
    K3 --> Rec["PROVED: last-coordinate slice recurrence D(S) = |S| - |P| + sum of D(Q_s), and the deficit decomposition (all parts nonneg)"]
    Rec --> Frac["PROVED: power-of-two fracture gap, defect = E(2^d) iff d-box, else at least d-1 below (FractureGap.lean). power_of_two_ladder_unconditional in FractureLadder.lean"]
    PG["PROVED: partition gap arithmetic (numbers only)"] --> Frac
    Rec --> Many["PROVED: many-slice case of the fracture gap, and box defect = E(2^d)"]
    Many --> Frac
    Frac --> Left["PROVED: single-slice, equal-half, many-slice, k=0 base and the converse"]
    K3 --> Glue["PROVED: strict +2 tail-gluing and symbol-connected hull maximizers. This is not graph connectivity"]
    K3 --> Large["PROVED: exact profile at linear slack n = O_k(R) for k>=3"]
    K3 --> Slice["IDEA, unverified: small-slack slice route"]
    Large --> BR["OPEN: κg bridge for k>=3"]
    BR --> Q1["PROVED at large slack m ≥ B0^2: remainder cap 4|C| ≤ B0^2 for every g-extra cut with |F| ≤ B0 m. Small slack still half-volume only"]
    BR --> Q2["PROVED: fresh-symbol cut validity and box and Hamming-ball boundaries are g-extra cuts (large slack)"]
    BR --> Q3["PROVED at large slack: kappa_{2^d-1} exact for 1 ≤ d ≤ K. kappa_g sandwiched Φ ≤ κg ≤ Hamming value. OPEN: Φ = Hamming value (needs collision maximality) and the plateau hypothesis X ≤ K-1"]
    Q1 --> Z["GOAL: κg(A(n,k)) = Φ at minimizing R"]
    Q2 --> Z
    Q3 --> Z
    classDef proved fill:#d8f0d8,stroke:#2a7a2a
    classDef open fill:#f8d8d8,stroke:#a02020,stroke-dasharray:5 5
    classDef mixed fill:#d8f0d8,stroke:#a02020,stroke-dasharray:5 5
    classDef idea fill:#eeeeee,stroke:#777777,stroke-dasharray:2 4
    class Score,Freeze,Hull,Frozen,K2,K2B,Codim,Rec,PG,Many,Frac,Left,Glue,Q1,Q2,K3,Large,Need proved
    class BR open
    class Q3 mixed
    class Slice idea
```

**Key:** PROVED = Lean theorem (green, solid). CHECKED = numerically tested only
(yellow, dashed). OPEN = unproved and needed (red, dashed). IDEA = exploratory
(grey, dotted). GOAL = target.

### Status behind the profile branch

- **Proved in Lean:** score identity, localization/freezing, exact frozen-hull
  reduction for `n ≥ k*R`, and the definition of the threshold over realized
  defects. Symbol-disjoint additivity of defect, collisions, and set size for
  `k ≥ 3` is also proved.
- **Complete special case:** `HullK2All.lean` proves the exact profile of
  `A(n,2)` for every `n ≥ 2` and `1 ≤ R ≤ n(n−1)`. The associated exact
  `κg(A(n,2))` formula is proved in `HullK2Rect.lean` and audited.
- **Fixed `k`: linear slope bound proved** (`LevRudnevSlopeLinear.lean`,
  `LevRudnevSlopeSharp.lean`): `I_pq ≤ 4R + Δ²` gives
  `μ* ≤ ⌈k(k−1)(4R + cube)/2⌉`, and for `R > (k·2^k)^k` the cube-order
  projection bound gives `R ≤ 2k·μ*` (`slope_linear_lower_bound`). Hence
  `μ* = Θ_k(R)` unconditionally in Lean. At maximum defect, `C_max ≤ 2(k²−k)R`
  (`collisionMax_top_le_linear`). The exact profile holds once the slack is
  linear, `n ≥ max(kR, k−1+⌈k(k−1)(4R+cube)/2⌉)` (`exact_profile_linear_slack`),
  replacing the earlier quadratic slack. Constants remain far apart.
- **All-`g` large-slack leading coefficient proved** (`KappaAllG.lean`, promoted
  to `Proofs`, exposed in `Claims` and audited): for fixed `K ≥ 3` and `g`,
  `κ_g(A(K+m,K)) = (m+1)σ_K(g+1) + O_{K,g}(1)` for `m ≥ ((g+1)K)^4`.
- **Open for `k ≥ 3`:** sharp constants, and the sharp scale uniform in `k` (the
  proof gives `O(k³R)`).
- **Codimension-2 work:** identities (a) to (e) are proved in Lean
  (`SliceCodim2.lean`, commit `df74c07`), together with the pair-sum bound
  `I_pq + D_p + D_q ≤ Σ_z(|V_z|² − |V_z|)` (`b997637`). They also pass the
  randomized checks (600 sets at `(k,n)=(3,7)`, 300 at `(4,8)`). They are a tool
  for the slope bound, not the bound.
- **What is already known about the slope:** `X + 2D ≤ R² − R` and the fixed-`k`
  linear upper/lower bounds are proved; the latter gives `μ* = Θ_k(R)` for all
  `R > (k·2^k)^k`. Sharp constants and a uniform-in-`k` bound remain open.
- **Fracture-gap work (`k ≥ 3`, promoted to `Proofs`):** the exact
  last-coordinate recurrence and deficit decomposition
  (`HullSliceRecurrence.lean`), the power-of-two partition arithmetic
  (`FractureArith.lean`), and in `FractureGap.lean` the full
  `PowerOfTwoFractureGap` (`power_of_two_fracture_gap`: defect = E(2^d) iff
  d-box, else at least d−1 below), by induction on `k` over the number of
  nonempty slices (single, equal half, unequal pair, three or more).
  `FractureLadder.lean` then gives `power_of_two_ladder_unconditional`. These
  modules are promoted into `Proofs`, together with the Lev-Rudnev Theorem 2.4 /
  all-K attainment spine.
- **Scan evidence:** exact hull scans at `k=3`, `R ≤ 6` give slope threshold =
  `⌈(R²−R−C_max)/D_max⌉` with `D_max = E(R)`. The one flagged `k=4`, `R=23`
  protrusion is an artifact of a missing mixed-box family
  (`scripts/check_punctured_mixed_box.py`: D=48=E(23), X=3). These are evidence,
  not theorems.
- **Tail-gluing:** `HullTailGluing.lean` proves a strict `+2` collision gain at
  fixed summed defect and proves hull collision maximizers are symbol-connected.
  Symbol-connectedness is weaker than graph connectivity, so this does not
  discharge the `κg` cut-connectivity obligation.
- **Small-slack route:** this is shown as an exploratory branch. Its general
  usefulness has not been verified, so it is not currently part of the proved
  route to the profile theorem.

## The `κg` bridge for `k ≥ 3`

The `κg` bridge is drawn in the single diagram above. The lower bound takes a
residual component S of a g-extra cut F with |S| ≥ g+1 and an upper size bound,
then applies the profile lower bound to |∂S|. The upper bound needs a candidate
S whose complement A(n,k) minus (S ∪ ∂S) has every component of size ≥ g+1. The
k=2 proof supplies a model for both parts.

The `κg` bridge is not automatic from a profile theorem. Its lower-bound side
needs a useful size range for a component of the graph after deleting a cut; its
upper-bound side needs a candidate whose residual components all meet the
`g`-extra size condition. The `k=2` arguments establish these separately. For
`k≥3`, the sharper component-size bound and complement-connectivity arguments
remain open. Tail-gluing is proved, but symbol-connectedness is weaker than
graph connectivity and does not by itself discharge either obligation.

### Ownership: the `κg` bridge for `k ≥ 3` is an active track, not future work

Owner: the session that wrote this note (Claude, fracture-gap line); the other
session keeps the hull/tail-gluing/wiring line. Concrete obligations, in order:

1. **Size cap.** `gExtraCut_has_small_component` already gives a surviving
   component with `g+1 ≤ |C|` and `2|C| ≤ |V|`, so
   `κg ≥ min_{g+1 ≤ r ≤ |V|/2} Φ(r)` holds for every `k`. The proved root-count
   refinement `gExtraCut_size_cap` gives no sharper cap at `A(10,5)`: combining
   `U(C) ≥ k|C|/(n−k+1)` with root-universe capacity reduces to the existing
   half-volume bound. The `k=2` cap `⌊n²/4⌋` uses stronger rectangle structure
   of single-symbol projections. A sharper `k≥3` cap remains open and needs
   information beyond root disjointness.
2. **Profile lower bound on `[g+1, cap]`.** With only the half-volume cap, this
   includes the full range through `|V|/2`; it needs to use the slope bound for
   `k ≥ 3` (now linear in `R` for fixed `k`) and the `n < kR` witness regime.
   The fracture gap at `R=2^d` is one input, not a replacement for the full
   range.
3. **Complement connectivity** of the candidate cut (upper bound side). The
   `A(10,5)` star-breaking cut is the one finished instance; generalising it is
   the witness work.

   **Lead checked (`scripts/check_fiber_cut_bound.py`):** the fiber bound
   `(n−k+1)·U_p(C) ≤ |C| + |∂C|` is in fact an exact per-coordinate equality
   `(n−k+1)·U_p = |C| + #{w ∈ ∂C : p ∈ mult(w)}`; summing over `p` is the score
   identity. So it adds no new constraint; all the content sits in bounding the
   collision term `X`, i.e. the slope wall. Still open: several surviving
   components, a root-graph structure like `k=2`, and concavity of `Φ`.

### Large-slack results (Lean, all `k ≥ 2`, i.e. `K = k+1 ≥ 3`)

Proved in `FreshSymbolCut`, `BoxKappaUpper`, `BaseConnectivity`,
`LargeSlackKappa`, `HammingKappa` (no `sorry`):

- `boundary_isGExtraCut_of_connected`: a connected `(g+1)`-set with enough fresh
  symbols has its boundary as a `g`-extra cut.
- `connected_of_faults_lt_slack`: fewer than `n−k` faults leave `A(n,k)`
  connected.
- `gExtraCut_remainder_cap` and `kappa_ge_of_capped_profile`: at slack
  `m ≥ B0²`, a `g`-extra cut with `|F| ≤ B0·m` has a residual component with
  `4|C| ≤ B0²`, so the profile bound is needed only on `[g+1, B0²/4]`.
- `kappa_pow_two_closed`: `κ_{2^d−1}(A(n,K)) = 2^d K m − (m+1)E(2^d)` for
  `1 ≤ d ≤ K` and `m ≥ (2^d K)^4`.
- `kappa_sandwich_large_slack`:
  `Φ(g+1) ≤ κ_g ≤ H(g+1) ≤ Φ(g+1) + E(g+1) + (g+1)g` for `g+1 ≤ 2^K`,
  `g+1 ≠ 2^K−1`.
- `kappa_plateau`: `κ_{2^K−2} = κ_{2^K−1}`, conditional on `X ≤ K−1` for
  maximum-defect `(2^K−1)`-sets.

Evidence only: `src/min_unique_roots.cpp` (`k=3`, `n=9`, `R ≤ 9`) finds the
minimum boundary at the minimum root count every time, and the `R=7→8` offset
`61→60`.

Each step gets a Lean statement or a scripted check before the next starts; no
step is parked as future work.

## Research target

The current general target is the exact boundary profile `Φₙ,ₖ(R)`, followed by
the valid-cut minimization that determines `κg`. There is no known formula for
all parameters. The frozen hull is an exact finite reduction in its alphabet
range; the missing general theorem is a useful bound on its slope, plus witness
and cut-connectivity arguments when moving to smaller alphabets and to `κg`.
