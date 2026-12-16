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
    Hull --> K3["OPEN: k>=3 slope bound"]
    K2 --> K2B["PROVED: k=2 bridge. A model to copy, does NOT imply k>=3"]
    K3 --> Codim["PROVED: codimension-2 slice identities (a)-(e) and the pair-sum bound I_pq + D_p + D_q <= sum of (|V_z|^2 - |V_z|). Tools, not yet the bound"]
    Codim --> Need["OPEN: sub-quadratic slope bound. The quadratic bound μ <= R^2-R is already proved"]
    Need --> Large
    K3 --> Glue["OPEN: tail-gluing"]
    K3 --> Large["OPEN: large-slack profile theorem for k>=3, needs slope bound"]
    K3 --> Slice["IDEA, unverified: small-slack slice route"]
    Large --> BR["OPEN: κg bridge for k>=3"]
    BR --> Q1["OPEN: component-size bound"]
    BR --> Q2["OPEN: complement connectivity"]
    BR --> Q3["OPEN: general profile lower bound"]
    Q1 --> Z["GOAL: κg(A(n,k)) = Φ at minimizing R"]
    Q2 --> Z
    Q3 --> Z
    classDef proved fill:#d8f0d8,stroke:#2a7a2a
    classDef open fill:#f8d8d8,stroke:#a02020,stroke-dasharray:5 5
    classDef idea fill:#eeeeee,stroke:#777777,stroke-dasharray:2 4
    class Score,Freeze,Hull,Frozen,K2,K2B,Codim proved
    class K3,Glue,Large,BR,Q1,Q2,Q3,Need open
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
- **Open for `k ≥ 3`:** no sub-quadratic bound on `C_d − C_max` in terms of
  `D_max − d` is proved. The diagonal lower bound and finite C++ hull scans do
  not supply this upper bound. The scan supports conjectures only on the
  enumerated families and parameter ranges.
- **Codimension-2 work:** identities (a) to (e) are proved in Lean
  (`SliceCodim2.lean`, commit `df74c07`), together with the pair-sum bound
  `I_pq + D_p + D_q ≤ Σ_z(|V_z|² − |V_z|)` (`b997637`). They also pass the
  randomized checks (600 sets at `(k,n)=(3,7)`, 300 at `(4,8)`). They are a tool
  for the slope bound, not the bound.
- **What is already known about the slope:** `X + 2D ≤ R² − R` is proved, which
  gives the quadratic threshold `μ ≤ R² − R` (eventual regime
  `R² − R < n − k + 1`). The diagonal lower bound and the linear lower bound on
  perfect powers are also proved. The open question is a sub-quadratic upper
  bound between `~R/k` and `R²`.
- **Tail-gluing:** strict improvement by merging symbol-disconnected sets is
  unproved. The `full == conn` computation at `k=3`, `R=2,3` is too small to
  count as meaningful evidence.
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
`k≥3`, the required component-size bound and complement-connectivity arguments
remain open. In particular, the tail-gluing claim is not a proved substitute for
either obligation.

## Research target

The current general target is the exact boundary profile `Φₙ,ₖ(R)`, followed by
the valid-cut minimization that determines `κg`. There is no known formula for
all parameters. The frozen hull is an exact finite reduction in its alphabet
range; the missing general theorem is a useful bound on its slope, plus witness
and cut-connectivity arguments when moving to smaller alphabets and to `κg`.
