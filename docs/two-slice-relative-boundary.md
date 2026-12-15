# Relative boundary for the `(16,10)` slice pair

Status note: this note contains local derivations made before the final
plain-recursion closure. The top-level `(18,2,2,1⁴)` states are closed by the
source-slice correction in `scripts/combined_slice_residue.py`; the `(16,10),
P=16` state is closed by the plain-recursion binary-box argument recorded in
`docs/capstone-proof.md`. The sections below are retained as supporting local
calculations and are not additional hypotheses of the capstone.

This note records the remaining local issue for `A(10,5)`, `R=26`. The
source-slice refinement in `scripts/combined_slice_residue.py` closes the three
`(18,2,2,1⁴)` cases; only `(16,10)` with projection-union size `P=16` survives
that bound.

The refinement is simple. Each extra projection word lies in at least one small
slice, so it cannot absorb that source slice's boundary. In the symbol budget,
reduce both per-word caps by one: from `min(r,5), min(r,6)` to
`max(0,min(r,5)−1), max(0,min(r,6)−1)`. This remains valid if a word belongs to
several small slices, since subtracting only one source is conservative. The
full recurrence then reports just the `(16,10), P=16` state below 298.

## Exact reduction

Let `Q` and `B` be the two slices, of sizes 16 and 10, in `A(9,4)`. Since
`P=|Q|=16`, the projection pool is exactly `Q`, and `B` is a subset of `Q`. The
slice identity gives

```text
|N(S)| = 70 + |∂Q| + |∂B \ Q|.
```

Here `70=6·16−26`; the large-slice boundary is disjoint from `Q` by definition.
The generic profile bounds `|∂Q|≥128` and `|∂B|≥104`, together with
`|∂B∩Q|≤|Q\B|=6`, give 296. Thus only two additional units of relative boundary
are missing from the size-only argument.

## Exact formula inside a binary box

More generally, let `Q` be an embedded binary `k`-box in `A(n,k)`, formed from
pairwise disjoint symbol pairs, and let `B⊆Q`. For each coordinate `p`, let
`π_p(B)` delete that coordinate. Since `m=n-k`, a fixed occupied coordinate line
has exactly `m-1` valid replacements outside its binary pair: the other `k-1`
coordinates use `k-1` symbols, and the pair uses two, leaving `n-(k-1)-2=m-1`
symbols. Therefore

```text
|∂_{A(n,k)} B \ Q| = (m−1) · Σ_p |π_p(B)|.
|∂_{A(n,k)} B| = (m−1) · Σ_p |π_p(B)| + |∂_{Q_k} B|.
```

Indeed, the available replacements are the same for either endpoint of a fixed
line, so an occupied line contributes `m−1` distinct external neighbours.
Contributions from different coordinates are disjoint: an external neighbour of
a box point has a unique coordinate whose symbol is outside that coordinate's
pair. The remaining neighbours lie inside the box and are exactly `∂_{Q_k}B`.

For the present case, `Q=Q₄⊂A(9,4)`, so `m−1=4`. Let `C=Q₄\\B`, hence `|C|=6`.
There are eight `p`-parallel lines for each `p`, and a line misses `π_p(B)`
exactly when both its endpoints lie in `C`. Consequently

```text
Σ_p |π_p(B)| = 32 − e_{Q₄}(C) ≥ 32 − 7 = 25,
```

In general, if `|C|=t`, the same count gives `Σ_p|π_p(B)|=k·2^{k−1}−e_{Q_k}(C)`,
hence `|∂B\\Q|≥(m−1)(k·2^{k−1}−E_k(t))`, where `E_k(t)` is the maximum number of
edges induced by `t` vertices in `Q_k`.

The bound `e_{Q₄}(C)≤7` follows by splitting `C` across one coordinate. If the
two parts have sizes `a` and `6−a`, their internal edges contribute at most
`E₃(a)+E₃(6−a)` and the crossing edges at most `min(a,6−a)`. The elementary
3-cube bounds for sizes 0 through 6 are `E₃(t)≤(0,0,1,2,4,5,7)`; they follow by
the same coordinate split from the square bounds `E₂(t)≤(0,0,1,2,4)`.
Substitution for `a=0,1,2,3` gives at most 7 in every case. Therefore
`|∂B\\Q|≥4·25=100`, and

```text
|N(S)| ≥ 70 + 128 + 100 = 298.
```

The `128` is exact from the same formula applied to `B=Q₄`: each of the four
projections has size eight and `∂_{Q₄}Q₄=∅`.

This closes the `(16,10), P=16` case whenever the 16-slice is a binary 4-box. It
is an exact counting argument; no enumeration of 10-subsets is needed.

## The three `(18,2,2,1⁴)` survivors when the large slice is maximum-defect

There is a similar exact reduction for the other surviving shape, conditional on
its 18-slice `Q` being maximum-defect. Since `18=16+2` and the slice has four
coordinates, the maximum-defect classification forces the Type-II shape

```text
Q = ({a,b} × {0,1}³) ∪ ({c} × {000,001})
```

up to coordinate and symbol relabelling. Its symbol sets are disjoint, so it
sits in the 24-point box `E={a,b,c}×{0,1}³`.

The rectangular-box formula gives 140 neighbours of `Q` outside `E`: the
projection sizes of `Q` are `8,10,10,9`, and the four outside-box weights are
`3,4,4,4`. The six points of `E\\Q` are all adjacent to `Q` along the first
coordinate, so

```text
|∂Q| = 140 + 6 = 146.
```

Also, every vertex of `A(9,4)` has at most five neighbours in `Q`. For a vertex
in one of the full layers `a,b`, it is either in `Q` (then at most one neighbour
in the other full layer, at most one in the partial layer, and three binary
flips) or has a non-binary coordinate (then only that coordinate can be changed
into `Q`, giving at most two neighbours). For first-coordinate symbol `c`,
changing that coordinate reaches at most three points of `Q`, while a non-edge
binary suffix can be changed into the partial edge in at most one way. A symbol
outside `{a,b,c}` can only be changed in the first coordinate, again giving at
most three. Thus the uniform bound is five.

In the partition `(18,2,2,1⁴)`, the six smaller slices have sizes `2,2,1,1,1,1`;
their total boundary in `A(9,4)` is at least `2·34+4·20=148`. At most `5·8=40`
of these boundary points can lie in `Q`, because the smaller slices contain
eight source points and each has at most five neighbours in `Q`. Write
`x=P−18∈{6,7,8}`. Each extra projection word can absorb boundary points from at
most six of the six small slices, so the extra pool absorbs at most `6x` more.
The large slice has at least `146−x` boundary points left after the extra pool.
The exact slice identity therefore gives

```text
|N(S)| ≥ (6P−26) + (146−x) + (148−40−6x)
       = 336−x ≥ 328.
```

This independently closes all three `(18,2,2,1⁴)` projection sizes when the
18-slice is maximum-defect. The source-slice refinement above is stronger for
the capstone: it closes these cases without assuming that structure.

## Remaining local issue

For a general 16-slice `Q`, the available size-only estimates give `|∂Q|≥128`
and `|∂B\\Q|≥104−6=98`. Hence every case with `|∂Q|≥130` is already closed. The
unresolved part of this slice pair is reduced to proving the relative inequality

```text
|∂Q| + |∂B \\ Q| ≥ 228
```

for `|Q|=16`, `B⊆Q`, `|B|=10`, when `Q` is not the binary-box case above and its
boundary is 128 or 129. The defect formula alone does not rule this out: the
collision term can compensate for a defect below its maximum. This is the
specific obstruction; the box argument should not be extrapolated to arbitrary
`Q` without an additional inequality.

There is a sharper near-equality form. Put `δ_Q=|∂Q|−128`, `δ_B=|∂B|−104`, and
`a=|∂B∩Q|=|N(B)∩(Q\\B)|`. Then

```text
|N(S)| = 302 + δ_Q + δ_B − a.
```

A counterexample below 298 would therefore require either `a≥5` and `δ_Q+δ_B=0`,
or `a=6` and `δ_Q+δ_B=1`. All other cases already give 298. Equivalently, it is
enough to prove the relative stability inequality

```text
|N(B)∩(Q\\B)| ≤ 4 + (|∂Q|−128) + (|∂B|−104).
```

Equality occurs for the standard initial segment `B={0,…,9}` in the binary `Q₄`:
its cube boundary is the six-point complement, so `|∂B|=4·25+6=106`; also
`|∂Q|=128` and all six points of `Q\\B` lie in `∂B`.

The same target has a line-incidence form. For `S⊆A(9,4)`, let `L(S)` be its
number of occupied coordinate lines and `I(S)=Σ_{L:S∩L≠∅}(6−|S∩L|)`. Since each
point lies on four lines, `I(S)=20|S|−6D(S)`, where `D(S)=Σ_L(|S∩L|−1)`. Also
`|∂S|=I(S)−X(S)`, with `X(S)` the excess multiplicity of external boundary
points. For nested `B⊆Q`, this gives the exact identity

```text
|∂Q| + |∂B \ Q| = I(Q)+I(B)−X(Q)−X(B)−a,
a = |∂B∩Q|.
```

Using `D(Q)≤E(16)=32` and `D(B)≤E(10)=15`, put `u=32−D(Q)` and `v=15−D(B)`. Then

```text
|∂Q| + |∂B \ Q| = 238 + 6(u+v) − [X(Q)+X(B)+a].
```

Thus the remaining theorem is the line-overlap inequality
`X(Q)+X(B)+a≤10+6(u+v)`. It asks that every unit of overlap beyond the
binary-box/initial-segment equality case be paid for by six units of defect
deficit. This is a more local algebraic target than comparing the two full
neighbourhoods directly.

There is an equivalent formulation that removes the defect variables. Put
`C=Q\\B`, so `|C|=6`, and define the lost outer shadow

```text
Z_Q(C) = |(N(Q) \\ Q) \\ (N(Q\\C) \\ Q)|.
```

Because `N(B)\\Q` is contained in `N(Q)\\Q`, `|∂Q|+|∂B\\Q|=2|∂Q|−Z_Q(C)`. The
unresolved pair therefore reduces exactly to `Z_Q(C)≤2|∂Q|−228`. In the only
undecided range this says:

```text
|∂Q|=128  =>  Z_Q(C)≤28,
|∂Q|=129  =>  Z_Q(C)≤30.
```

Each lost boundary vertex is adjacent to `Q` but has no neighbour in `B`, so all
its neighbours in `Q` lie in the six-set `C`. For the binary 4-box, a lost
vertex lies on a coordinate line whose two box points both belong to `C`; each
such cube edge contributes four lost vertices. Hence `Z_Q(C)=4e_{Q_4}(C)≤28`.
The remaining structural question is whether a 16-set with boundary 128 or 129
can have a six-point set `C` shielding more than 28 or 30 outer-boundary
vertices, respectively. This is the same relative stability problem in a form
that may admit a direct shadow or codegree bound.
