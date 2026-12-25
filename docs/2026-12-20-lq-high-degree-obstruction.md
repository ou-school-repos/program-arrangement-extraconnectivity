# A high-degree obstruction for the local `L_q` charge

The proposed single-vertex route `Δ ≥ c (deg(y) - log₂ R) |T_y|` cannot hold
without additional hypotheses. In fact, the weighted-degree surrogate
`W = Σ_y |T_y| deg(y)` is not bounded by `R log₂(2R) + Δ²` with a universal
constant.

Take `K = 2`, `a = 2^j`, an alphabet split into disjoint sets `A,B` of size `a`,
and

```text
S = A × B ⊆ A(2a, 2).
```

Then `R = a²`, the two coordinate projections have size `a`, and `σ₂(a²) = 2a`
(by the two-coordinate projection inequality, with equality for this rectangle).
Hence `Δ = 0`. Slice in the second coordinate. The projection pool is `P=A`; its
arrangement graph is `A(2a,1)`, the complete graph on `A`. For every `y ∈ A`,
`T_y=B`, so

```text
|T_y| = a,       deg_P(y) = a - 1,
W = Σ_y |T_y| deg_P(y) = a²(a - 1) = R(a - 1).
```

Since `⌈log₂ R⌉ = 2j`, the excess degree is `a - 1 - 2j`, while `Δ=0`. Therefore
no positive constant `c` can make `Δ ≥ c (deg_P(y)-⌈log₂R⌉)|T_y|` hold for all
`S,y`. Also

```text
W / (R log₂(2R) + Δ²) = (a - 1)/(2j + 1) → ∞.
```

This does **not** refute the desired `L_q` inequality: here every symbol fiber
is all of `P`, so `L_q=0` despite the large `W`. The failure is in replacing the
boundary by `W`; that replacement discards cancellation when neighboring
projection points carry the same symbol set.

The appropriate local object is the variation of the symbol fibers. For each
symbol `s`, put `P_s={y∈P : s∈T_y}`. Then the exact boundary interpretation is

```text
L_q = Σ_s |∂_P P_s|,
```

where `∂_P` is the exterior vertex boundary in the induced projection graph. Any
next charging argument should use these fiber boundaries (or edgewise
differences `T_y △ T_z`) rather than `|T_y| deg_P(y)`. This rectangle is a
stress test: a valid bound must vanish when all `T_y` are identical, regardless
of the degree of `P`.

## Edge variation survives the rectangle stress test

For an edge `yz` of the projection graph `G[P]`, define `v(yz)=|T_y △ T_z|` and
`V_q=Σ_{yz∈E(G[P])}v(yz)`. Counting a boundary vertex-symbol pair by an incident
crossing edge gives the elementary comparison `L_q ≤ V_q`. Unlike `W`, this
statistic vanishes on the balanced rectangle because each edge has `T_y=T_z`.

I added `src/lq_variation_probe.cpp` to evaluate `V_q` on rectangle products,
line-times-cube, cube-plus-star, and random mixtures. On the tested structured
sets, `V_q/(R log₂(2R)+Δ²)` stayed below `0.12`; the rectangle cases had
`V_q=0`, including the `K=2`, `Δ=0` stress test. This is a probe, not a
universal bound. It suggests the next conjecture should be stated directly in
terms of fiber variation, for example

```text
V_q ≤ C (R log₂(2R) + Δ²)
```

with `C` independent of `K`. The algebraic reduction is now `L_q≤V_q` plus this
variation estimate; the remaining hard step is controlling the total
crossing-edge variation of the symbol fibers from the global projection defect.

## Raw edge variation is also too large

The candidate bound on `V_q` above is false. Let `a=2^j` be even, take disjoint
pools `A` and `B` of sizes `a` and `2a`, and index `A` by `y=0,…,a-1`, `B` by
residues modulo `2a`. Set

```text
T_y = { a + ((2y+t) mod 2a) : 0 ≤ t < a },
S   = { (y,s) : y∈A, s∈T_y } ⊆ A(3a,2).
```

Each `T_y` has size `a`, their union is all of `B`, and each symbol of `B`
occurs in exactly `a/2` fibers. Thus `R=a²`, `U=a+2a=3a`, `σ₂(R)=2a`, and `Δ=a`.
The projection graph is complete in either coordinate. For either coordinate the
actual vertex-fiber boundary is `L_q=a²=R`: in the first projection, each of the
`a` symbols has a fiber of size `a` inside a `2a`-vertex clique; in the other
projection, each of the `2a` symbols has a fiber of size `a/2` inside an
`a`-vertex clique.

But in the first projection the edge variation is `V_q=a·a·a=a³`: there are `a`
symbol fibers, each of size `a` in a complete graph on `2a` vertices, so each
contributes `a(2a-a)=a²` crossing edges. Consequently

```text
V_q / (R log₂(2R)+Δ²) = a/(2(log₂ a+1)) → ∞,
```

while `L_q/(R+Δ²)=1/2`. The C++ probe reproduces these values for `a=4,8,16,32`.
So summing crossing edges also loses too much: the target needs a direct
vertex-boundary argument that controls overlap among the fibers, not merely
their edge variation.

## A sharper pointwise cap: incidence holes

Let `M=|P|` and let `b` be the number of symbols used in coordinate `q`. Since
`∂_P P_s ⊆ P\\P_s`, summing over the `b` active symbols gives the exact upper
bound

```text
L_q = Σ_s |∂_P P_s| ≤ Σ_s (M-|P_s|) = M b - R.
```

The right side is the number of holes in the incidence rectangle `P × B_q`. It
is sharp for the balanced-fiber example (`M=a`, `b=2a`, `R=a²`, so
`M b-R=a²=L_q`), and it vanishes on a full product rectangle. The current
computational probe checks it along with `V_q`.

This reduces the common estimate to a potentially useful projection question:
can the incidence-hole count satisfy

```text
M b - R ≤ C (R log₂(2R) + Δ²)
```

with a universal `C`? The tested product, balanced-fiber, line-cube, cube-star,
and mixed examples do not refute it. The missing proof is now specific: relate
holes in one coordinate's incidence rectangle to the excess `Δ=U-σ_K(R)` in the
sum of all coordinate projections. This is a finite- alphabet overlap statement
shared by the vertex profile, collision, and connectivity questions.
