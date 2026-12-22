# Projection-adjacency coupling for the A(10,5), R=26 residue

Status: exact integer reduction; the scalar sweep is reproduced by
`src/a105_projection_coupling.cpp`. This note separates the five pair-slice
states from the `(16,10), P=16` state, which already has a Lean closure in
`A105SliceClosureResearch.slice_state_16_10_P16_ge_298`.

## Coupled estimate for the five pair-slice states

Fix the coordinate used for the slice decomposition. Let `Q0` be a largest slice
of size `a`, let the projection pool be `P` with `|P|=a+x`, and suppose the
remaining nonempty slices all have size two. Write `d` for the maximum degree in
`G[Q0]`. When `x>0`, write `e` for the maximum number of neighbours in `Q0` of a
word in `P\\Q0`; put `t=max(d,e)` (and `t=d` when `x=0`).

Every two-point set in `A(9,4)` has external boundary at least 34: adjacent
points have four common neighbours on their coordinate line, giving the minimum
`2*20 - 4 - 2 = 34`; nonadjacent pairs have at most two common neighbours. For
any size-two slice `Qi`, its boundary points in `P` are targets either in `Q0`
or in `P\\Q0`. The first kind is reached by at most two sources, each with at
most `t` neighbours in `Q0`; the second kind has at most `x` targets. Therefore

```text
|∂Qi ∩ P| <= 2t + x,
|∂Qi \\ P| >= max(0, 34 - 2t - x).
```

The rooted-layer bound gives a lower bound `rho(a,d)` for `|∂Q0|` from a
maximum-degree root in `Q0`; if `x>0`, an extra pool word with `e` neighbours in
`Q0` also gives the outside-root bound `rho_out(a,e)`. Since at most `x` points
of `∂Q0` can lie in `P\\Q0`, the slice identity yields

```text
|N(S)| >= 6(a+x) - 26
          + max(phi(a), rho(a,d), rho_out(a,e)) - x
          + t2 * max(0, 34 - 2*max(d,e) - x),
```

where `t2` is the number of size-two slices and the outside-root term is omitted
when `x=0`. The profile floors used here are the existing certified values
`phi(18)=141`, `phi(20)=155`, and `phi(22)=161`; the rooted-layer integer table
is the one in `src/a105_bound_ablation.cpp` and
`docs/rooted-profile-analysis.md`.

Minimizing this expression over every allowed integer root degree gives:

| Slice sizes    | `P` | Bound | Margin over 298 | Minimizing `(d,e)` |
| -------------- | --: | ----: | --------------: | -----------------: |
| `(22,2,2)`     |  22 |   311 |              13 |            `(6,–)` |
| `(20,2,2,2)`   |  20 |   315 |              17 |            `(6,–)` |
| `(18,2,2,2,2)` |  18 |   319 |              21 |            `(5,–)` |
| `(18,2,2,2,2)` |  19 |   312 |              14 |            `(0,6)` |
| `(18,2,2,2,2)` |  20 |   313 |              15 |            `(0,6)` |

This is the intended projection-adjacency coupling: the same root degree
parameter that permits more absorbed neighbours forces a larger boundary on the
large slice. It replaces the independent profile/absorption minima that left
these five states below 298.

## The nested `(16,10), P=16` state

Here `Q0=P` and the size-ten slice `B` is a subset of `Q0`. At most six boundary
vertices of `B` can be absorbed by `Q0`, so the size-only floors give
`70 + 128 + (102-6) = 294`. The remaining four points require the relative
boundary argument already formalized in `A105SliceClosureResearch.lean`: if the
16-slice boundary is at most 131, it is forced to be a binary 4-box, where the
outside-pool boundary of every ten-subset is at least 100; otherwise the
16-slice boundary is at least 132 and the generic size-ten bound closes the
state. Thus the existing Lean theorem closes this sixth state.

An independent exhaustive check in the C++ probe enumerates all 8,008
ten-subsets of a fixed binary 4-box in `A(9,4)`. It finds minimum outside-box
boundary 100, attained by 96 subsets, matching the analytic box-shadow lemma.

## Formalization gap

The five scalar minima above are exact finite arithmetic once the rooted-layer
lower bounds are instantiated. A complete Lean closure still needs a graph-level
theorem tying the chosen in-slice/outside-pool root degrees to the absorbed
boundary count, followed by a small `decide` check of the table. The C++ sweep
is a proof plan and arithmetic audit; it is not itself a theorem about every
actual slice configuration.

The current Lean files now provide the pair-side interfaces needed for that
assembly:

- `Arrangement.A105.pair_boundary_absorption_le` bounds the number `c` of
  pair-boundary vertices in a pool by the two endpoint degrees into the pool,
  minus the number of pair endpoints in the pool.
- `Arrangement.A105.external_pair_outside_pool_ge_of_split_degree_caps` converts
  degree caps on the main slice and exceptional pool into an outside
  pair-boundary lower bound. Its adjacent-pair constant is `36`; the
  non-adjacent branch is handled by `external_neighbors_nonadjacent_pair_ge_38`.
- `Arrangement.A105.pair_root_layer3_cap` says that, when an endpoint is in `Q`,
  at most `|Q| - k - c` points of `Q` can be at distance at least three from
  that endpoint. This counts distance-four points as well as distance-three
  points, so applying it to the `L₃` term requires a separate subset argument.
- `Arrangement.BMin_le_shadow`,
  `Arrangement.A105Outside.outside_root_layer_one_line_mates`, and
  `Arrangement.A105Outside.boundary_layer3_ge` supply the structural rooted
  ingredients.

The remaining missing statement is a Lean lower bound for the boundary of a
size-`a` subset of `A(9,4)` in terms of a root's degree `r` into that subset.
For an inside root, the intended proof splits its boundary into the first layer
(`20-r` points), the uncovered part of its `L₂` shadow (bounded using
`BMin 4 5 r`), and the `L₃` boundary (bounded by `boundary_layer3_ge`). For an
outside root, the first-layer contribution is the line-mate sum and the
second-layer contribution is the corresponding shadow after subtracting points
of `Q`. The C++ `rootedLayer` routine minimizes these expressions over the layer
counts; those count inequalities and their Lean lower-bound theorem are not
present yet. Until that theorem exists, the five rows are not proved by the
current Lean pair-boundary lemmas alone.

## Inside-root layer bound

The inside-root inequality used by the rooted estimate has a direct proof from
the existing shadow lemmas. Let `u ∈ Q ⊆ A(9,4)`, and put

```text
r  = |nbrs(u) ∩ Q|
t2 = |Q ∩ L2(u)|
t3 = |Q ∩ L3(u)|,
```

where `Li(u) = {z : dd(u,z)=i}`. Then

```text
|edgeBoundary(Q)| >= (20-r)
  + max(0, BMin(4,5,r)-t2)
  + max(0, 10*t2-choose(t2,2)-t3).
```

**Layer 1.** The vertex `u` has `4·5=20` neighbors. Exactly `r` of them are in
`Q`; each of the other `20-r` is outside `Q` and adjacent to `u ∈ Q`, hence lies
in `edgeBoundary(Q) ∩ L1(u)`.

**Layer 2.** Each neighbor of `u` in `Q` is obtained by changing one coordinate
to a symbol unused by `u`. These neighbors correspond bijectively to a set `D`
of `r` cells in `RootedLayerGraph`. Its second-layer shadow `U2(u,D)` lies in
`L2(u)`, and `BMin_le_shadow` gives `BMin(4,5,r) ≤ |U2(u,D)|`. At most `t2`
points of this shadow lie in `Q`. Every point of `U2(u,D) \ Q` is adjacent to a
point of `Q`, so

```text
|edgeBoundary(Q) ∩ L2(u)| >= max(0, BMin(4,5,r)-t2).
```

**Layer 3.** Apply `boundary_layer3_ge` with root `u` and `Y = Q ∩ L2(u)`. Its
shadow has at least `10*t2-choose(t2,2)` points in `L3(u)`. At most `t3` of them
lie in `Q`; every other shadow point is an external boundary point. Therefore

```text
|edgeBoundary(Q) ∩ L3(u)| >= max(0, 10*t2-choose(t2,2)-t3).
```

The three counted sets lie in distinct Hamming-distance layers, so their
cardinalities add. This proves the displayed bound. It supplies the inside-root
part of the large-slice estimate; the separate implication `t3 ≤ 1` under the
assumed global boundary cap and the final five-state assembly are still required
to close the five cases.
