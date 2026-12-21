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
