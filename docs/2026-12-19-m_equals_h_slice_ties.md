# Slice accounting at the `m = h` ties

The small scans for the conjectured restricted-connectivity formula find two
ties at `m = h`: a 4-cycle in `A(5,3)` at `h = 2`, and a 3-cube in `A(6,3)` at
`h = 3`. Both have zero cross-collision count. The reduced inequality

```text
(m+1)(U - B) >= X + k(R - h - 1),   B = k + (k-1)h,
```

is an equality on both. A proof cannot obtain it by applying the same inequality
independently to each coordinate slice.

## Exact slice identity

For `A(m+3,3)`, slice along coordinate 0. Write `Q_s` for the 2-coordinate slice
at symbol `s`, and let `Pi` be the union of their projections onto the other two
coordinates. With `P = |Pi|`, `q_s = |Q_s|`, and `B_s` the external vertex
boundary of `Q_s` inside its copy of `A(m+2,2)`,

```text
|∂_V S| = (m+1)P - |S| + sum_s |B_s \ Pi|.
```

The first term counts missing coordinate-0 choices above each projected pair.
The final term counts slice-boundary vertices whose pair is absent from the
global projection. For any chosen set `J` of nonempty slices,

```text
|∂_V S| >= (m+1-|J|)P - sum_{s notin J} q_s + sum_{s in J}|B_s|.
```

This is the cross-slice contribution that a slice-by-slice application drops.

## The two ties

Each occupied slice is a 2-by-2 disjoint-pool box. In `A(N,2)` such a box has
`U'=4`, `R'=4`, `X'=0`, and vertex boundary `4(N-3)`. The slice host is
`A(m+2,2)` (not `A(m+1,2)`). Thus the boundary is 4 for the 4-cycle slice when
`m=2`, and 8 for each 3-cube slice when `m=3`.

| Set                 | Slices | `P` | Cross term `(m+1)P-R` | Slice terms | Total boundary |
| ------------------- | -----: | --: | --------------------: | ----------: | -------------: |
| 4-cycle in `A(5,3)` |      1 |   4 |                     8 |           4 |             12 |
| 3-cube in `A(6,3)`  |      2 |   4 |                     8 |          16 |             24 |

For both examples, a direct slice application of the reduced inequality has
`U'=B'=4` and `X'=0`, so its left side is zero while its right side is
`2(R'-h'-1)=2`. The missing 2 is real at slice level; the global identity
recovers the exact target through the projection cross term and the external
slice boundaries.

## Proof requirement

The next useful lemma should retain `P`, the slice sizes `q_s`, and the
cross-slice boundary terms together. Any induction that assigns each slice an
independent lower bound loses the equality cases above. A C++ scan can test
candidate inequalities in these variables, but these two ties alone do not show
how to control arbitrary overlapping slices or a high-multiplicity core.
