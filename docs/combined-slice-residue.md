# Combined slice bounds: residue at `A(10,5), R=26`

Status 2026-12-14. This note records a stronger combination of sound slice
bounds. It does not prove the capstone by itself, but reduces the unresolved
slice residue from **406 `(partition, P)` pairs across 81 partitions** to
**4 pairs across 2 partitions**.

## Ingredients

All inputs are finite local checks, proved recurrences, or LP certificates:

- `scripts/check_layer_constants.py 8 3` verifies the `A(8,3)` graph-distance
  layer data: layers `1,15,90,213,17`, each `L2` vertex has at least 5 `L3`
  neighbours and pairwise `L2` shadows meet in at most one vertex, and in
  `H = layers >= 3` there are three disjoint degree-5 exceptional vertices
  while every other vertex has `H`-degree at least 12 and pairwise `H`
  codegree is at most 4.
- `scripts/check_o3_degree_codegree_lp.py` certifies both the `A(9,4)` and
  `A(8,3)` `H`-boundary tables via dual bounds.
- The rooted degree-augmented recurrences already in
  `scripts/a94_degree_augmented.py` lift `A(8,3)` and `A(9,4)`.

## Global-maximum-degree slice bound

At the top level, let `Q_1` be a largest slice of size `a_1`, put `P=a_1+x`,
and let `e` be the maximum number of neighbours in `Q_1` over all injective
`(k-1)`-tuples. A smaller slice of size `b` absorbs at most

```text
b * min(c, e) + x,       c = max((k-1)(m-1), m),
```

points of its boundary, where the `x` term counts extra projection words and
`c` is the line/avoided-label bound. The large slice contributes at least
`G(e)`, the minimum over the valid inside-root, outside-root, and exceptional
cases. The exact incidence allocation is then minimised over `e`.

Using the existing `A(8,3)` rooted table, the same global-`e` bound at `A(9,4)`
is combined per `(partition, P)` with the previous rooted degree-augmented
bound. This gives

```text
A(8,3): 15 24 32 36 43 46 49 48 55 58 61 60 66 68 71 70
        73 72 76 76 76 76 80 81 82 82
A(9,4): 20 34 47 56 68 76 84 88 99 104 112 116 123 126 129 128
        139 144 152 156 163 166 169 168 177 180
```

## Extra-word symbol budget

For a partition with `r` small slices, an extra projection word avoiding the
big slice's label can be absorbed by at most `min(r,5)` small-slice boundaries;
one containing that label can be absorbed by at most `min(r,6)`. If `f_1` is
the incidence of the big slice's label, total absorption from the `x` extra
words is bounded by

```text
min(r,5)*x + (min(r,6)-min(r,5))*f_1.
```

A small DP over active incidences and the aggregate extra budget minimises the
residual exactly. `scripts/combined_slice_residue.py` implements the combined
bounds and prints:

```text
Plain recursion survivors: 482 of 30295 (partition,P) pairs
A(10,5), R=26 ordinary combined survivors: 9 pairs across 4 partitions
After extra-word symbol budget: 4 pairs across 2 partitions
(295, (18, 2, 2, 1, 1, 1, 1), 26)
(296, (16, 10), 16)
(296, (18, 2, 2, 1, 1, 1, 1), 25)
(297, (18, 2, 2, 1, 1, 1, 1), 24)
```

Thus only the three `(18,2,2,1^4)` projection sizes `P=24,25,26` and the
two-slice case `(16,10), P=16` remain below 298 for this relaxation. They are
short by 1–3 points and require a relative-isoperimetric or support-constrained
improvement.
