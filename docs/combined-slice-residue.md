# Combined slice bounds: residue at `A(10,5), R=26`

Status 2026-12-14. This note records the combined sound slice bounds and the
source-slice correction. The unresolved slice residue is reduced to a single
state, `(16,10), P=16`, which is closed separately by plain recursion (see
`docs/capstone-proof.md`).

## Ingredients

- `scripts/check_layer_constants.py 8 3` verifies the `A(8,3)` graph-distance
  layer constants used by the rooted lift, including the three exceptional
  degree-5 swap vertices in `H={distance>=3}`.
- `scripts/check_o3_degree_codegree_lp.py` certifies the `A(9,4)` and
  `A(8,3)` outward `H`-boundary LP tables by dual bounds.
- `scripts/verify_o3_exact_duals.py` independently verifies the 270 stored
  rational dual certificates with exact arithmetic; it does not call a solver.
- `scripts/a94_degree_augmented.py` and
  `scripts/combined_slice_residue.py` evaluate the proved recurrences.

## Proved profiles

The combined degree bound gives the lower-bound profiles

```text
A(8,3): 15 24 32 36 43 46 49 48 55 58 61 60 66 68 71 70
        73 72 76 76 76 76 80 81 82 82
A(9,4): 20 34 47 56 68 76 84 88 99 104 112 116 123 126 129 128
        139 144 152 156 163 166 169 168 177 180
```

At `A(10,5), R=26`:

```text
Plain recursion survivors: 482 of 30295 (partition,P) pairs
Ordinary combined survivors: 9 pairs across 4 partitions
After source-corrected extra-word symbol budget: 1 pair across 1 partition
(296, (16, 10), 16)
```

## Global-maximum-degree bound

For the largest slice `Q_1` of size `a_1` and `P=a_1+x`, let `e` be the
maximum number of neighbours in `Q_1` over all injective `(k-1)`-tuples. Each
smaller slice of size `b` absorbs at most

```text
b * min(c, e) + x,     c = max((k-1)(m-1), m),
```

boundary points. The large slice contributes `G(e)`, the minimum over valid
inside-root, outside-root, and exceptional cases; for `e<=m+1=6` the
unconditional base profile remains admissible because an outside tuple
containing the large slice's fixed symbol is outside the `A(9,4)` host and has
`Q`-degree at most `6`. The exact incidence allocation is minimised over `e`.

## Extra-word symbol budget with source correction

For `r` small slices, an extra projection word avoiding the large slice's
symbol can absorb at most `min(r,5)` small-slice boundary points; one
containing that symbol can absorb at most `min(r,6)`. Every extra word is a
projection word of at least one small slice, so it cannot absorb the boundary
of that source slice. Subtracting one source is conservative and gives

```text
M0 = max(0, min(r,5) - 1),   M1 = max(0, min(r,6) - 1),
budget = M0*x + (M1-M0)*f_1,
```

where `f_1` is the incidence of the large slice's symbol. A small exact DP over
active incidences and this aggregate budget produces the single state above.
The remaining state `(16,10), P=16` is closed by the binary-box/non-box argument
in `docs/capstone-proof.md`.
