# Capstone route for Phi_{10,5}(26) = 298

Status: every `(partition, P)` slice state at `A(10,5), R=26` now has a proved
lower bound at least `298`, conditional on the finite local checks and the
computational evaluations indexed below. The result is a paper/computational
finite local-structure proof, not a Lean-formalised proof. Superseded claims
(net `+5` per extra word, the `6r` count, "(19,1^7) closed", the
folded-compression conjecture, and the narrow reduction) are not used.

## Route

For `S` in `A(10,5)`, `|S|=26`, slice by any coordinate. Let the symbol-class
partition be `lambda`, and let `P` be the number of distinct projection words.
The exact slice identity is

```text
|N(S)| = (m+1)P - R + sum_i |dQ_i \ P|,     m=5, R=26.
```

The proof proceeds in these steps.

1. **Plain recursion.** Lower bounds `L_{n,k}(R)` for slices one level down,
   starting from exact small-level bounds. The recursion uses only the slice
   identity and exact symbol/projection incidence constraints ("active" and
   "inactive" symbols have capacities `P-a_i` and `P`). Code:
   `slice_induction_bound.make_bounds`; independent check:
   `check_plain_recursion_independent.py`.
2. **Rooted layered bound.** At a vertex of internal `Q`-degree `d`, the
   graph-distance layers give layer `L1`, the degree lower bound
   `B_min(k-1,m,d)`, the shadow term
   `max(0, c3*t2 - C(t2,2) - t3)`, and the outward `H`-boundary LP table
   `h(t3)`. Local constants are certified by BFS in
   `check_layer_constants.py n k` and by dual-bound integer programming in
   `check_o3_degree_codegree_lp.py`.
3. **Degree-augmented lift.** Applying the rooted bound to the largest slice
   and the incidence-clique absorption cap to the smaller slices lifts the
   `A(8,3)` and `A(9,4)` profiles. Code: `a94_degree_augmented.py`,
   `combined_slice_residue.build_profiles`. The resulting proved profiles are

   ```text
   A(8,3): 15 24 32 36 43 46 49 48 55 58 61 60 66 68 71 70
           73 72 76 76 76 76 80 81 82 82
   A(9,4): 20 34 47 56 68 76 84 88 99 104 112 116 123 126 129 128
           139 144 152 156 163 166 169 168 177 180
   ```

   (These values are lower bounds; they stay at or below the fold-model upper
   bounds at every size.)
4. **Global maximum-degree bound.** For a fixed largest slice `Q_1` of size
   `a_1` and `P=a_1+x`, let `e` be the maximum number of neighbours in `Q_1`
   over all injective `(k-1)`-tuples. A smaller slice of size `b` absorbs at
   most `b*min(c,e)+x` boundary points, where
   `c=max((k-1)(m-1),m)` and the `x` term accounts for extra projection words.
   The largest slice contributes `G(e)`, the minimum over the valid inside-root,
   outside-root, and exceptional cases. For `e<=m+1=6`, the unconditional base
   profile remains an admissible candidate (a projection tuple containing the
   large slice's fixed symbol is outside the `A(9,4)` host and has `Q`-degree
   at most `6`). The exact incidence allocation is minimised over `e`.
5. **Extra-word symbol budget.** If there are `r` small slices, an extra
   projection word avoiding the large slice's symbol can be absorbed into at
   most `min(r,5)` small-slice boundaries; one containing that symbol can be
   absorbed into at most `min(r,6)`. Since every extra word is itself a
   projection of at least one small slice, it cannot absorb that source slice's
   boundary. Subtracting one source is conservative, giving caps

   ```text
   M0 = max(0, min(r,5) - 1),   M1 = max(0, min(r,6) - 1).
   ```

   An exact small DP over active incidences and the aggregate budget
   `M0*x + (M1-M0)*f_1` minimises the residual. Code:
   `combined_slice_residue.py`.

The combined calculation gives

```text
Plain recursion survivors: 482 of 30295 (partition,P) pairs
Ordinary combined survivors: 9 pairs across 4 partitions
After source-corrected extra-word budget: 1 pair across 1 partition
(296, (16, 10), 16)
```

The remaining state `(16,10), P=16` is closed by plain recursion alone, as
follows.

## Closing `(16,10), P=16` by plain recursion

Here the projection pool is the 16-point large slice itself, so for the
10-point small slice `B subset Q`,

```text
|N(S)| = 70 + |dQ| + |d(B) \ Q|,     Q in A(9,4), |Q|=16, |B|=10.
```

Using plain recursion at `A(9,4), R=16`, the only state with bound at most
`131` is `(8,8), P=8` with bound `128` (verified by
`list_low_slice_states.py 5 4 16 131`). Thus if `|dQ|<=131`, every coordinate
of `Q` uses exactly two symbols, each eight times; the four symbol pairs must
be disjoint, so `Q` is an embedded binary 4-box `Q_4`.

* **Box case.** Let `C=Q_4 \ B`, `|C|=6`. For each coordinate line, an
  occupied line contributes `m-1=4` external neighbours, and a line is
  unoccupied exactly when both its box endpoints lie in `C`. Hence

  ```text
  |d(B) \ Q_4| = 4 * sum_p |pi_p(B)| = 4*(32 - e_{Q_4}(C)).
  ```

  The maximum number of cube edges induced by six vertices of `Q_4` is `7`
  (split by one coordinate and use the elementary 3-cube and 2-cube bounds),
  so `sum_p |pi_p(B)| >= 25` and `|d(B)\Q_4| >= 100`. Also `|dQ_4|=128`, giving

  ```text
  |N(S)| >= 70 + 128 + 100 = 298.
  ```

* **Non-box case.** Since the only state `<=131` forces the box, any non-box
  `Q` has `|dQ|>=132`. Plain recursion gives `|d(B)|>=102` at `A(9,4), R=10`;
  at most the six points of `Q\B` can absorb `B`'s boundary inside `Q`.
  Therefore

  ```text
  |N(S)| >= 70 + 132 + (102-6) = 298.
  ```

This closes `(16,10), P=16` without the lifted profiles, the
maximum-defect classification, or the folded-compression/narrow reductions.

The separate star state `(21,1^5), P=21` is covered by the rooted concentration
argument in `rooted-profile-analysis.md` (and the current combined bound also
reaches at least `298`); all other states are at or above `298` by the
combined bound.

## Verification status

| Check | Script / run | Result |
| --- | --- | --- |
| Exact slice identity on random sets, `A(10,5)` and `A(9,4)` | `check_slice_identity.py` | 0 failures |
| Plain recursion independently reimplemented from the identity | `check_plain_recursion_independent.py` | matches; 482 pairs / 95 partitions reproduced |
| Rooted `A(8,3)` bound vs exhaustive ball subsets, `d=0..15` | `check_rooted83_ball.py` | equal at every `d` |
| Rooted `A(8,3)` bound beyond the ball (annealed) | `check_rooted83_anneal.py` | 0 violations; tight at `a=17,d=15` |
| Profile vs annealing, `A(8,3)` and `A(9,4)`, `R=2..26` | `regress_profile_vs_anneal.py` | 0 violations |
| Per-state gate, `A(10,5) R=26`, star/ball/box seeds | `regress_state_bound_a105.py` | 0 violations; ball seeds hit `N=298` with zero slack at `(13,13)`, `(14,12)` |
| Per-state lift family, `(18,2,2,1^4)`-type states | `regress_state_bound_a105.py ... lift` | 0 violations (light sample: 112 states) |
| Independent reimplementation of combined bound | `independent_combined.py` | matches all 30,295 canonical per-state values exactly; same 1 survivor |
| Lean formalisation | — | not done (slice identity and plain recursion first) |

Passing these finite checks is computational evidence plus the written
inequalities; it is not a Lean certificate. The mathematical proof rests on
the exact slice identity, the proved recurrences, the BFS-checked layer
constants, the LP dual-bound tables, and the finite state coverage above.
