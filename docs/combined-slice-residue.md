# Combined slice bounds: residue at `A(10,5), R=26`

Status 2026-12-14. This note records the combined sound slice bounds and the
source-slice correction. The unresolved slice residue is reduced to a single
state, `(16,10), P=16`, which is closed separately by a binary-box/non-box case
split (see `proofs/Arrangement/A105SliceClosureResearch.lean`).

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

These are outputs of the Python state evaluators, not yet a Lean theorem
covering every slice state. The exceptional `(16,10), P=16` state does have a
separate Lean closure in `A105SliceClosureResearch.lean`; what remains missing
is a formal bridge showing that every actual set in one of the other states is
bounded by this combined evaluator (or by the corresponding rooted and budget
lemmas). Thus this table is proof-development evidence and a roadmap for
closing `hres`, but does not itself discharge
`A105ResidualBridgeResearch.hres`.

## Keep the two residue audits distinct

There are two different enumerations in the repository. The Python combined
pipeline above uses the stronger rooted, degree, and source-corrected symbol
budget relaxations and reports one remaining state, `(16,10), P=16`. The
Lean-backed plain-recursion audit instead evaluates `phi94ext` against
`closedTargetsAll`: it has 88 omitted partition shapes and 461 sub-298
`(partition,P)` states. It does not apply the combined relaxations. Its
reproducible C++ output is in
[`docs/verification-results/a105-slice-audit.txt`](verification-results/a105-slice-audit.txt),
and the focused plain-residue run can be regenerated with
`make audit/plain-residual` (its transient log is under `.tmp/logs/`). These
counts are not competing answers to the same calculation and must not be
substituted for one another.

The same C++ arithmetic audit checks the proposed `A(9,4)` plain slice bound
for volumes 27–38, with each child slice capped at 22 and the exact
`phi83better` table read from Lean. Across 1,141,567 feasible `(partition,P)`
states with `P <= 31`, the minimum is 173, so the arithmetic threshold 149
passes. This is only a finite arithmetic check of the stated recurrence; the
Lean graph-level slice theorem and the fiber-cascade hypotheses are still
needed before it yields a component-remainder result.

The audit also checks the proposed two-piece envelope
`phi(1)=15`, `phi(2)=24`, `phi(q)=2q+26` for `3<=q<=22`. It is pointwise
below the parsed `phi83better` values, and its minimum slice bound over
`R=27..38` is 157. This makes a compact arithmetic proof plausible, but the
finite check is not itself that Lean proof.

For the unrestricted `A(9,4)` sizes 27–33, setting child-profile values above
26 to zero is too weak: the resulting minima are only 129–135. Recursing the
plain bound from the exact `A(6,1)` profile instead gives computed lower
profiles `A(7,2): 9,8,7,6,5,4,3` and `A(8,3):
81,80,83,84,85,85,87` on sizes 27–33. The resulting `A(9,4)` minima are
173, 177, 181, 186, 190, 189, and 194. This still clears the proposed
unrestricted threshold 173 (tightly at R=27) arithmetically; a Lean soundness
bridge for these extended recurrences remains to be written.

Finally, the `A(10,5)` window audit assumes every remainder slice has size at
most 26 and that the sum of its `phi94ext` slice lower bounds is at most 297.
Under those explicit constraints, plain recursion has no sub-298 states for
`R=33..42`; the remaining arithmetic states are at `R=27..32`. These
constraints depend on the unproved component cascade, so this is not yet a
profile theorem on those volumes.

## General analytic slice-envelope theorem

`proofs/Arrangement/SliceEnvelopeResearch.lean` now proves the partition-free
arithmetic behind the plain recursion:

- `plainBound_eq_occupied` rewrites `plainBound` in terms of the number `t` of
  nonempty slices, the total child-profile value `S` on nonempty slices, and
  the useful absorption `U` on nonempty slices:
  `plainBound = (N+1-K-t)P + S + max U ((K-(N+1)+t)P)`.
- `envelope_le_plainBound` derives a closed parent lower bound from any
  pointwise child envelope
  `phi(q) >= alpha*q + beta + (if q=1 then delta1 else if q=2 then delta2 else 0)`.
- `envelope_pool_le_plainBound` adds the empty-slice pool term
  `(N+1-K-t)P` when `K+t <= N+1`.
- `envelope_deficit_le_plainBound` handles piecewise envelopes that exceed a
  linear baseline on large slices but sit slightly below it at sizes 1 and 2.
- `plainBound_lower_of_envelope_and_absorption` combines a profile bound with
  a lower bound on the useful-absorption term.
- `plainBound_ge_max_occupied_and_pool` merges the occupied profile sum with
  the useful-absorption term into the monotone two-branch bound
  `plainBound >= max (sum phi) ((N+1-K-t)P + sum max (phi q) (P-q))`;
  unlike keeping absorption separate, this needs no upper bound on `phi`.
- `plainBound_8_3_ge_157` is the analytic `A(9,4)` middle-range bound on
  `plainBound`:
  for every `R >= 27` and every `P`, if the nine slice sizes satisfy
  `a_s <= min(22,P)` and `phi(1)>=15`, `phi(2)>=24`,
  `phi(q)>=2q+26` for `3<=q<=22`, then `plainBound 8 3 R P a phi >= 157`.
  The arithmetic core `a94_envelope_arith` splits on the number `c3` of
  slices of size at least `3` and closes each remaining case with `omega`;
  no `P <= 31`, `P >= 5`, or `R <= 38` cap is needed.  In particular the
  `P=3,4` edge cases are covered by the `c3 >= 4` branch.

These are general inequalities; they do not enumerate partitions or pools.  The
C++ auditor's `envelope-sharpness` mode tests their arithmetic on small cases:
for 276,180 small `(slice_count, K, R, P, partition)` states with linear child
profiles, the exact plain bound is never below the analytic bound, with minimum
slack 0 and 205,295 sharp equality states.

For the piecewise `A(9,4)` envelope `phi(1)=15`, `phi(2)=24`,
`phi(q)=2q+26` (`3<=q<=22`), the same mode evaluates the short closed-form
lower bound over the 1,163,563 feasible `R=27..38`, `P<=31` states.  Its minimum
is 157 at `(12,12,1,1,1)`, `P=12`, matching the exact plain bound for the
envelope profile at that state; the absorption refinement has no failures on
the checked states.  The analytic theorem above now proves this `plainBound` inequality for all
`R >= 27` and all `P`, under the stated slice-size and envelope hypotheses; the finite C++ sweep remains as independent arithmetic
corroboration and sharpness evidence rather than the proof.


`proofs/Arrangement/SliceProfileBridgeResearch.lean` connects this arithmetic
bound to actual sets in `A(9,4)` using `plainBound_le_external_neighbors` and
`phi83better_sound`:

- `A94_external_neighbors_ge_157_of_slice_cap`: any `S ⊆ A(9,4)` with
  `|S| ≥ 27` and every slice size at most `22` has `|∂S| ≥ 157`.  The
  projection-pool cap `a_s ≤ P` is automatic from `sliceAt_subset_pool`.
- `A94_external_neighbors_ge_157_of_pool_cap`: if `|projectionPool S| ≤ 22`,
  the slice cap is automatic.
- `boundary_profile_9_4_ge_157_of_slice_cap`: if every `R`-set in `A(9,4)`
  obeys the slice cap and an `R`-set exists, then `Φ_{9,4}(R) ≥ 157`.

The remaining gap is the heavy-slice case `a_s > 22`; the graph-level theorem
is thus a slice-cap bridge, not yet the unrestricted `A(9,4)` middle-range
profile theorem.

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

## Why the absorption caps are upper bounds

For each slice `Q_i`, write `a_i=|Q_i|`, and let `f_i` count words in the
projection pool `P` containing its slice label. Every projection word has
length `k-1`, so `sum_i f_i=(k-1)P`; an active slice has `f_i<=P-a_i`, since its
own words all avoid its label. The boundary of `Q_i` inside its slice graph
has at least `Phi(a_i)` points. At most `P-f_i-a_i` of them can lie in `P`, so
their residual contribution is at least

```text
max(0, Phi(a_i) - (P - f_i - a_i)).
```

If `Q_1` has maximum internal degree `Delta`, a source point in
`Q_i intersect Q_1` absorbs at most `Delta` points of `Q_1`. A source point
outside `Q_1` and not containing the large-slice label has at most
`(k-1)*min(m-1, Delta+1)` neighbors in `Q_1`: there are `k-1` coordinate
lines, each has at most `Delta+1` points of `Q_1`, and the label exclusions
leave at most `m-1` candidates per line. If the source contains the
large-slice label, only its one label-removing line can reach `Q_1`, with at
most `min(m,Delta+1)` candidates. For the used `m=5`, `k=3,4,5` this last cap is
no larger than `(k-1)*min(m-1,Delta+1)`. Thus for a slice of size `b`, its
absorption into `Q_1` is at most

```text
b*min(Delta,(k-1)*5)
+ min(b,x)*max(0,(k-1)*min(4,Delta+1)-min(Delta,(k-1)*5)),
```

where `x=P-|Q_1|`. At most `x` further boundary points can be absorbed by the
extra projection words `P\\Q_1`, since these are distinct words. This yields
the `degree_augmented_slice_lower_bound` cap. The global-`e` cap follows by
replacing each source point's `Q_1` degree by the maximum `e` over all tuples
and using the uniform line/label cap `max(4(k-1),5)`.

The finite incidence minimisation is exact for this relaxation. For an active
slice, put `c_i=phi_i-P+a_i`, `floor_i=max(0,phi_i-C_i)`, and
`b_i=max(c_i,floor_i)`, where `C_i` is its absorption cap. Its residual is
`b_i+max(0,f_i-u_i)`, with
`u_i=min(P-a_i,max(0,b_i-c_i))`. The inactive labels have zero cost and
capacity `P` each. Since `sum_i f_i=(k-1)P`, the active labels must carry at
least `max(0,(k-1)P-(n-s)P)` incidences. All active incidence totals between
zero and their summed capacities are attainable in this relaxed integer
allocation, so its minimum residual is the sum of the `b_i` plus the excess of
that required active quota over `sum_i u_i`, floored at zero. This is the
closed expression used by `unified_slice_bound` and
`degree_augmented_slice_lower_bound`.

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
The remaining state `(16,10), P=16` is closed by the binary-box/non-box case
split in `proofs/Arrangement/A105SliceClosureResearch.lean`
(`slice_state_16_10_P16_ge_298`).
