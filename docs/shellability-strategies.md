# Shellability of maximum-defect sets: strategies

Status as of 2026-12-03: open. Neither a general proof nor a counterexample is
known. This note records two strategies, which results are proved, which results
have only been checked numerically, and what to do next.

## Setting

For `S ⊆ A(n,k)` with `|S| = R`, let `U` be the number of distinct coordinate
roots and `D(S) = Rk − U` the defect. A coordinate-`p` fibre is the set of
vertices of `S` that agree off coordinate `p`. A fibre of size `m` contributes
`m − 1`, so `D(S) = Σ_fibres (m − 1)`. The maximum defect is

    E(R) = Σ_{i<R} popcount(i).

`S` is **shellable** if `D(S) = E(R)` and either `R = 1`, or some vertex `v` has
`D(S − v) = E(R − 1)` and `S − v` is shellable.

Shellability is the remaining hypothesis behind the `R ≤ 32` collision audit
(`docs/small-exact-profile-results.md`, the "Update: audit extended to R=32"
section). That section also shows that shellability implies the five-active-
coordinate cap.

Let `s(v)` be the number of coordinates whose fibre through `v` contains another
point of `S`. Removing `v` lowers the defect by exactly `s(v)`. So `v` can be
removed while keeping maximum defect iff `s(v) = q`, where
`q = popcount(R − 1) = E(R) − E(R − 1)`. The bound `D(S − v) ≤ E(R − 1)` gives
`s(v) ≥ q` for every vertex of a maximum-defect set.

## Strategy 1: averaging (proved, but only partial)

**Identity.** `Σ_{v∈S} s(v) = Σ_{nonsingleton fibres} m = D(S) + N`, where `N`
is the number of nonsingleton fibres. Since `N ≤ D(S)`, the sum is at most
`2E(R)`.

**Consequence.** Suppose no vertex is removable, so every `s(v) ≥ q + 1`. Then
`R(q + 1) ≤ E(R) + N ≤ 2E(R)`. Hence

> if `R(q + 1) > 2E(R)`, every maximum-defect `R`-set has a removable vertex.

**This does not give an induction.** The condition fails at

    R = 5, 9, 10, 11, 13, 17–23, 25–27, 29, 33–47, 49–55, 57–59, 61, ...

and 9,908 of the sizes up to 10,000 fail it. For the failing sizes below 12, the
identity forces the following structure on a set with no removable vertex:

| R   | q   | E(R) | forced structure                                                                                         |
| --- | --- | ---- | -------------------------------------------------------------------------------------------------------- |
| 5   | 1   | 5    | `N = 5`: every fibre is a pair and every `s(v) = 2`                                                      |
| 9   | 1   | 13   | `N ≥ 5` (weak)                                                                                           |
| 10  | 2   | 15   | `N = 15`: every fibre is a pair and every `s(v) = 3`                                                     |
| 11  | 2   | 17   | `N = 16`: one triple fibre, every `s(v) = 3`; or `N = 17`: every fibre is a pair, `s(v) ≥ 3`, `Σ s = 34` |

**All-pairs cases as graphs.** A pair fibre in coordinate `p` is an edge of
`A(n,k)` in direction `p`. "Every fibre is a pair" therefore means that no line
meets `S` three or more times, that each coordinate's edges inside `S` form a
matching, and that `s(v)` is the degree of `v` inside `S`.

- `R = 5`: a 2-regular induced subgraph. A triangle lies on one line, which
  would be a triple fibre, so the only candidate is a 5-cycle whose consecutive
  edges use different coordinates.
- `R = 10`: a cubic induced subgraph whose edges are properly coloured by
  coordinate.
- `R = 11`: similar, plus the one-triple variant.

A search that only builds these structures is much smaller than enumerating
every subset. It could settle `R = 5, 10, 11` in hosts where
`src/max_defect_exhaustive.cpp` times out, such as `A(8,4)` at `R ≥ 9`.

## Strategy 2: splitting by a coordinate (proposed)

**Slice identity (exact).** Fix a coordinate `p` and let
`S_c = {v ∈ S : v_p = c}` with `a_c = |S_c|`. A fibre in direction `q ≠ p` keeps
`v_p` fixed, so it lies inside one slice. Hence

    D(S) = Σ_c D'(S_c) + (R − |π_{−p}(S)|),

where `D'` is the defect in the other `k − 1` coordinates. Each slice projects
injectively, so `|π_{−p}(S)| ≥ max_c a_c`.

**Lemma A (several slices at once).**
`E(Σ a_c) ≥ Σ_c E(a_c) + Σ_c a_c − max_c a_c`. Already proved in Lean as
`E_seq_list_sum_le` (with `y` the maximum part), in
`proofs/Arrangement/ArrangementExtraconnectivity.lean`. It generalizes the
two-slice lemma `E_add_min_le`. Together with the slice identity, it is the
"algebraic squeeze" behind the Lean defect bound `D ≤ E(R)`. Strategy 2 asks
only what equality in that squeeze forces.

**Lemma B (when two-way equality holds).** Take `1 ≤ a ≤ b` and let
`T = 2^{⌊log₂ b⌋}`. Then `E(a + b) = E(a) + E(b) + a` iff one of these holds:

- `a = b`;
- `b` is a power of 2;
- `a ≥ T` and `(a − T, b − T)` is an equality pair (treat `a − T = 0` as an
  equality pair).

Checked for every `1 ≤ a ≤ b < 400`, with no exceptions. Examples of equality
partners: `b = 7 → {4, 6, 7}` and `b = 13 → {8, 12, 13}`. Proved in Lean as
`E_add_min_eq_iff` in `proofs/Arrangement/EseqEqualityResearch.lean`.

**Consequences of maximum defect.** If `D(S) = E(R)`, every inequality above is
tight, and this holds for every coordinate `p`:

1. every slice `S_c` has maximum defect for its size (in `k − 1` coordinates);
2. `|π_{−p}(S)| = max_c a_c`, so every slice's projection lies inside the
   largest slice's projection;
3. `(a_c)` is an equality configuration for Lemma A, which Lemma B restricts.

The averaging argument ignores this structure, and that is why it fails at the
sizes listed in Strategy 1.

**Shelling step (open lemma).** Under an induction hypothesis on `k`, a
maximum-defect slice `S_c` has a vertex `v` that can be removed while keeping
that slice at maximum defect. Removing `v` lowers the slice's defect by
`popcount(a_c − 1)`. The cross term `R − |π_{−p}(S)|` drops by 1 if `π_{−p}(v)`
is still covered by another slice; if this projection disappears, the cross term
stays the same. To show:

> In every equality configuration from points 1–3, some slice and vertex give a
> total drop of exactly `popcount(R − 1)`.

This is a finite question about binary arithmetic plus the nesting in point 2.
It avoids searching arbitrary sets, but the unique-largest-slice case still
depends on whether a removable vertex's projection is covered by another slice.
The size partition alone does not determine that coverage.

**Arithmetic scan.** Reproduce with
`python3 scripts/check_shelling_slice_arithmetic.py --max-r 64 --pair-check 400`.
The script checks Lemma B's recursive criterion against `E` for all
`1 ≤ a ≤ b < 400`, generates equality partitions, and verifies the multi-slice
equality directly. Excluding single-slice partitions, the classification is:

| case                                                                | through R=40 | through R=64 |
| ------------------------------------------------------------------- | -----------: | -----------: |
| tied-largest configurations with a covered size-compatible deletion |           43 |           63 |
| unique largest, smaller slice with `popcount(a−1)+1=q`              |           44 |           80 |
| two slices `(M,b)`, `M>b`, `popcount(M−1)=q`                        |           26 |           49 |
| unclassified configurations                                         |            0 |            0 |

The first category may use a smaller slice's compatible size; tied largest
projections ensure coverage.

**Proved: a unique largest slice forces two slices.** If the largest slice size
`a` is unique and at least two other slices are nonempty, the multi-slice bound
is strict. Let `S` be the tail sum and `M` the tail maximum. Then `M < S` (two
positive tail parts) and `M < a` (uniqueness), so

    Σ E(a_i) + S ≤ E(a) + E(S) + M < E(a) + E(S) + min(a,S) ≤ E(a+S),

using `E_seq_list_sum_le` on the tail and `E_add_min_le`. Lean:
`E_list_strict_of_unique_max` in `proofs/Arrangement/EseqEqualityResearch.lean`.
So every unique-largest equality configuration has exactly two slices, and Lemma
B classifies its sizes. The scan's "unique largest" rows are all two-slice
partitions; this is now a theorem, not an observation. The single-slice
partitions (63 of the 255 through `R=64`) are trivial coordinate splits. In
every two-slice leftover, the pair has the same-block form

    b < M < 2T,   T = 2^{⌊log₂ b⌋},

so both slices lie in one dyadic block `[T, 2T)`. This follows from the proved
Lemma B for every leftover: let `T` be the highest power of two at most `M`. If
`M` were a power of two, the popcount equality would give
`popcount(b−1)+1=popcount(R−1)`, so the smaller slice would supply a covered
deletion, contradicting that the pair is a leftover. Thus `M` is not a power of
two; Lemma B then forces `b ≥ T`, and by definition `M < 2T`. The scan confirms
this deduction for all leftovers through `R=64`.

**Proved: tied-largest configurations have a size-compatible drop.** If the
maximum part is repeated, the arithmetic drop exists as well.

- With at least three slices, take the smallest slice `s` and let `B` be the sum
  of the rest. Equality forces `E(s+B) = E(s)+E(B)+s`, so Lemma B gives
  `EqPair s B`. Since `B ≥ 2s`, the `diag` and `shift` cases are impossible, so
  `B = 2^j` and `E_seq_two_pow_add` at `s` and `s−1` gives
  `popcount(s−1)+1 = popcount(s+B−1)`. Lean: `smallest_slice_drop`.
- With exactly two slices, repeated maximum means both are `a`, and
  `popcount(a−1)+1 = popcount(2a−1)` because `2a−1 = 2(a−1)+1`. Lean:
  `two_equal_slices_drop`.

These results identify a slice size whose covered removal has the required drop;
they do not by themselves prove shellability. Turning the size into an actual
vertex also uses that the slice has maximum defect, the inductive shellability
claim in one fewer coordinate, and projection coverage. The slice defect and
nesting conclusions follow from equality in the coordinate-split bound; in
finite hosts they are also checked by `sliceDfail` and `nestfail`. Thus the tied
case's arithmetic is proved, while its geometric shelling step remains part of
the induction rather than a consequence of the popcount lemmas alone.

**Uncovered-removable source check.** `src/max_defect_exhaustive.cpp` now also
checks each two-slice leftover directly. For every maximum-defect set and every
coordinate whose slice sizes are a leftover `(M,b)`, it tests whether the larger
slice has a vertex that is removable inside that slice and whose projection is
not covered by the smaller slice. In `A(6,3)` this found

|   R | maximum-defect sets | max-defect orbits | leftover checks | leftover orbits | failures |
| --: | ------------------: | ----------------: | --------------: | --------------: | -------: |
|   5 |              10,800 |                 4 |          17,280 |               4 |        0 |
|   9 |               2,160 |                 1 |           4,320 |               1 |        0 |
|  10 |               1,080 |                 1 |           1,080 |               1 |        0 |

Orbits are under symbol and position permutations (`S_6 × S_3`). The raw check
counts repeat configurations across these symmetries and across coordinates;
they are not independent samples. In total these three rows cover six leftover
orbits. All three runs also reported zero `leftover_shape_fail` and zero
`leftover_fail`. Reproduce an individual row with, for example,
`./bin/max_defect_exhaustive 6 3 9 --orbits`. The larger-host run `A(7,3), R=9`
still times out, so there is no higher-dimensional evidence yet. The
unrestricted search is particularly degenerate at `k=3`, where each slice has
only two coordinates.

There are no leftover pairs at `R = 6,7,8`, and `A(6,3)` has no maximum-defect
set at `R = 11`. This is finite-host evidence for the geometric claim, not a
proof.

The open lemma therefore reduces to the following two-slice statement. Let `B`
and `L` be maximum-defect sets in the slice space, `B ⊂ L`, with `|B|=b` and
`|L|=M` from a leftover pair. Then `L` has a removable vertex outside `B`. The
smaller projection has size `b` inside the larger slice's `M`-point projection,
leaving `M−b` uncovered vertices. The open claim is that at least one of them is
removable from `L` while preserving its maximum defect. The finite arithmetic
scan does not establish this geometric fact.

## Strategy 3: direct one-step collision inequality (finite-host search)

The prefix audit tests the collision increment only along the maximum-defect
sets it generates. `src/collision_step_exhaustive.cpp` instead enumerates every
maximum-defect `(R−1)`-set in a selected host and every vertex extension that
raises defect by `popcount(R−1)`. It checks

    X(S ∪ {v}) − X(S) ≤ 1 + bit_length(R−1) − 2·popcount(R−1).

This removes the prefix-shellability assumption from the finite-host check of
the local inequality. It does not establish shellability, and its results do not
cover other hosts. The root-count pruning relies on the general maximum defect
theorem `D ≤ E(R)`, already proved in Lean.

In `A(6,3)`, the tool found no violations for `R=9` (90 parents, 2,160
transitions; maximum increment 1 versus target 3) or `R=10` (2,160 parents,
2,160 transitions; maximum increment −1 versus target 1). These are checks of
the local inequality in that host, not a proof for all maximum-defect sets.

**Background (unchecked).** On `{0,1}^k` the defect is the induced edge count,
and `E(R)` is the classical maximum (Harper, Bernstein, Hart). Look for
published characterisations of the extremal sets before reproving the binary
case.

## Computational evidence so far

Exhaustive runs of `src/max_defect_exhaustive.cpp` in `A(6,3)`. These enumerate
every `R`-subset, with no root pinning and no connectivity requirement, and
report any set with `D > E(R)` as a witness:

| R   | max-defect sets | not one-step shellable | max X | X_H | slice-defect failures | nesting failures | size-equality failures |
| --- | --------------- | ---------------------- | ----- | --- | --------------------- | ---------------- | ---------------------- |
| 6   | 2520            | 0                      | 2     | 2   | 0                     | 0                | 0                      |
| 7   | 720             | 0                      | 2     | 2   | 0                     | 0                | 0                      |
| 8   | 90              | 0                      | 0     | 0   | 0                     | 0                | 0                      |

Together with the recursive check at `R = 7`, this establishes shellability
through `R = 8` in `A(6,3)`. In `A(8,4)` at `R = 9` the search did not finish in
10 s. The local inequality `ΔX ≤ 1 + bit_length(t) − 2·popcount(t)` held along
every prefix generated by `max_defect_audit.py` up to `R = 32`; Strategy 3
records additional exhaustive checks for all transitions at two sizes in one
host. Neither check proves the inequality for every host and every
maximum-defect transition.

Lemma B is now proved in the non-root research file
`proofs/Arrangement/EseqEqualityResearch.lean` (`E_add_min_eq_iff`, no `sorry`).
Check it with

```bash
cd proofs && lake env lean Arrangement/EseqEqualityResearch.lean
```

The arithmetic scan above remains an independent check of the statement.

## Next steps

1. Resolve the remaining coverage/removable-vertex condition in the unique
   largest-slice cases, specifically the two-slice leftovers `(M,b)` with
   `b < M < 2T`. The tied-largest arithmetic case is now settled by
   `smallest_slice_drop` and `two_equal_slices_drop`.
2. Write a targeted search over all-pairs fibre structures for `R = 5, 10, 11`
   (Strategy 1). This is independent of Strategy 2.
3. Optionally package the full equality classification of `E_seq_list_sum_le`.
   The pieces are now formalized: unique-largest equality has two slices
   (`E_list_strict_of_unique_max`); three or more slices force a tied maximum
   (`three_slices_tied`); and the tied arithmetic drops are
   `smallest_slice_drop` and `two_equal_slices_drop`. The tied geometric step
   still needs the slice-maximality, induction, and coverage arguments listed
   above.
