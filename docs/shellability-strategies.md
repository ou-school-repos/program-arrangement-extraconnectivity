# Shellability of maximum-defect sets: strategies

Status as of 2026-12-13: shellability now has a second, shorter proof via the
classification in
[maximum-defect-classification.md](maximum-defect-classification.md). Every
maximum-defect set is either a binary ball or a ternary lift of one, and both
shapes shell by removing a binary-order maximum. This route replaces the
two-slice/Lemma F analysis by the classical edge-isoperimetric equality case,
and it recovers symbol rigidity as a corollary rather than assuming it. It is
paper-level, not Lean.

The 2026-12-08 proof remains below: Strategy 2 contains a host-independent,
set-theoretic argument, checked line by line with no false step; the exact slice
identity/tightness consequences and Lemma D are prose-only.

The local collision increment in Strategy 3 is substantially advanced. A
**symbol-rigidity theorem** (proved below) gives, for every maximum-defect set
`S` of size `m`,

    Σ_q (|π_q(S)| − 1) = bit_length(m − 1).

This proves Lemma (A), the non-power remainder lemma (exactly), and the subcube
lemma's arithmetic structure in one stroke. The blocked-mate injection is
replaced by the valid-box weighting. The tied-largest three-slice collision case
is reduced to a single finite structural statement, Lemma F (a favourable
shared-root coordinate), which holds in every checked transition.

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

**Shelling step (proof below).** Under an induction hypothesis on the set size,
a maximum-defect slice `S_c` has a vertex `v` that can be removed while keeping
that slice at maximum defect. Removing `v` lowers the slice's defect by
`popcount(a_c − 1)`. The cross term `R − |π_{−p}(S)|` drops by 1 if `π_{−p}(v)`
is still covered by another slice; if this projection disappears, the cross term
stays the same. To show:

> In every equality configuration from points 1–3, some slice and vertex give a
> total drop of exactly `popcount(R − 1)`.

The size partition determines which case applies. The two-slice leftover case is
resolved by the defect-subadditivity argument recorded after the arithmetic
scan.

**Arithmetic scan.** Reproduce with
`python3 scripts/check_shelling_slice_arithmetic.py --max-r 128 --pair-check 400`.
The script checks Lemma B's recursive criterion against `E` for all
`1 ≤ a ≤ b < 400`, generates equality partitions, and verifies the multi-slice
equality directly. For leftovers it also checks the characterization
`0 < M−b < 2^{ν₂(b)}` and the identity `E(b+i)−E(b) = i·popcount(b)+E(i)` used
in Lemma C. Excluding single-slice partitions, the classification is:

| case                                                                | through R=40 | through R=64 | through R=128 |
| ------------------------------------------------------------------- | -----------: | -----------: | ------------: |
| tied-largest configurations with a covered size-compatible deletion |           43 |           63 |           127 |
| unique largest, smaller slice with `popcount(a−1)+1=q`              |           44 |           80 |           192 |
| two slices `(M,b)`, `M>b`, `popcount(M−1)=q`                        |           26 |           49 |           129 |
| unclassified configurations                                         |            0 |            0 |             0 |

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

**Proved: no equality partition has four or more slices.** Let `s ≤ t` be the
two smallest slices and `l` the remaining slices, with `l` nonempty. Tightness
of the tail bound makes `t :: l` an equality configuration, so applying
`smallest_slice_drop` to `s` and then to `t` gives two powers of two whose sums
contradict the inequality `t + Σl ≥ 2t`. Lean: `no_four_slices` in
`proofs/Arrangement/EseqEqualityResearch.lean`.

These results identify a slice size whose covered removal has the required drop.
They become a shelling step as follows. Equality in the coordinate-split bound
makes each slice maximum-defect and makes each slice projection lie inside the
largest slice's projection. The induction hypothesis supplies a removable vertex
in the chosen slice, and nesting (or the equality of the largest projections)
makes that vertex covered. Thus the tied case is settled once the induction is
stated over all smaller set sizes and all hosts; its arithmetic part is exactly
the two drop lemmas above.

**Uncovered-removable source check.** `src/max_defect_exhaustive.cpp` now also
checks each two-slice leftover directly. For every maximum-defect set and every
coordinate whose slice sizes are a leftover `(M,b)`, it tests whether the larger
slice has a vertex that is removable inside that slice and whose projection is
not covered by the smaller slice. In `A(6,3)` this found

|   R | maximum-defect sets | max-defect orbits | leftover checks | leftover set-orbits | failures |
| --: | ------------------: | ----------------: | --------------: | ------------------: | -------: |
|   5 |              10,800 |                 4 |          17,280 |                   4 |        0 |
|   9 |               2,160 |                 1 |           4,320 |                   1 |        0 |
|  10 |               1,080 |                 1 |           1,080 |                   1 |        0 |

Orbits are under symbol and position permutations (`S_6 × S_3`). The
`leftover set-orbits` column counts sets, not `(set, coordinate)` pairs. The raw
check counts repeat configurations across these symmetries and across
coordinates; they are not independent samples. In total these three rows cover
six leftover set-orbits. All three runs also reported zero
`leftover_shape_fail`, `leftover_qM_fail`, and `leftover_fail`. Reproduce an
individual row with, for example, `./bin/max_defect_exhaustive 6 3 9 --orbits`.

These runs are not support for Lemma D. The `R=5` and `R=9` leftovers have
`c=1`, where `L\{v}=B` and the check is tautological once nesting and slice
maximality hold; the `R=10` leftover has `c=2`, where either point of a
two-point maximum-defect set is removable. The first nontrivial test is
`(11,7,4)` with `c=3`, and `A(6,3)` has no maximum-defect set at `R=11`. The
larger-host run `A(7,3), R=9` still times out, so the table is a regression
check of the upstream slice facts, not evidence for the defect-subadditivity
step.

**Two-slice leftovers (proof).** Let `B ⊂ L` be maximum-defect sets in the
`(k−1)`-coordinate slice space, with `|B|=b < M=|L|` from a leftover pair. Put
`C = L \ B`, `c = M − b`, and write `D` for the slice-space defect.

_Lemma C (leftover arithmetic)._ For a leftover pair `(M,b)`, `b` is even and
`0 < c < 2^{ν₂(b)}`, where `ν₂(b)` is the exponent of `2` in `b`. Consequently
`popcount(b+i) = popcount(b)+popcount(i)` for `0 ≤ i ≤ c`, and

    E(b+c) − E(b) = c·popcount(b) + E(c),
    E(b+c−1) = E(b) + (c−1)·popcount(b) + E(c−1),
    E(b) + E(M−1) + b = E(R−1),          R = b+M.

_Proof sketch._ Trace `EqPair b M` from Lemma B. Strict inequality is preserved
by every `shift`, so the trace cannot end at `diag`; it ends at `pow` or `zero`.
If it ends at `pow`, then `b = P + b₀`, `M = P + 2^j` with `0 < b₀ < 2^j` and
`P` divisible by `2^{j+1}`. The binary summands in `b−1 = P+(b₀−1)` and
`R−1 = 2P+2^j+(b₀−1)` have disjoint supports, so
`popcount(b−1)+1 = popcount(R−1)`, contradicting leftover status. Hence the
trace ends at `zero`. Let `j` be the exponent of the final `shift`, and let `P`
be the sum of all shifted powers. Then `b=P`, `M=P+c` for a residual `0<c<2^j`,
and `2^j ∣ P`: the final shift contributes `2^j`, while all earlier shifts have
larger exponents. Thus `b` is even and `c<2^{ν₂(b)}`. For every `0≤i≤c`, the
binary supports of `b` and `i` are disjoint, so
`popcount(b+i)=popcount(b)+popcount(i)`. Summing these increments gives the
first two displayed `E` identities.

For the last identity, `M−1 = P+(c−1)` and `R−1 = 2P+(c−1)` have disjoint binary
supports, because `2^j ∣ P` and `0≤c−1<c<2^j`. Hence

    popcount(M−1) = popcount(P)+popcount(c−1)
                  = popcount(2P)+popcount(c−1)
                  = popcount(R−1).

Subtracting this value from the two-slice equality `E(R)=E(b)+E(M)+b` gives
`E(b)+E(M−1)+b=E(R−1)`. In particular, a two-slice equality pair is either a
smaller-slice drop or a leftover; there is no unclassified third kind. ∎

The classification is formalized in Lean as `EqPair_leftover_low_block`: from an
equality pair `b<M` and `popcount(b−1)+1≠popcount(R−1)`, it produces `j` with
`2^j ∣ b`, `M−b<2^j`, and also proves `popcount(M−1)=popcount(R−1)`. Since `2^j`
divides `b`, it is at most the largest power of two dividing `b`, namely
`2^{ν₂(b)}`; hence `M−b<2^{ν₂(b)}`. The remaining row identities are checked by
the arithmetic script.

_Lemma D (uncovered removable vertex)._ There is `u ∈ C` with
`D(L \ {u}) = E(M−1)`; every `u ∈ C` is uncovered by `B`.

_Proof._ For each slice coordinate `q`, let `π_{−q}` denote projection to the
other slice coordinates (the same convention as `π_{−p}` above). Set

    C_q^in  = {u ∈ C : π_{−q}(u) ∈ π_{−q}(B)},
    C_q^out = C \ C_q^in.

Because `π_{−q}(C_q^in) ⊆ π_{−q}(B)` and `π_{−q}(C_q^out) ∩ π_{−q}(B) = ∅`,

    π_{−q}(L) = π_{−q}(B) ⊔ π_{−q}(C_q^out),
    π_{−q}(C) = π_{−q}(C_q^in) ⊔ π_{−q}(C_q^out).

Summing over `q` gives the exact identity

    D(L) − D(B) = D(C) + Σ_q |π_{−q}(C_q^in)|.

Also `Σ_q |C_q^in| = Σ_{u∈C} (D(B∪{u}) − D(B))`, and every term is at most
`E(b+1) − E(b) = popcount(b) = r`, since `D(B)=E(b)` and `D(B∪{u}) ≤ E(b+1)`.
Since `D(C) ≤ E(c)`,

    D(L) − D(B) ≤ D(C) + c·r ≤ E(c) + c·r = D(L) − D(B),

where the last equality is Lemma C. Hence all inequalities are equalities:
`D(C)=E(c)`, every `u∈C` increases `D(B)` by exactly `r`, and `π_{−q}` is
injective on each `C_q^in`.

Since `c<R`, the outer strong induction on set size applies to `C` in its
`(k−1)`-coordinate host (with `c=1` as the base case). It gives a removable
vertex `u*`, so `D(C\{u*})=E(c−1)`. Injectivity on `C_q^in` persists after
deleting `u*`, and the exact coordinate identity applied to `B ⊔ (C\{u*})` gives

    D(L\{u*}) = E(b) + E(c−1) + (c−1)·r = E(M−1).

Finally, `u*∉B`, and projection to the slice space is injective on a fixed
coordinate slice, so `u*` is not covered by `B`. Thus deleting `u*` from `L`
keeps the cross term unchanged and lowers the total defect to
`E(b)+E(M−1)+b = E(R−1)`. ∎

**Shelling by induction.** State the claim `P(R)`: every maximum-defect `R`-set
in every host `A(n,k)` has a removable vertex, and deleting it leaves a
maximum-defect `(R−1)`-set. Shellability is `P` applied repeatedly. Prove `P(R)`
by strong induction on `R`, with `n` and `k` arbitrary.

The base case `R=1` is immediate: `D(∅)=0=E(0)`. For `k=1`, `D(S)=R−1`, so
`D(S)=E(R)` is possible only for `R≤3`. The cases `R=2,3` have
`popcount(R−1)=1`, and deleting any vertex gives the required drop. This is the
degenerate base for the slice space. For `R≥2` and `k≥2`, some coordinate splits
`S` into at least two slices, since distinct vertices differ at some coordinate.
Equality in the slice identity makes every slice maximum-defect and makes every
slice projection lie inside the largest slice's projection.

- If the largest slice is tied, use a removable vertex from the smallest slice;
  its projection is covered by the largest projection or by the equal largest
  projections.
- If the largest slice is unique and a smaller slice has a covered
  size-compatible drop, use a removable vertex from that smaller slice.
- If neither applies, the size partition is a two-slice leftover `(M,b)`. Lemma
  D supplies the required uncovered removable vertex in the larger slice.

In each case the deletion has defect `E(R−1)`, and the induction hypothesis
applies to the resulting `(R−1)`-set. This proves shellability. The argument is
set-theoretic; the Lean development currently formalizes the arithmetic (Lemma
B, the slice-size drops, the three-slice tie, the no-four-slices bound, and the
leftover low-bit gap) but not yet the slice identity, its tightness
consequences, or Lemma D.

The defect bound `D(X) ≤ E(|X|)` used in Lemma D is
`sum_unique_roots_lower_bound` in
`proofs/Arrangement/ArrangementExtraconnectivity.lean`. Its proof is the
coordinate-split induction using `E_seq_list_sum_le`; it does not use
shellability or the collision audit, so Lemma D is not circular.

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

The equivalent natural-number statement used for formalization is

    X(S ∪ {v}) + 2·popcount(t) ≤ X(S) + 1 + bit_length(t),   t=|S|.

It is recorded as `CollisionIncrementBound` in
`proofs/Arrangement/CollisionIncrementResearch.lean`; that file proves only the
equivalence with the signed-difference form, not the bound. The thin Python
wrapper `scripts/check_collision_increment.py` builds and runs the existing C++
enumerator once per child size, without duplicating its transition search. For
example, `python3 scripts/check_collision_increment.py 5 2 --max-r 7` checks
1,080 transitions in `A(5,2)` with no violations. This is finite-host evidence
only.

Additional C++ runs on `A(6,3)` for child sizes `R=2,…,8` checked 35,280
transitions with no violations. The bound is attained at several of these sizes,
so the right-hand side appears sharp. These runs remain finite-host evidence.

The exhaustive transition search timed out at 30 seconds for both `A(7,3), R=9`
and `A(7,4), R=9`; neither produced a result. The symmetry-reduced prefix audit
`scripts/max_defect_audit.py --check-dx` reaches larger sizes cheaply. It
checked 223 cumulative prefix transitions for `k=3` through `R=12`, 980 for
`k=4` through `R=20`, 515 for `k=5` through `R=15`, and 494 for `k=6` through
`R=12`, with no violations. Reproduce, for example, with
`python3 scripts/max_defect_audit.py 20 4 --check-dx`. These are only
transitions reached by growth from a singleton (for `k=3` the growth stops at
`R=13`), so they rely on shellability for completeness and are not exhaustive
checks.

In `A(6,3)`, the tool found no violations for `R=9` (90 parents, 2,160
transitions; maximum increment 1 versus target 3) or `R=10` (2,160 parents,
2,160 transitions; maximum increment −1 versus target 1). These are checks of
the local inequality in that host, not a proof for all maximum-defect sets.

**Per-coordinate split.** The checker's `--split[=N]` mode decomposes each valid
step by coordinate. Let `t=|S|`, `p=popcount(t)`, and for each coordinate `q`
where the deleted `q`-root of the added vertex `v` is new, let `c_q` be the
number of vertices on the `q`-line through `v` that already lie in the external
boundary of `S`; set `c_q=0` for covered coordinates. On every enumerated
transition the checker verifies the exact identity

    X(S ∪ {v}) − X(S) = 1_{p≥1} − p + Σ_q c_q.

For `t≥1`, `p=popcount(t)≥1`, so this simplifies to `1 − p + Σ_q c_q`. The `t=0`
step has `p=0` and increment `Σ_q c_q`; its target is `1`. Since the empty
parent has every `c_q=0`, the `t=0` step satisfies the bound directly. For
`t≥1`, the one-step bound is equivalent to

    Σ_q c_q ≤ bit_length(t) − popcount(t),

the number of zero bits of `t` below its leading `1`. The checker reported zero
identity failures in every completed run: `A(5,2)` for `R=2,…,6`, `A(6,3)` for
`R=2,…,10`, `A(7,3)` for `R=2,…,7`, and `A(7,4)` for `R=2,…,4`. In `A(6,3)` the
allowance is attained for `R=2,…,8`; at `R=9,10` the observed maxima are `Σc=1`
versus 3 and `Σc=0` versus 2, which may only reflect the small host. The
counting inequality is checked, not proved. Reproduce with
`python3 scripts/check_collision_increment.py 6 3 --max-r 5 --split`.

The Lean development now proves both identities.
`CollisionIncrementResearch.lean` proves `defectIncrementIdentity`: inserting
`v` raises the defect by `sharedRoots S v`. `CollisionSplitResearch.lean` proves
`collisionSplitIdentity` in the general `v ∉ S` form, without maximum-defect
hypotheses. Consequently `collisionIncrementBound_of_split` needs only the
counting bound, so `ReducedCollisionBound` is the only remaining assumption:

    Σ_{new q} c_q ≤ bit_length(t) − popcount(t).

Both proofs use only the standard axioms. Build the research modules with
`cd proofs && lake build Research`; this non-default target is separate from
`Proofs` and `ProofAudit`.

**Proved on paper: child slices `(2^j,1)`.** Suppose a maximum-defect step
`S → S ∪ {v}` has, at some coordinate `p`, the parent `S` in a single `p`-slice
`L` of size `t`, and `v` in a new `p`-slice, so the child's `p`-slices are
`(t,1)`. Equality in the slice identity gives

    E(t+1) = E(t) + E(1) + 1,

which forces `popcount(t)=1`; equivalently, `(1,t)` is an equality pair only
when `t` is a power of two (Lemma B). Hence `t=2^j` automatically, and this case
has no separate size restriction. Since `S` lies in one `p`-slice, the
`p`-deleted projection is injective on `S`, so `S` is maximum-defect of size
`2^j` in the `(k−1)`-coordinate slice space.

Because `v`'s `p`-symbol is new, its `p`-root is the only root it shares with
`S` (maximum defect gives `popcount(t)=1` shared roots). Let `u∈L` have that
`p`-root. For a new coordinate `q≠p`, each hit `w` counted by `c_q` carries
`v`'s `p`-symbol and is adjacent to some `s∈S`. Since `w` and `s` differ at `p`,
they differ only there, so `s` is determined by `w` and differs from `u` only at
`q`. Distinct hits give distinct `s`, hence

    Σ_{new q} c_q ≤ Σ_{q≠p} (|q-fibre of u| − 1).

Removing `u` from the slice-space set `L` lowers its defect by the number `f(u)`
of non-singleton fibres through `u`, and the defect bound gives
`f(u) ≥ E(2^j) − E(2^j−1) = popcount(2^j−1) = j`. Let `N` be the number of
non-singleton fibres. Then `Σ_u f(u) = D(L) + N` (a non-singleton fibre `F`
contributes `|F|` to the left and `|F|−1` to `D`, so the difference is `N`), and
`N ≤ D(L)`. Since `D(L)=E(2^j)=j2^{j−1}`,

    j·2^j ≤ Σ_u f(u) = D(L) + N ≤ 2D(L) = j·2^j.

All inequalities are equalities: every non-singleton fibre is a pair, and
`f(u)=j` for every `u`. Thus `Σc ≤ j = bit_length(2^j) − popcount(2^j)`, which
is exactly the required bound. This is proved on paper only, and only for the
case `(2^j,1)`.

**Update (2026-12-08).** The symbol-rigidity theorem above supersedes this
`(2^j,1)` argument: it gives the bound directly for every maximum-defect child,
and the valid-box weighting replaces the fibre-mate injection. The power-of-two
branch no longer needs the large-slice witness (`own_only = 0`). For the
tied-largest three-slice collision case, the same box argument goes through once
one has a shared-root coordinate `p` at which `v`'s child slice is not the
unique largest; all checked transitions satisfy this (Lemma F, below).

For the remaining unique-largest two-slice cases, `--split` reports the source
of each hit when the child slice sizes are `(M,a)` with `1<a<M` and `v` lies in
the smaller slice. `big_only` and `own_only` count hits with a parent witness
only in the larger or `v`'s own slice; `both` counts hits with witnesses in
both. The categories are disjoint and sum to `Σc`, while a single hit may have
witnesses in both slices. In `A(6,3)`, a `(4,2)` sample has one
larger-slice-only hit, while a `(4,3)` sample has one hit witnessed from both
slices. In the power-of-two cases checked, `own_only = 0`; for the non-power
case `M = 6` it fails, as recorded below.

**Remaining two-slice case, `1 < a < M`.** Write `M` for the large slice,
`b = a−1` for the smaller slice in the parent, `L` and `C` for the two slices,
and `x ∈ L` for the vertex of `L` with the same `p`-deleted projection as `v`.
Two effects have to be handled. First, a hit on a new `q`-line need not be
witnessed by `L`; it may be adjacent only to a vertex of `C`. Second, even a hit
witnessed by `L` injects into a fibre direction of `x`, but some of those
directions are already covered inside `C`, and the corresponding mates can be
blocked. Both are captured by the target

    Σ_{new q} c_q ≤ f_mate(x) − #{fibre-mates of x in L whose p-partner lies in C},

where `f_mate(x) = Σ_q (|F_q(x)| − 1)` is the number of other points of `L` in a
coordinate fibre through `x`, and `f_dir(x)` is the number of such fibres.
Deleting `x` gives only `f_dir(x) ≥ popcount(M−1)`. Hits inject into individual
fibre-mates, so `f_mate` is the quantity the collision bound needs. For `M=2^j`
this target meets `zeros(t) = bit_length(t) − popcount(t)` as below. For other
`M` it is not sufficient in general, because hits can be own-only.

- **`M = 2^j`.** Averaging gives `f_dir(x)=f_mate(x)=j` exactly, and every
  non-singleton fibre of `L` is a pair. The added vertex shares
  `r = popcount(b)` roots inside `C`; projection nesting places the `C`-mate of
  each such root in a distinct non-singleton fibre of `x` inside `L`. Those `r`
  directions are covered in the parent, so they cannot contribute new-line hits,
  leaving at most `j−r = zeros(t)`. This is proved on paper **provided every hit
  has a large-slice witness**; that witness claim is the remaining gap in this
  branch. It holds in the checked power-of-two cases (`M=4,8`). The `M=6`
  counterexample below is non-power and does not refute this branch.
- **`M` not a power of two.** The injection gives only the lower bound
  `f_dir(x) ≥ popcount(M−1)`, which can exceed `zeros(t)`, so `zeros(M)` is not
  an upper bound on the fibre count. For example `(t,M,a)=(10,6,5)` has
  `zeros(t)=2`, `zeros(M)=1`, `popcount(M−1)=2`; `(21,12,10)` has `2, 2, 3`; and
  `(26,14,13)` has `2, 1, 3`. The blocked-mate plan is not enough: for `M=6` in
  the larger slice space `A(6,3)`, own-only hits occur and
  `hits ≤ f_mate(x) − blocked` fails in 4,320 configurations, although
  `hits ≤ zeros(10)=2` still holds. This branch needs an accounting of own-only
  hits, not only an upper bound on `f_mate(x)`. Embedding `L` in its coordinate
  box `L′` and charging own-only hits to `L′ ∖ L` supports the idea in the
  `(10,6,5)` shape, but the exact valid-box count below is the sharper target.

The witness claim can be checked host-free in slice space. Reproduce with

    python3 scripts/check_slice_witness_lemma.py --n 6 --d 3 --m 4 --b 2

which enumerates maximum-defect `(L,C,v)` configurations in `A(n,d)`, reports
any hit witnessed only by `C`, and counts configurations whose hits exceed
`zeros(t)`. A host vertex on `v`'s line is adjacent to `L` exactly when its
projection lies in `L-bar`; projected distance 1 is host distance 2. (The
version in `c98e115` used distance 1, which made `own_only = 0` hold by
construction, and merged roots across coordinates; its counts are void. Fixed in
`51e81ad`.) The corrected scan at `(m,b)=(4,2)` gives 48 / 240 / 720 / 4,320
configurations in `A(4,2)`, `A(5,2)`, `A(5,3)`, `A(6,3)`, each with one hit,
`own_only = 0` and no bound failures; `A(4,3)`, `A(4,4)` and `A(5,4)` have no
configurations. This matches the exhaustive `A(6,3)` counts and is bounded
evidence only.

**First check at `M=8`.** The exhaustive checker reports 90 maximum-defect
8-sets in `A(6,3)`. The product family produces exactly the same 90 sets, so the
scan is complete for that slice space. Running `--family product` at `m=8`,
`n=6`, `d=3` for `b=1,...,6` covers 17,280 admissible `(L,C,v)` configurations.
Every one has `own_only = 0`, and the maximum hit count equals `zeros(8+b)` in
each case (`2,2,1,2,1,1` for `b=1,...,6`). Reproduce, for example, with

    python3 scripts/check_slice_witness_lemma.py --n 6 --d 3 --m 8 --b 2 --family product

This is the first evidence beyond `M=4`; it is still one slice space and one
generator family, so it is not a proof for general `M`.

**First non-power check: `(t,M,a) = (10,6,5)`.**
`max_defect_exhaustive 5 3 6 --dump-max` yields 180 maximum-defect 6-sets in
`A(5,3)`. Feeding them to the scan with `b=4` gives 720 admissible `(L,C,v)`
configurations, and in every one `f_mate(x) = 2`, exactly one mate is blocked by
`C`, so `f_mate(x) − blocked = 1`. Exactly one hit occurs, `own_only = 0`, and
`zeros(10) = 2`. Thus the blocked-mate bound is tight (`1 = 1`) while the final
allowance is not reached (`1 < 2`); this confirms the arithmetic plan for the
smallest non-power entry instead of finding a counterexample. Reproduce with

    ./bin/max_defect_exhaustive 5 3 6 --dump-max | \
        python3 scripts/check_slice_witness_lemma.py --n 5 --d 3 --m 6 --b 4 --family stdin

The 180 sets are those of `A(5,3)` (liftable to `A(7,4)` after adjoining two
`p`-symbols), not necessarily every maximum-defect 6-set of the larger slice
space, so this is bounded evidence for one shape.

**The witness claim fails for a larger slice space.** Repeating the same exact
scan with all 2,520 maximum-defect 6-sets in `A(6,3)` gives 10,800 admissible
configurations. There are 15,120 hits, including 4,320 own-only hits; however,
`max_hits = 2 = zeros(10)`, so the original collision bound still holds in every
configuration. In 4,320 configurations the intermediate estimate
`hits ≤ f_mate(x) − blocked` fails. For example, take

    L = {(0,1,2),(0,1,3),(0,4,2),(0,4,3),(5,1,2),(5,1,3)}
    C = {(0,1,2),(0,1,3),(5,1,2),(5,1,3)},  v = (0,4,2).

Then `f_mate(x)=2`, one mate is blocked by `C`, and the two hits are one
own-only point `(5,4,2)` and one hit witnessed by both slices. Thus a
large-slice witness is not guaranteed for non-power-of-two `M`, and the
blocked-mate injection alone cannot prove the collision bound in this case.

**Update (2026-12-08).** This is a weighting failure, not a mathematical one.
Replace fibre-mates inside `L` by valid coordinate-box mates of `x`. The
own-only hit `(5,4,2)` is exactly a box mate outside `L`. Symbol rigidity gives
`box_mates(x) ≤ bit_length(M−1)`, and the blocked-mate lemma then yields the
allowance with one unit of slack in the three-slice tied case. The intermediate
inequality `hits ≤ f_mate − blocked` is genuinely false at `M=6` (4,320
configurations in `A(6,3)`), but the final bound has zero failures. Reproduce
with

    ./bin/max_defect_exhaustive 6 3 6 --dump-max | \
        python3 scripts/check_slice_witness_lemma.py --n 6 --d 3 --m 6 --b 4 --family stdin

The checker exits 1 only on a failure of the original allowance or of the box
inequality below. `own_only ≤ lost` and `hits ≤ box_mates − blocked` are
automatic counting consequences, so their failure counters are sanity checks,
not evidence for the hole idea. Own-only hits and unblocked-mate failures are
also diagnostics.

**Hole accounting for the non-power case.** In the `(10,6,5)` shape, every
maximum-defect `L` is either its own coordinate box or the full `8`-cube with
two corners removed: of the 2,520 sets, 1,440 have box size 6 and 1,080 have box
size 8, and own-only hits occur only for the latter. Here `L′` is the set of
_valid_ words of the symbol product `∏_q π_q(L)`: a word that repeats a symbol
is not a vertex of `A(n,3)`, so `L′` can be strictly smaller than the full
product of the side lengths, and `Σ_q (s_q − 1)` only upper-bounds its mate
count. Box membership of an own-only hit is automatic: `w` agrees with `v ∈ L`
in every coordinate except `q` and with its witness `c ∈ C` in coordinate `q`,
so every coordinate of `w` occurs in the corresponding projection of `L`.
Likewise, every hit is a fibre-mate of `x` in the box, and blocked mates lie in
`C`; therefore `hits ≤ box_mates − blocked` is automatic. Neither check supports
the hole idea. The substantive test is `box_mates − blocked ≤ zeros(t)`, where
`box_mates` is the number of _valid_ words of `∏_q π_q(L)` that differ from `x`
in exactly one coordinate, and `blocked` is the number of those words lying in
`C`. This is a statement about the valid box, not about `Σ_q (s_q − 1)`, which
overcounts whenever the symbol product contains words with a repeated symbol. On
all 10,800 admissible configurations:

- `max_own_only = 1`, `max_lost = 1`, and `own_lost_failures = 0`, where `lost`
  counts `x`'s fibre-mates in `L′ ∖ L` (automatic, as above);
- the 360 sets with side lengths `(3,2,1)` and box size 6 give 2,160
  configurations with 3 box mates and `blocked = 2`, so the gap is
  `3 − 2 − 2 = −1`;
- the 1,080 equal-box sets (4,320 configurations) have side lengths `(2,2,2)`
  but box size 6: the coordinate box has 8 words, two of them invalid, so `x`
  has 2 mates; with `blocked = 1` the gap is `2 − 1 − 2 = −1`;
- the 1,080 cube-minus-two-corners sets (4,320 configurations) have side lengths
  `(2,2,2)` and box size 8: 3 mates, `blocked = 1`, so the gap is
  `3 − 1 − 2 = 0`.

An earlier version of the scan counted shared roots once per adjacent point
rather than once per tagged root. That stricter filter discarded the 2,160 valid
`(3,2,1)` configurations and reported a zero count for that group. The counts
above use the corrected root count; the filter is now an assertion, since two
maximum-defect memberships already force `popcount(b)` shared roots.

The scan asserts `box_mates − blocked ≤ zeros(t)` and reports the largest gap
separately by box size and side lengths. It passes for this one admissible shape
in one slice space, tightly for the size-8 cube and with slack for the size-6
boxes; this remains finite evidence, not a proof.

**Two generator families for `(21,12,10)`.** Maximum-defect 12-sets are too
large to enumerate exhaustively, so two structured families give complementary
samples.

_Rectangle family._ `--family rectangle --sides 3,2,2` in `A(7,3)` produces 210
maximum-defect 12-sets, each a full product on disjoint symbol sets and hence
equal to its valid box. For `b=9` there are 5,040 configurations; the box has
side lengths `(3,2,2)`, 4 mates and `blocked = 3`, so the gap is
`4 − 3 − 2 = −1`. The other admissible parents `b=8` and `b=10` give 2,520 and
5,040 configurations, again with gap `−1`, no own-only hits, and
`bound_failures = 0`.

_Nested 8+4 family._ `--family nested-8-4` in `A(8,4)` generates one symmetry
representative of a 12-set formed by nesting a maximum-defect 4-face inside an
8-cube slice, with the two slices on a fourth coordinate. The scan finds 16
admissible `(L,C,v)` configurations. Every one has 2 hits, equal to `zeros(21)`.
The valid coordinate box is a 16-point 4-cube; `x` has 4 box mates and `C`
blocks 2, so `box_mates − blocked − zeros(21) = 0`. The old `L`-mate estimate
fails in all 16 configurations, while the box inequality is tight. There is one
own-only hit per configuration, again covered by the lost-mate and box bounds.
Reproduce with:

    python3 scripts/check_slice_witness_lemma.py --n 8 --d 4 --m 12 --b 9 \
        --family nested-8-4

Neither family enumerates all maximum-defect 12-sets, and no completeness
comparison with `max_defect_exhaustive` is available at this size. They are
finite evidence, not a proof.

The scan now rejects a shape unless both `(M,b)` and `(M,b+1)` are equality
pairs. For `M=6` only `b=4` passes, so the earlier `b=1,2,3` rows are not
maximum-defect shapes and are void.

**Valid-box inequality: exact count.** Write `B = L′`, `S_q = π_q(L)`,
`s_q = |S_q|`, and `occ(a) = #{q : a ∈ S_q}`. A word of `B` differing from `x`
in coordinate `q` is a vertex exactly when its new symbol lies in
`S_q ∖ supp(x)`, so

    box_mates(x) = Σ_q |S_q ∖ supp(x)|
                 = Σ_q (s_q − 1) − Σ_{a∈supp(x)} (occ(a) − 1).

The subtracted term is the explicit repeat-exclusion: symbols of `supp(x)` that
reappear in another coordinate are not available. It vanishes only when the
symbol sets are disjoint. Thus `Σ_q (s_q − 1)` is only an upper bound and is not
a valid substitute for `box_mates`: the disjoint product
`{0,1,2}×{3,4,5}×{6,7,8}` has 27 valid words and a vertex of box-degree 6, while
`bit_length(26) = 5`. Maximum defect is essential to any bound of this form.

**Blocked-mate lemma (proved).** Let `C` and `C ∪ {v}` be maximum-defect of
sizes `b` and `b+1`. Then

    blocked ≥ popcount(b).

Inserting `v` raises the defect by `E(b+1) − E(b) = popcount(b)` (the
defect-increment identity), and this is the number of tagged roots `v` shares
with `C`. In slice space, where `x` and `v` coincide, a point of `C` at distance
one from `x` determines exactly one shared root, namely the root tagged by its
differing coordinate, and distinct shared roots give distinct points. Hence the
number of blocked mates is at least the number of shared roots.

**Arithmetic of the allowance (proved).** Both `(M,b)` and `(M,b+1)` are
equality pairs. Subtracting their identities gives

    popcount(M+b) = popcount(b) + 1.                                   (1)

If `M = 2^j`, then `M < t < 2M` gives `bit_length(t) = j+1 = bit_length(M−1)+1`.
If `M` is not a power of two, let `L = bit_length(M)` and suppose `t < 2^L`.
Write `M = 2^{L−1}+M′` and `t = 2^{L−1}+t′`, where `t′ = M′+b`. The identity
`E(2^{L−1}+r) = E(2^{L−1}) + r + E(r)` turns the equality `E(t) = E(M)+E(b)+b`
into `E(t′) = E(M′)+E(b)`. But the two-slice bound gives
`E(t′) ≥ E(M′)+E(b)+min(M′,b)`, forcing `min(M′,b)=0`. Since `M′ ≥ 1` and
`b > 0`, this is impossible. Hence `t ≥ 2^L`, and `t < 2M < 2^{L+1}` gives
`bit_length(t) = L+1 = bit_length(M−1)+1`. In either case

    zeros(t) = bit_length(t) − popcount(t)
             = bit_length(M−1) − popcount(b).                          (2)

**Reduction.** The blocked-mate lemma and (2) show that the valid-box inequality
follows from the single bound

    (A)  box_mates(x) ≤ bit_length(M−1).

**Remaining structural lemma (A).** For a maximum-defect `M`-set `L` and
`x ∈ L`, the valid box has at most `bit_length(M−1)` coordinate-neighbours of
`x`. The bound is governed by bit _positions_, not set bits: it is
`bit_length(M−1)`, not `popcount(M)`. The case `M = 5 = 4+1` already rules out a
literal "one direction per binary part" reading: there are only two parts, yet 3
box mates occur (34,560 of the 54,000 checked vertices in `A(6,3)`). The
intended induction is instead on the leading power. For non-power `M`, write

    M = 2^{L−1} + M′,   1 ≤ M′ < 2^{L−1},

so `bit_length(M−1) = L`. One would peel a maximum-defect `2^{L−1}` layer and
charge the remaining `M′` vertices to at most one further **mate** (not one
further direction), mirroring the top-power split already used in the allowance
proof. For `M = 2^j` the set is the full cube and (A) is an equality with
`j = bit_length(M−1)`.

Status: the exact count, the blocked-mate lemma, (1), and (2) are proved, and
(A) is now proved by the symbol-rigidity theorem below. The bound is sharp in
the tight scans, with `box_mates` attaining `bit_length(M−1)`: `M=4` (2), `M=5`
(3), `M=6` (3), `M=8` (3), and `M=12` (4); the overlapping `M=6` box of size 6
has `box_mates=2 < 3`. This replaces the earlier plan of charging own-only hits
to `L′ ∖ L`: the count is now a statement about the valid box and `C` alone.

### Symbol rigidity: Lemma (A) and the remainder lemma, proved

Define the _side excess_ of `S` by

    S(S) = Σ_q (|π_q(S)| − 1).

**Theorem (symbol rigidity).** If `S ⊆ A(n,k)` is maximum-defect of size `m`,
then `S(S) = bit_length(m − 1)` (with both sides `0` for `m = 1`).

_Proof._ Strong induction on `m + k`. For `k = 1`, maximum defect forces
`m ∈ {1,2,3}` and the identity is immediate. For `k ≥ 2`, fix a coordinate `q`
and let the `q`-slice sizes be `a_1 ≥ … ≥ a_s ≥ 1`.

If `s = 1`, then the `q`-component of the defect vanishes, `S` is maximum-defect
in the `(k−1)`-coordinate slice space, and the claim follows from the induction
hypothesis.

If `s ≥ 2`, the tightness consequences of the slice identity give: every slice
is maximum-defect; `|π_{−q}(S)| = a_1`; and every slice projection `π_{−q}(S_c)`
lies inside the largest one `π_{−q}(L)`. Hence `π_r(S) = π_r(L)` for every
`r ≠ q`, so

    S(S) = (s − 1) + S'(L),

where `S'(L) = Σ_{r≠q}(|π_r(L)| − 1)`. By induction on the largest slice,
`S'(L) = bit_length(a_1 − 1)`. It remains to show

    (s − 1) + bit_length(a_1 − 1) = bit_length(m − 1).

This is the equality-partition lemma: for slice sizes with
`E(m) = Σ_i E(a_i) + m − a_1`, the displayed identity holds. For `s = 2` it is
the two-slice bit-length lemma (diagonal, power, and shift cases). For `s = 3`,
`smallest_slice_drop` gives a tail sum `a_1 + a_2 = 2^j` and
`popcount(a_3 − 1) + 1 = popcount(m − 1)`; the two-slice case applied to
`(a_1,a_2)` gives `bit_length(a_1 − 1) = j − 1`, and `m = 2^j + a_3` with
`a_3 ≤ 2^{j−1}` gives `bit_length(m − 1) = j + 1`. For `s ≥ 4`, `no_four_slices`
excludes the case. ∎

The arithmetic inputs are the Lean-proved `E_add_min_eq_iff`,
`three_slices_tied`, `smallest_slice_drop`, and `no_four_slices`; the two-slice
bit-length lemma and the equality-partition lemma are short additions of the
same kind.

**Corollary (exact remainder formula).** If `L` is maximum-defect of size `m`
and `L₀ ⊆ L` is maximum-defect of size `m₀`, then

    Σ_q |π_q(L) ∖ π_q(L₀)| = bit_length(m − 1) − bit_length(m₀ − 1).

Taking `m₀ = 2^{⌊log₂ m⌋}` gives the non-power remainder lemma: the sum is `1`
for non-power `m` and `0` for power-of-two `m`, with no subcube hypothesis on
`L₀`.

**Corollary (Lemma A).** For every `x ∈ L`,

    box_mates(x) = Σ_q |π_q(L) ∖ supp(x)| ≤ Σ_q (|π_q(L)| − 1)
                 = bit_length(m − 1).

This is sharp: equality holds for every maximum-defect set in all exhaustive
scans, and the non-power example `m = 18` in `A(10,5)` attains it. In particular
the power-of-two branch no longer needs the unproved large-slice witness lemma
(`own_only = 0`).

The finite scans below are retained as regression checks; they are no longer the
proof route.

**Direct finite check of (A).** `scripts/check_valid_box_bound.py` reads the
`MAXSET` records from `max_defect_exhaustive --dump-max`, verifies their defect
is `E(M)`, and checks every vertex of every emitted set. Exhaustive scans give:

| Host     | `M` | Maximum-defect sets | Vertices checked | Max box mates | Bound | Failures |
| :------- | --: | ------------------: | ---------------: | ------------: | ----: | -------: |
| `A(5,3)` |   4 |                  90 |              360 |             2 |     2 |        0 |
| `A(5,3)` |   5 |               1,080 |            5,400 |             3 |     3 |        0 |
| `A(5,3)` |   6 |                 180 |            1,080 |             3 |     3 |        0 |
| `A(6,3)` |   4 |                 540 |            2,160 |             2 |     2 |        0 |
| `A(6,3)` |   5 |              10,800 |           54,000 |             3 |     3 |        0 |
| `A(6,3)` |   6 |               2,520 |           15,120 |             3 |     3 |        0 |
| `A(6,3)` |   7 |                 720 |            5,040 |             3 |     3 |        0 |
| `A(6,3)` |   8 |                  90 |              720 |             3 |     3 |        0 |
| `A(6,3)` |   9 |               2,160 |           19,440 |             4 |     4 |        0 |
| `A(6,3)` |  10 |               1,080 |           10,800 |             4 |     4 |        0 |
| `A(7,3)` |   6 |              13,860 |           83,160 |             3 |     3 |        0 |
| `A(7,3)` |   7 |               5,040 |           35,280 |             3 |     3 |        0 |
| `A(7,3)` |   8 |                 630 |            5,040 |             3 |     3 |        0 |

For example, reproduce the `M=6` row with:

    ./bin/max_defect_exhaustive 6 3 6 --dump-max | \
        python3 scripts/check_valid_box_bound.py --n 6 --k 3 --m 6

These are exhaustive checks in the listed hosts, not a proof of (A) for
arbitrary `A(n,k)`.

**Top-power layer check (finite evidence).** The peeling route splits into three
claims: a maximum-defect `2^{L−1}` layer exists; it is a full subcube; and the
remainder adds at most one mate. `--layer-check` tests the last two directly by
enumerating every maximum-defect `2^{⌊log₂ M⌋}`-subset of each emitted set as a
candidate layer. Across `A(6,3)` for `M=5,6,7,9,10` and the `A(5,3)`, `A(7,3)`
rows above:

- every set has at least one maximum-defect layer (`missing_layers=0`);
- every candidate layer is a full subcube (`non_subcube_layers=0`);
- for non-power `M`, every candidate layer adds exactly one symbol in total to
  the projections (`max_symbol_gain=1`, `worst_best_symbol_gain=1`); for `M=8`
  the unique layer is all of `L` and adds none.

For `M=5` the layer is unique; for `M=6,7` there are two or three candidate
layers per set, and every one passes. Reproduce with

    ./bin/max_defect_exhaustive 6 3 6 --dump-max | \
        python3 scripts/check_valid_box_bound.py --n 6 --k 3 --m 6 --layer-check

These are set-level checks, and piece 1 is supplied by the paper shellability
proof, not by the scan. The subcube and remainder lemmas remain the proof route,
not a proof. The `A(8,3)` row is not included: `M=4` there is a power case, so
its zero symbol gain is expected and says nothing about the remainder, while
`M=8` timed out.

The set-level candidate-layer count is not the shelling order's own chain.
`--shelling-peel-check` follows a deterministic removal chain, always deleting
the first vertex whose removal preserves maximum defect, until the top-power
layer remains. It counts new coordinate-symbol pairs, with a per-coordinate
breakdown. In `A(6,3)`, the `M=5,6,7` scans all find one maximum-defect subcube
layer per set and exactly one new coordinate-symbol pair in the remainder; no
scan is missing a removal step. For `M=6`, this includes the `(6,3,2,1)` shape:
the third symbol is added in an already-used coordinate, so it contributes one
mate despite adding no new coordinate direction.

Reproduce, for example, with:

    ./bin/max_defect_exhaustive 6 3 6 --dump-max | \
        python3 scripts/check_valid_box_bound.py --n 6 --k 3 --m 6 \
            --shelling-peel-check

This tests one deterministic shelling chain per set. It is finite evidence for
the proposed “at most one extra mate” claim, not a proof for all removal chains
or all maximum-defect sets.

There is no additional transfer lemma for vertices outside the layer. For any
`x ∈ L`, its coordinate symbol `x_q` belongs to `S_q(L)`, so

    box_mates(x) = Σ_q |S_q(L) ∖ supp(x)| ≤ Σ_q (|S_q(L)| − 1).

If `L₀` is a product of `j` pairs and singleton sides, then
`Σ_q (|S_q(L₀)|−1) = j`. If the remainder adds at most one symbol across all
projections, then `Σ_q (|S_q(L)|−1) ≤ j+1`, proving (A) for every `x`, whether
or not `x ∈ L₀`. When `M=2^j`, there is no remainder and the bound is `j`.

**Subcube lemma (proof sketch).** Let `|L| = 2^j` with `D(L) = E(2^j)`, and fix
a coordinate `q`. Split `L` into slices by the symbol in coordinate `q`.

- For this coordinate, the slice-defect bound plus the cross-term bound gives
  `D(L) ≤ E(2^j)`. Since `D(L) = E(2^j)`, both bounds are equalities, so the
  slice sizes form an equality partition of `2^j`. When the partition is
  nontrivial, equality forces exactly two slices of size `2^{j−1}`: the only
  positive equality partitions of `2^j` are `(2^j)` and `(2^{j−1},2^{j−1})`. The
  flag `check_shelling_slice_arithmetic.py --subcube-partitions 12` checks this
  arithmetic through `2^12`.
- In the two-slice case, deleting `q` is injective on each slice, so each has
  `2^{j−1}` distinct `q`-deleted roots. Equality in the cross-term bound forces
  the union `π_{−q}(L)` to have size `2^{j−1}`; hence the two root projections
  coincide.
- If two words from different slices share a `q`-deleted root, they agree
  outside `q` and have different `q`-symbols, so they differ only at `q`. Thus
  the `q`-flip of every word lies in `L`, and `L` is invariant under flipping
  `q`.
- A coordinate with two slices contributes `2^{j−1}` to the defect; a constant
  coordinate contributes zero. Since `D(L) = E(2^j) = j·2^{j−1}`, exactly `j`
  coordinates are nonconstant. Flipping any subset of them gives `2^j` distinct
  words in `L`, so `L` is the full product of those `j` pairs. Injectivity of
  `L` makes the pairs use disjoint symbols.

This is a proof sketch, not formalized. Its Lean targets are:

1. the power-of-two equality-partition shape above, checked only through `2^12`
   by `--subcube-partitions`;
2. the one-coordinate projection bound `|π_{−q}(L)| ≥ max_c |L_{q=c}|`; equality
   means every slice projection is contained in a largest one. In the two-halves
   case the projections have equal size, so they coincide and the `q`-flip
   preserves `L`;
3. the counting step `D(L) = Σ_q (|L| − |π_{−q}(L)|)`, which is the definition
   `productDefect` in `ProductShellabilityResearch.lean` with
   `productDefect_split` as its splitting form. Summing the per-coordinate
   losses against `E(2^j) = j·2^{j−1}` leaves exactly `j` nonconstant
   coordinates.

Ingredients already available include `smallest_slice_drop`,
`three_slices_tied`, `no_four_slices`, and the projection-split bookkeeping.

**Remainder lemma (open).** For non-power `M`, the same slice analysis should
show that each coordinate contributes either one slice or a two-slice equality
pair, and that the union of the non-layer projections gains at most one symbol:
`Σ_q |S_q(L) ∖ S_q(L₀)| ≤ 1`. The scans verify this for every candidate layer
and along the peel chain, but no proof is recorded.

The allowance arithmetic in (1)–(2) is checked through `M=2000` by
`python3 scripts/check_shelling_slice_arithmetic.py --allowance-check 2000`;
that run checks 9,110 admissible pairs. The bit-length conclusion is an
equality, as shown above.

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

## Independent check of Strategy 2 (2026-12-08)

A line-by-line independent check found no false step and no counterexample. All
boundary cases (`R=1,2`, powers of two, ties) check out, and the case analysis
is exhaustive. Three fixes/clarifications should be folded into any
formalization:

1. In Lemma D, the final justification "projection is injective on a fixed
   slice, so `u*` is not covered by `B`" is imprecise. The correct reason is
   `u* ∈ C = L \ B = L \ π_{−p}(S_small)`, so `u*` is not a projection of the
   smaller slice.
2. In the tied-largest case, choose a largest slice _distinct_ from the chosen
   smallest slice; this is always possible when at least two maximal slices
   exist.
3. After deleting `u*`, note `M−1 ≥ b` (from `c = M−b ≥ 1`) so the cross term
   remains `b`.

Verdict: the shellability proof is mathematically correct modulo the exact slice
identity/tightness consequences and Lemma D, which are prose-only. The
arithmetic inputs are Lean-proved. `no_four_slices` is a strengthening, not
load-bearing for shelling.

## Next steps

1. Formalize the set-theoretic shelling proof in Lean. The arithmetic pieces
   (Lemma B, unique-largest strictness, the tied slice-size drops, the
   three-slice tie, the leftover low-bit gap) are already proved. Still missing
   are the slice identity and its tightness consequences, and Lemma D. Apply the
   three clarifications from the independent check above.
2. Formalize symbol rigidity (Theorem above) in Lean. It needs the same slice
   identity/tightness plus the two-slice bit-length and equality-partition
   lemmas; it then yields Lemma (A) and the exact remainder formula as
   corollaries. `EseqEqualityResearch` is now a `Research` root and builds.
3. Prove Lemma F: in every maximum-defect step `S → S ∪ {v}`, there is a
   shared-root coordinate `p` at which `v`'s child `p`-slice is not the unique
   largest. It holds in all checked transitions (`A(6,3)` `R=9,10`; `A(7,3)`
   `R=8,9`). It is a finite structural statement about the `≤3`-slice equality
   classification, not new analysis.
4. Write a targeted search over all-pairs fibre structures for `R = 5, 10, 11`
   (Strategy 1) as an independent check. This is no longer needed for
   shellability.
