# Maximum-defect sets: classification and shellability

Status 2026-12-13. Paper-level proof; not formalized in Lean.

This note closes the structural gap left open in
[shellability-strategies.md](shellability-strategies.md). It proves that every
maximum-defect set is shellable, and in fact classifies all maximum-defect sets.
The classification has two explicit shapes: binary balls, and a one-step ternary
lift of a binary ball.

The proof depends on three inputs:

1. The arithmetic lemmas in `proofs/Arrangement/EseqEqualityResearch.lean`:
   `E_add_min_eq_iff`, `three_slices_tied`, `smallest_slice_drop`,
   `no_four_slices`.
2. The exact coordinate-slice identity and its tightness consequences: each
   slice is maximum-defect, the slice projections are nested in a largest one,
   and the slice sizes form an equality partition. This is paper prose in
   `shellability-strategies.md` (`Strategy 2`), not Lean.
3. The equality case of the classical edge-isoperimetric theorem for the
   hypercube (Harper–Lindsey–Bernstein–Hart): an `m`-set of `Q_d` induces at
   most `E(m)` edges, and equality holds exactly for the initial segments of the
   binary order, up to hypercube automorphism.

The third input replaces the two-slice/Lemma F analysis by a known
classification theorem. Symbol rigidity is **not** assumed: it follows from the
classification (type (I) has `d` sides of size 2; type (II) has one side of size
3 and `j−1` sides of size 2, with `d = j+1`). This makes the 2026-12-08 rigidity
proof a corollary rather than a prerequisite.

## 1. Defect, boxes, and shells

For `S ⊆ A(n,k)` with `|S| = m`, write

    D(S) = k m − U(S) = Σ_q (m − |π_{−q}(S)|),

where `π_{−q}` is the projection deleting coordinate `q`, and
`E(m) = Σ_{i<m} popcount(i)`.

A vertex `v ∈ S` lowers the defect by

    s(v) = #{q : the q-fibre through v meets S ∖ {v}}.

Since `D(S−v) ≤ E(m−1)`, every vertex of a maximum-defect set satisfies
`s(v) ≥ popcount(m−1)`. Thus `S` is **shellable** if either `m = 1`, or some `v`
has `s(v) = popcount(m−1)` and `S ∖ {v}` is shellable.

A **box** is a Cartesian product of symbol sets in a chosen set of coordinates,
with all other coordinates fixed. A **`d`-box** has `d` coordinates with exactly
two symbols each.

## 2. The deletion identity

Let `B` be a box of size `M`, with side sizes `s_1, …, s_k` (inactive
coordinates have `s_q = 1`). For `T ⊆ B`, put `S = B ∖ T` and `t = |T|`. For a
coordinate `q`, let `f_q(T)` be the number of full `q`-fibres of `B` contained
in `T`. A `q`-root survives in `S` exactly when its fibre is not fully deleted,
so

    |π_{−q}(S)| = |π_{−q}(B)| − f_q(T).

Summing,

    D(S) = D(B) − k t + Σ_q f_q(T).                         (1)

For a binary box `B = Q_d`, a `q`-fibre is an edge, so `f_q(T)` is the number of
direction-`q` edges induced by `T`, and `Σ_q f_q(T) = e(T)`. Also
`D(Q_d) = E(2^d)`. Since

    E(2^d) − E(2^d − t) = d t − E(t)                         (2)

(the top `t` values have popcounts `d − popcount(j)`, `j < t`), equation (1)
becomes

    D(Q_d ∖ T) = E(2^d − t) − (E(t) − e(T)).                 (3)

## 3. The binary case

**Theorem 1.** Let `S ⊆ Q_d` with `|S| = m`. Then `D(S) = E(m)` if and only if
`S` is isomorphic, under an automorphism of `Q_d`, to the binary initial segment
`I_m = {0, 1, …, m−1}`.

_Proof._ Put `T = Q_d ∖ S`, `t = 2^d − m`. By (3), `D(S) = E(m)` is equivalent
to `e(T) = E(t)`. By the Harper–Lindsey–Bernstein–Hart equality case, this holds
exactly when `T` is a binary initial segment `I_t`. The complement of `I_t` in
`Q_d` is a final segment, and the bitwise complement automorphism sends it to
`I_m`. Conversely, `I_m` has `D(I_m) = E(m)` by reversing the argument. ∎

A separate short argument gives the **power-of-two lemma**:

**Corollary 2.** If `|S| = 2^r` and `D(S) = E(2^r)`, then `S` is a full `r`-box.

_Proof._ Suppose a coordinate has three symbols. Slice there. The equality
partition has sizes `a ≤ b = b` with `2b = 2^j`, so `m = 2^j + a` with
`1 ≤ a ≤ 2^{j−1}`. This lies strictly between `2^j` and `2^{j+1}`, so it is
never a power of two, contradiction. Hence no coordinate has three symbols.
`no_four_slices` gives at most three symbols per coordinate, so every active
side is 2. The active box is binary; Theorem 1 gives `S ≅ I_{2^r} = Q_r`, so the
active box has exactly `r` coordinates and `S` fills it. ∎

## 4. Classification of all maximum-defect sets

**Theorem 3.** Let `S ⊆ A(n,k)` be maximum-defect of size `m`, and put
`d = bit_length(m−1)`. Then `S` is isomorphic, as a coordinate-box set, to
exactly one of the following:

- **(I) a binary ball:** `I_m ⊂ Q_d`;
- **(II) a ternary lift of a binary ball:** for some `j ≥ 1` and `a` with
  `1 ≤ a ≤ 2^{j−1}` and `m = 2^j + a`, the set

      Q_{j−1} × {0,1}  ∪  I_a × {2}
      ⊂ Q_{j−1} × {0,1,2},

  where the first two layers are full copies of `Q_{j−1}` and the third is a
  binary ball `I_a` in the same cube.

Conversely, every set of type (I) or (II) has defect `E(m)`.

_Proof._ Let `s_q = |π_q(S)|`. `no_four_slices` gives `s_q ≤ 3`: a coordinate
with four or more symbols would split `S` into four or more nonempty slices, and
the slice equality would be an equality partition with four parts.

If no coordinate has three symbols, every active side is 2. Theorem 1 applied to
the active box gives `S ≅ I_m`; since `I_m` uses exactly `d` active coordinates,
the active box has dimension `d`. This is type (I).

Suppose coordinate `q` has three symbols. Slice at `q`, with slice sizes
`a_1 ≤ a_2 ≤ a_3`. Equality in the slice identity makes every slice
maximum-defect and makes every slice projection lie inside the largest slice's
projection. `three_slices_tied` forces `a_2 = a_3 =: b`, and
`smallest_slice_drop` forces `2b = 2^j`, so `b = 2^{j−1}`. The two `b`-slices
are maximum-defect of power-of-two size, hence full `(j−1)`-boxes by
Corollary 2. Their projections have size `b` and are contained in the largest
one, so the two full cubes coincide as projections. The `a_1`-slice is
maximum-defect and its projection lies inside this common cube; projection is
injective on the slice, so it is a maximum-defect set inside `Q_{j−1}` and
hence, by Theorem 1, a binary ball `I_{a_1}`. This is type (II) with `a = a_1`.

The construction also shows that every other coordinate has exactly the two
symbols of the common cube. Therefore no second coordinate has three symbols, so
the side pattern is `(3, 2, …, 2)` with `j−1` twos, as claimed in type (II).

For the converse, type (I) is Theorem 1. For type (II), slice at the ternary
coordinate: the slice defects are `E(b) + E(b) + E(a)`, the cross term is
`(2b+a) − b = b+a`, and `E(2b) = 2E(b)+b`, so the total is

    2E(b) + E(a) + b + a = E(2b+a) = E(m),

using the binary identity `E(2b+a) = E(2b) + E(a) + a` for `a ≤ b`. ∎

**Corollary (symbol rigidity).** For every maximum-defect `S` of size `m`,
`Σ_q(|π_q(S)| − 1) = bit_length(m−1)`.

_Proof._ Type (I) has `d = bit_length(m−1)` active sides, all of size 2, so the
sum is `d`. Type (II) has one side of size 3 and `j−1` sides of size 2, so the
sum is `j+1`; and `m−1 = 2^j + (a−1)` with `0 ≤ a−1 < 2^{j−1}`, so
`bit_length(m−1) = j+1`. Inactive coordinates contribute 0. ∎

## 5. Every maximum-defect set is shellable

**Theorem 4.** Every maximum-defect set is shellable.

_Proof._ Induct on `m`.

_Type (I)._ Let `S = I_m ⊂ Q_d`. The largest vertex `u = m−1` has exactly
`popcount(m−1)` neighbours inside `S`: clearing a 1-bit gives a smaller number
in `I_m`, while setting a 0-bit gives a number at least `m`, hence outside
`I_m`. Every fibre of `Q_d` is an edge, so `s(u) = popcount(m−1)`. Removing `u`
leaves `I_{m−1}`, which is shellable by induction.

_Type (II)._ Let `S = Q_j ⊔ I_a` with `m = 2^j + a`, `1 ≤ a ≤ 2^{j−1}`. First
shell the binary ball `I_a` in the third ternary layer. For `v ∈ I_a`, the
ternary fibre through `v` contains the two full-slice vertices with the same
projection together with `v`, so it contributes 1. Every other fibre through `v`
meets `S` only in the third layer, so it contributes exactly what the
corresponding fibre of `I_a` contributes. Hence

    s_S(v) = 1 + s_{I_a}(v).

By induction, `I_a` has a removable vertex with `s_{I_a}(v) = popcount(a−1)`.
Since `1 ≤ a ≤ 2^{j−1}`,

    popcount(m−1) = popcount(2^j + a − 1) = 1 + popcount(a−1),

so the same vertex is removable in `S`. After `I_a` is exhausted, `S` is the
full cube `Q_j`, which is `I_{2^j}` and is shellable by the type (I) argument. ∎

## 6. Consequences

**Fracture equality.** If `|S| = 2^d` and `D(S) = E(2^d)`, then `S` is a
`d`-box. This is Corollary 2. It removes the conditional equality half of the
fracture theorem in `paper/sections/06_fracture_gap.tex`.

**Secondary-gap equality.** If `|S| = 2^d − 1` and `D(S) = E(2^d−1)`, then `S`
is a `d`-box with one vertex removed. Type (II) would require `2^d−1 = 2^j + a`
with `1 ≤ a ≤ 2^{j−1}`; for `j = d−1` this gives `a = 2^{d−1}−1 > 2^{d−2}`, and
for `j ≤ d−2` it gives `a ≥ 2^{d−1}−1 > 2^{j−1}`. So only type (I) occurs, and
`I_{2^d−1}` is `Q_d` minus its last vertex.

**Five-active-coordinate cap.** The cap for `R ≤ 32` recorded in
`small-exact-profile-results.md` followed from shellability. It now follows
unconditionally from Theorem 4.

**Collision audit.** The `R ≤ 32` audit in `small-exact-profile-results.md` was
conditional on shellability of maximum-defect sets. That hypothesis is now
proved. The remaining audit assumptions are the correctness/completeness of the
extension search and its symbol canonicalizer.

**The `A(10,5)`, `R = 26` maximum-defect stratum.** Here `m = 26`, `d = 5`. Type
(II) would need `26 = 2^j + a` with `1 ≤ a ≤ 2^{j−1}`: `j = 4` gives
`a = 10 > 8`, and smaller `j` gives `a > 2^{j−1}`. So every 26-set with `D = 57`
is a binary ball `I_26` in `Q_5`. The standard embedding with disjoint symbol
pairs has boundary 298; the 2026-12-08 complement scan of the extremal 6-point
complements also gives 298 in every case. Thus any 26-set with boundary at most
297 must have `D ≤ 56`.

## 7. The power-of-two fracture gap

The classification also gives a short proof of the **gap** half, removing the
paper's reliance on box rigidity.

**Theorem 5.** Let `|S| = 2^d`. If `S` is not a `d`-box, then
`D(S) ≤ E(2^d) − (d−1)`.

_Proof._ Induct on `d`. Slice `S` at a coordinate with at least two nonempty
fibres, of sizes `a_1, …, a_s` and maximum `h'`. The defect-fibre inequality
(Lemma 5.1 together with `|π_{−p}(S)| ≥ max a_i`, already proved) gives

    D(S) ≤ Σ_i E(a_i) + 2^d − h'.                            (4)

If the partition is not `(2^{d−1}, 2^{d−1})`, the partition-gap lemma
(`lem:fracture-arith` in `paper/sections/06_fracture_gap.tex`; proved for all
`d` in Lean as `partition_gap_arith` in `proofs/Arrangement/FractureArith.lean`)
bounds (4) by `E(2^d) − (d−1)`.

So assume the partition is `(h,h)`, `h = 2^{d−1}`. Write `δ_i = E(h) − D(S_i)`.
The slice identity gives

    D(S) ≤ D(S_1) + D(S_2) + h
         = E(2^d) − (δ_1 + δ_2) − (|π_{−p}(S)| − h).          (5)

If both slices are `(d−1)`-boxes and their projections differ, two distinct
`(d−1)`-boxes intersect in at most `2^{d−2}` points, so
`|π_{−p}(S)| − h ≥ 2^{d−2} ≥ d−1`. If both are boxes and the projections
coincide, the two slices are the same box and `S` is a `d`-box. If at least one
slice is not a `(d−1)`-box, the induction hypothesis gives `δ_i ≥ d−2`. If the
other slice is a box, a non-box slice of size `h` cannot have its projection
contained in the box's projection of size `h` (otherwise it would be the box),
so `|π_{−p}(S)| − h ≥ 1` and the total loss is at least `d−1`. If both slices
are non-box, `δ_1 + δ_2 ≥ 2(d−2) ≥ d−1` for `d ≥ 3`. The case `d = 2` is
immediate. ∎

The partition-gap arithmetic input of Theorem 5 is proved for all `d` in Lean
(`partition_gap_arith`), so the result is unconditional. The equality half no
longer needs box rigidity, and box rigidity is not on the critical path.

## 8. Computational checks

The classification and shellability were checked exhaustively in small boxes.
All maximum-defect sets in each listed box admit a one-step shelling and match
type (I) or (II).

| Host      |  `m` |                                            maximum-defect sets | types | not shellable |
| --------- | ---: | -------------------------------------------------------------: | ----- | ------------: |
| `Q_3`     |  1–8 |                                     8, 12, 24, 6, 24, 12, 8, 1 | I     |             0 |
| `Q_4`     | 1–16 | 16, 32, 96, 24, 192, 96, 64, 8, 64, 96, 192, 24, 96, 32, 16, 1 | I     |             0 |
| `[3]×Q_1` |  1–6 |                                              6, 9, 14, 3, 6, 1 | I, II |             0 |
| `[3]×Q_2` | 1–12 |                   12, 24, 64, 15, 96, 40, 24, 3, 12, 12, 12, 1 | I, II |             0 |

In `A(6,3)`, exhaustive maximum-defect dumps give:

| `R` | maximum-defect sets | type (I) | type (II) | not one-step shellable |
| --: | ------------------: | -------: | --------: | ---------------------: |
|   6 |               2,520 |    2,160 |       360 |                      0 |
|   7 |                 720 |      720 |         0 |                      0 |
|   8 |                  90 |       90 |         0 |                      0 |
|  10 |               1,080 |        0 |     1,080 |                      0 |

For `R = 10` every set has side sizes `(2,2,3)` and slice sizes `(2,4,4)`, as
type (II) with `j = 3`, `a = 2` predicts.

Reproduce the box checks with

    python3 scripts/check_maxdef_classification.py

The `A(6,3)` rows additionally use

    ./bin/max_defect_exhaustive 6 3 R --dump-max > /tmp/a63rR.txt
    python3 scripts/check_maxdef_classification.py --dump /tmp/a63rR.txt

## 9. What remains

- **Partition arithmetic.** Done: `partition_gap_arith` proves the partition-gap
  lemma for all `d`, so Theorem 5 is unconditional. Its conclusion is also
  formalized (by a separate Lean proof) as `power_of_two_fracture_gap` in
  `proofs/Arrangement/FractureGap.lean`.
- **Lean formalization.** The natural targets are the deletion identity, the
  binary-ball shelling (type I), and the ternary-lift induction (type II); the
  fracture equality itself is already formalized separately as
  `power_of_two_fracture_gap`. The classical edge-isoperimetric equality case is
  not in Mathlib; it can be cited, or re-proved by the standard
  binary-compression argument.
- **Symbol rigidity.** The classification implies rigidity (type (I) has `d`
  sides of size 2; type (II) has one 3 and `j−1` sides of size 2, and
  `d = j+1`), so the 2026-12-08 rigidity theorem can be recorded as a corollary
  rather than a separate input.
- **Collision increment and Lemma F.** A maximum-defect step `S → S ∪ {v}` now
  has both endpoints in the two-shape family. The remaining bound
  `Σ_{new q} c_q ≤ bit_length(t) − popcount(t)` is therefore a finite extension
  analysis of binary balls and ternary lifts, not a general slice problem.
- **Exact boundary profile.** The classification settles the `D = E(m)` stratum
  by reducing it to binary balls. The open problem is now the trade-off between
  a defect deficit and collision excess: for `D = E(m) − δ`, bound `X` in terms
  of `δ`. The `A(10,5)` target 297 lies in this regime.
