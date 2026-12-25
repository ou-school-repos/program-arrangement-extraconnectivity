# Maximum-defect box reduction

This note records a structural consequence of the 2026-12-08 symbol-rigidity
argument and isolates what it does, and does not, settle for `A(10,5), R=26`. It
is a research note: the structural theorem below is conditional on symbol
rigidity and the already stated equality-case slice lemmas until the rigidity
proof is written out and checked independently.

## Box-shape consequence

For a set `S` of injective words, let

```text
s_q = |{x[q] : x in S}|,
σ(S) = Σ_q (s_q - 1),
d = bit_length(|S| - 1).
```

Assume `S` is maximum-defect, symbol rigidity gives `σ(S)=d`, and the slice
classification gives at most three nonempty slices in every coordinate, forces a
repeated largest slice when there are three, and gives the nesting of the
smaller slice projections inside a largest slice.

Then **at most one coordinate has three symbols**. Indeed, fix a coordinate with
three symbols and let the slice sizes be `a ≥ b ≥ c > 0`. The three-slice tie
gives `a=b`. The smallest-slice drop applied to `(c,a,a)` gives `2a=2^j` for
some `j`, so the largest slice `L` has size `2^(j-1)` and is maximum-defect.
Rigidity applied to `L` gives

```text
Σ_{r ≠ q} (|π_r(L)| - 1) = j - 1.
```

For nonnegative integers `t_i`, `∏(1+t_i) ≤ 2^(Σt_i)`, with equality only when
every `t_i` is 0 or 1. Since `|L| ≤ ∏_{r ≠ q}|π_r(L)|`, equality throughout is
forced. Thus every nonconstant projection of `L` has size 2. Projection nesting
transfers these same side sizes to `S` on every coordinate other than `q`. The
chosen coordinate has size 3, and no other coordinate can have size 3. The
four-slice exclusion gives `s_r ≤ 3` for all coordinates.

Consequently the coordinate box containing `S` has one of two forms:

- all nonconstant sides have size 2, with exactly `d` such sides; or
- one side has size 3, the other nonconstant sides have size 2, and the box has
  at most `3·2^(d-2)` points.

The product bound follows because a side of size `s` costs `s-1` units of symbol
excess and `s ≤ 2^(s-1)`, with strict inequality for `s ≥ 3`.

## Consequence at `A(10,5), R=26`

Here `d=bit_length(25)=5`. A box with one 3-side has at most `3·2^3=24` points,
so it cannot contain 26 words. Every maximum-defect 26-set must therefore have
five 2-sides and no other varying coordinates. Its raw box has 32 binary
choices.

Those five symbol pairs must be pairwise disjoint. If two pairs shared a symbol,
all choices taking that shared symbol in both coordinates would be invalid
injective words: there are at least `2^3=8` such choices, leaving at most 24
valid words in the box. This contradicts `|S|=26`. Hence the box is an embedded
`Q_5`, and `S` is a 26-subset of it with the maximum possible number `E(26)=57`
of internal cube edges. Equivalently, its six-point complement is a maximum-edge
six-set in `Q_5`.

This closes the **maximum-defect stratum** of the boundary problem, conditional
only on the structural rigidity package. The new exhaustive script
`scripts/a10_5_r26_maxdefect_case.py` checks all 6-subsets of `Q_5`, keeps the
480 with 7 edges, and computes the arrangement boundary of each complementary
26-set. The boundary distribution is exactly `{298: 480}`. Pinning one cube
point by cube symmetry gives 90 cases, matching the earlier count. This is a
complete finite computation for the stratum, though not a Lean proof; the
structural reduction from arbitrary maximum-defect arrangement sets remains
conditional on symbol rigidity and the slice lemmas.

## Exact remaining inequality

For this cell the established boundary identity is

```text
|N(S)| = 650 - 6D(S) - X(S),
```

where `D` is root defect and `X` is external-neighbor collision excess. The
binary-slice witness has boundary 298, so `Φ_{10,5}(26) ≤ 298`. To prove
equality it is enough and necessary to show

```text
6D(S) + X(S) ≤ 352   for every 26-set S ⊂ A(10,5).
```

At `D=57`, the maximum-defect box reduction leaves only the six-point complement
analysis above. For `D=57-δ`, `δ≥1`, the unresolved statement is the collision
tradeoff

```text
X(S) ≤ 10 + 6δ.
```

Symbol rigidity alone says nothing about these lower-defect sets. The useful
next theorem is therefore a **near-extremal rigidity or collision stability
lemma**: bound the collision excess of a set in terms of its defect loss from
57, ideally with the sharp slope 6. This is the precise point at which the box
classification stops helping and the profile question remains open.

One possible route is to slice a near-extremal set and track, for each slice,
both (i) its defect loss from the A000788 maximum and (ii) the collision mass
created between distinct slices. The needed inequality must preserve their joint
dependence; separate bounds on defect and collisions discard the compensation
that makes the target sharp. The current paper's slice relaxation does not
provide this joint bound for `k=5, R=26`.

## Update 2026-12-13: D=56 and D=55 closed for A(10,5), R=26

Reproduced by `scripts/a10_5_top_defect_strata.py` and
`scripts/a10_5_d55_region2.py`.

**Slice arithmetic.** If a coordinate has at least three nonempty slices of
sizes `a_i`, then `D(S) ≤ Σ E(a_i) + 26 − max a_i` (slice identity plus
`|π_{-q}(S)| ≥ max a_i`). Over partitions of 26 into ≥3 parts the maximum is 55,
attained only by (16,9,1), (16,8,2), (13,12,1), (12,12,2), (10,8,8), (9,9,8),
(8,8,8,2). So `D ≥ 56` forces ≤2 symbols in every coordinate. This part uses
only Lemma 5.1 and the arithmetic, not the classification.

**Binary-slice stratum** (≤2 symbols per coordinate; five disjoint symbol pairs
forced because shared symbols leave ≤24 injective words). Exhaustive over all
six-point complements `T` in `Q_5`:

| `e(T)` | `D` |    sets | boundary               | `X` |
| -----: | --: | ------: | ---------------------- | --: |
|      7 |  57 |     480 | 298                    |  10 |
|      6 |  56 |   6,400 | 302                    |  12 |
|      5 |  55 |  34,112 | 305 (32), 306 (34,080) | ≤15 |
|      4 |  54 | 125,120 | 310                    |  16 |

**D=55 with a ≥3-slice coordinate.** Equality in the slice bound forces one of
the seven partitions, every slice max-defect, and every slice projection inside
the largest slice. Enumerating these (max-defect sets generated by one-point
growth in `[3]^4`, hence **conditional on the maximum-defect classification**;
growth counts match exhaustive scans for sizes ≤7) and every injective
real-symbol realisation, the minimum boundary is 307 (X ≤ 13); per partition:
(16,9,1) 307, (16,8,2) 308, (13,12,1) 307, (12,12,2) 308, (10,8,8) 314, (9,9,8)
314, (8,8,8,2) 318.

**Consequence.** Any 26-set in A(10,5) with boundary ≤297 has `D ≤ 54` (D=56
unconditional; D=55 conditional on the classification). Observed `X` is 10, 12,
≤15 at `δ = 0,1,2` against the target `X ≤ 10+6δ` = 10, 16, 22: the conjectured
tradeoff has slack growing with δ. The next case, `D=54`, has slack-1 slice
structure and is not yet enumerated.

## Update 2026-12-14: the fully tight D=54 slice cases

For a coordinate partition `a_i`, write `U = Σ E(a_i) + 26 − max(a_i)`. The
exact slice identity gives
`D = U − (Σ_i (E(a_i)−D(S_i)) + |π_{-q}(S)|−max(a_i))`. At `D=54`, the eight
partitions with `U=54` therefore force all slices to be maximum-defect and their
projections to nest inside the largest slice. Rerunning the shared-symbol
enumeration in `scripts/a10_5_d54_tight_slices.py` (4,090 abstract
configurations, 92,414 injective real-symbol realisations) finds minimum
boundary 311 across these cases (conditional on the maximum-defect
classification). Its per-partition minima are `(24,1,1): 318`, `(17,8,1): 311`,
`(16,8,1,1): 312`, `(15,10,1): 311`, `(14,11,1): 311`, `(12,12,1,1): 312`,
`(9,8,8,1): 319`, and `(8,8,8,1,1): 322`. The binary-slice case has minimum
boundary 310, from the six-point-complement enumeration above. Thus the fully
tight D=54 region has overall floor 310 and `X ≤ 16`.

The remaining D=54 multi-slice cases are exactly the seven partitions with
`U=55`. Their total slack is one: either one slice has defect `E(a_i)−1` and the
projected slices still nest, or every slice has maximum defect and their union
has one extra projected word. These one-unit-slack cases remain open.
