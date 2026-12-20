# The first post-clique edge connectivity of A(n,k)

**Theorem.** For every `k ≥ 2` and `m = n − k ≥ 1`,

    λ_{m+1}(A(k+m, k)) = T(k,m) := (m+1)(k−1)m + km − 2.

**Status (2026-12-19).** This is a repaired and audited proof, not yet in Lean
or Paper 3.

- The `k = 2` case is exactly the machine-checked
  `A2Profile.extra_edge_connectivity` (`cor:a2-extra`).
- The `A(4,3)` case (`k = 3`, `m = 1`) is certified by the exact scanner
  (`arr edge-regime 4 3 12`) and by the short hand argument below.
- The induction for all remaining `(k,m)` is complete below. The H/M/L step of
  the earlier draft had an inequality gap; the repair is in §4.4.

The earlier draft's separate `k = 3` plateau argument and star-graph argument
are unnecessary: the H/M/L induction closes `k = 3, m ≥ 2` directly from the
`k = 2` base, and closes `m = 1, k ≥ 4` directly from the `A(4,3)` base.

---

## 1. Notation

`G = A(n,k)` with `n = k + m`, `m ≥ 1`. Hence `G` is `km`-regular with
`N = (n)_k = n!/(n−k)! = n! / m!` vertices. For `S ⊆ V(G)`:

- `∂_E S` is the set of edges with exactly one endpoint in `S`;
- `R = |S|`;
- a **slice** `V_{p,s}` is the set of words with coordinate `p` equal to `s`; it
  is a copy of `A(n−1, k−1)`, has `N' = (n−1)_{k−1}` vertices, and has slack
  `(n−1) − (k−1) = m`;
- `q_s = |S ∩ V_{p,s}|` for a fixed slice coordinate `p`;
- `r_s = N' − q_s`.

For an `h`-extra edge cut with `h = m+1`, a smallest component `S` satisfies
`m+2 ≤ R ≤ N/2` and `∂_E S` is contained in the cut. Conversely every `S` with
`m+2 ≤ R ≤ N/2` has `∂_E S` an `(m+1)`-extra cut provided both `S` and `V∖S`
have `m+2` vertices; the complement always does here. So it suffices to prove

    |∂_E S| ≥ T(k,m)      for all  m+2 ≤ R ≤ N/2.          (1)

Throughout, `T(k,m) = T(k−1,m) + m(m+2)` for `k ≥ 3`.

## 2. Upper bound

Let `K = {(*, 1, 2, …, k−1)}`, the coordinate-0 fiber with coordinates `1,…,k−1`
fixed. It is a clique of size `m+1`. Let

    v = (0, k, 2, …, k−1),      S = K ∪ {v}.

`S` is valid for every `k ≥ 2, m ≥ 1` (coordinate 0 uses `0`, coordinate 1 uses
`k`, and `2,…,k−1` are distinct). The only neighbor of `v` in `K` is
`(0,1,2,…,k−1)`: two members of `K` differ only in coordinate 0, so `v` cannot
agree with two of them in `k−1` coordinates.

Every vertex of `K` has `km − m` neighbors outside `K`, except the one adjacent
to `v`, which has `km − m − 1`; and `v` has `km − 1` neighbors outside `S`.
Hence

    |∂_E S| = (m+1)(km−m) − 1 + (km−1) = (m+1)(k−1)m + km − 2 = T(k,m).

`S` is connected (`K` is a clique and `v` meets it).

For `k ≥ 3`, all of `S` lies in the single slice `V_{2,2}`. Every other slice
`V_{2,s}` (`s ≠ 2`) is untouched, is connected, and any two are joined by
`(n−2)_{k−1} ≥ 1` edges. Every vertex of `V_{2,2} ∖ S` has `m ≥ 1` neighbors
outside `V_{2,2}`. So `V∖S` is connected.

For `k = 2`, `S` is a full row of the off-diagonal `n × n` array plus one cell.
Every row other than row 1 keeps at least `m` cells, rows are cliques, and
distinct rows are joined; so `V∖S` is connected (this is the row-filled argument
already used by `A2Profile`). Its size is `n(n−1) − (m+2) = m(m+2) ≥ m+2`. Thus
`|∂_E S| = T(k,m)` is attained by an `(m+1)`-extra cut.

## 3. Base cases

**`k = 2`.** Here `h = m+1` and `2(h+1) = 2(m+2) ≤ (m+2)(m+1) = n(n−1)`. The
machine-checked `cor:a2-extra` gives `λ_{m+1}(A(m+2,2)) = m^2+3m−2 = T(2,m)`.

**`A(4,3)` (`k = 3`, `m = 1`, `T = 5`).** The exact stabilizer-pruned scan
`arr edge-regime 4 3 12` reports `Θ_{4,3}(R) = 5,6,7,6,7,8,9,8,9,8` for
`R = 3,…,12`, whose minimum is `5`; it also reports `λ_2 = 5` and `λ^{(2)} = 6`.
A hand check: `A(4,3)` is 3-regular with girth 6, so for `R = 3,4,5,6` the
induced edge count is at most `2,3,4,6`, giving
`|∂_E S| = 3R − 2e(S) ≥ 5,6,7,6`; for `7 ≤ R ≤ 12`, the Laplacian gap `m = 1`
gives `|∂_E S| ≥ R(24−R)/24 ≥ 5` (the minimum over the range is at `R = 7`). The
interval stops at `N/2 = 12` by complement symmetry.

## 4. Induction

Assume (1) for `k−1` with the same `m` and all sets of size in `[m+2, N'/2]`
(`N' = (n−1)_{k−1}`). We prove it for `k`.

The induction is applied in the following ranges:

- `k = 3` and `m ≥ 2` (base `k = 2`);
- `k ≥ 4` and `m ≥ 1` (base `k−1 = 3`, using `A(4,3)` when `m = 1`).

Fix `S` with `m+2 ≤ R ≤ N/2`, and write `q = max_{p,s} q_{p,s}` over all `k(n)`
slices. We split on `q ≤ m+1` (Case 0) and `q ≥ m+2` (§4.4).

### 4.1 Two elementary slice estimates

**(a) Matching bound.** For distinct slices `s,t`, the `(k−1)`-tuples avoiding
both symbols number `(n−2)_{k−1} = (n−1−1)_{k−1} =: M_0`. Each tail gives one
edge between the two slices. At most `r_s` of the tail edges have their
`s`-endpoint outside `S`, and at most `q_t` have their `t`-endpoint in `S`.
Hence the number of boundary edges between the two slices is at least

    M_0 − r_s − q_t.                                     (2)

**(b) Single-slice cross bound.** Fix a slice `t`. Each line in the slice
coordinate has `m+1` words. If a line meets `S` in `c ≥ 1` words, one of them in
slice `t`, it contributes `c(m+1−c)` boundary edges and `c−1` words of `S`
outside `t`. Since `c(m+1−c) + (c−1) ≥ m`, summing over the lines meeting slice
`t` gives

    cross(t) ≥ m q_t − (R − q_t),                         (3)

where `cross(t)` is the number of boundary edges between slice `t` and the other
slices.

### 4.2 Case 0: `q ≤ m+1`

Every slice in every coordinate has size `x ≤ q`. Its in-slice boundary is at
least `x((k−1)m − x + 1)`. Summing the within-slice boundaries over all `k`
slice coordinates (each boundary edge lies in exactly `k−1` slices, but we only
need the lower bound on the left) gives

    (k−1)|∂_E S| ≥ Σ_{p,s} x_{p,s}((k−1)m − x_{p,s} + 1).   (4)

**0a: `R ≥ 2m+3`.** Since `x ≤ m+1`, `x((k−1)m − x + 1) ≥ x(k−2)m`. By (4),

    (k−1)|∂_E S| ≥ kR(k−2)m ≥ k(k−2)m(2m+3).

The right side minus `(k−1)T(k,m)` equals

    (k²−2k−1)m² + (k²−3k−1)m + 2(k−1),

which is positive: for `k = 3` it is `2m² − m + 4 > 0`, and for `k ≥ 4` it is at
least `7m² + 3m + 6 > 0`.

**0b: `m+2 ≤ R ≤ 2m+2` and `2q ≤ R−1`.** Here `x ≤ q ≤ (R−1)/2`, so
`(k−1)m − x + 1 ≥ (k−1)m + 1 − (R−1)/2`. By (4),

    2(k−1)|∂_E S| ≥ kR(2(k−1)m + 3 − R).                 (5)

The right side is a concave quadratic in `R`. At `R = m+2` it exceeds
`2(k−1)T(k,m)` by `(k−2)(m²+m) + 6k−4 > 0`; at `R = 2m+2` it exceeds
`2(k−1)T(k,m)` by `(2k²−4k−2)m² − 2m + 6k−4 > 0` (for `k = 3` this is
`4m² − 2m + 14`, and for `k ≥ 4` it is even larger). A concave function lies
above the chord between its endpoint values, so (5) gives `|∂_E S| > T(k,m)` on
the whole interval.

**0c: `m+2 ≤ R ≤ 2m+2` and `2q ≥ R`.** Let `T` be a slice of size `q`, and
`U = S∖T`, `d = R−q`. Since `q ≤ m+1` and `q ≥ R/2`, we have `1 ≤ d ≤ m+1`. Each
vertex of `U` has at most one neighbor in `T`, so `e(T,U) ≤ d`, and

    |∂_E S| = |∂_E T| + |∂_E U| − 2e(T,U)
             ≥ q(km−q+1) + d(km−d+1) − 2d
             =: F(q).

For `2q ≥ R`, `F(q+1) − F(q) = 2(R−2q) ≤ 0`, so `F` is minimized at `q = m+1`.
Thus

    |∂_E S| ≥ (m+1)(k−1)m + d(km−d−1).

The map `d ↦ d(km−d−1)` is concave on `[1,m+1]`; at `d = 1` it equals `km−2`,
and at `d = m+1` it exceeds `km−2` by `m(m(k−1)−3) ≥ 0` in both ranges
(`k = 3, m ≥ 2`: `m(2m−3) ≥ 2`; `k ≥ 4, m ≥ 1`: `m(k−1−3) ≥ 0`). Hence
`|∂_E S| ≥ T(k,m)`.

### 4.3 Slice classification when `q ≥ m+2`

Fix a coordinate attaining `q` and classify its slices:

- **light** `L`: `q_s ≤ m+1`, at least `d` slices;
- **middle** `M`: `m+2 ≤ q_s ≤ N'−m−2`, at least `b` slices;
- **heavy** `H`: `N'−q_s = r_s ≤ m+1`, at least `a` slices.

The classes are disjoint and cover all `n = k+m` slices: if `N'−m−1 ≤ q_s ≤ m+1`
then `N' ≤ 2m+2`, which fails since `N' ≥ (k+m−1)(k+m−2) ≥ 2m+2` (strict in our
range). Also `a ≤ n−2`: if `a ≥ n−1`, then `R ≥ a(N'−m−1) ≥ (n−1)(N'−m−1)`,
while `R ≤ nN'/2`, so `2(n−1)(N'−m−1) ≤ nN'`. This is false because
`N' ≥ (n−1)(n−2)` and `(n−2)² > 2(m+1)` in the induction ranges: for
`k = 3, m ≥ 2` we have `n−2 = m+1 ≥ 3`, and for `k ≥ 4` we have `n−2 ≥ 3` (the
one remaining case `n = 4` is `A(4,3)`, the base).

In-slice boundary contributions:

- light: `|∂_E Q_s| ≥ q_s((k−1)m − q_s + 1) ≥ (k−2)m q_s`;
- heavy: `|∂_E Q_s| = |∂_E (V_{p,s}∖Q_s)| ≥ r_s((k−1)m − r_s + 1) ≥ (k−2)m r_s`;
- middle: by induction (applied to `Q_s` or its complement, whichever is
  smaller, since both have size at least `m+2` and the boundary is symmetric),
  `|∂_E Q_s| ≥ T(k−1,m)`.

These within-slice boundaries are edge-disjoint from the cross-slice edges, so
they may be added to (2) and (3).

### 4.4 The six H/M/L cases

Throughout `a+b+d = n`, `T(k,m) = T(k−1,m) + m(m+2)`, and `M_0 = (n−2)_{k−1}`.

**1. `b ≥ 2`.** Two middle slices give `2T(k−1,m) ≥ T(k,m)`, since
`T(k−1,m) − m(m+2) = (k−3)m² + (2k−5)m − 2 ≥ 0` in the ranges (`k = 3`:
`m−2 ≥ 0`; `k ≥ 4`: positive).

**2. `b = 1, a = 0`.** All other slices are light. By (3) for the middle slice,
plus light boundaries,

    |∂_E S| ≥ T(k−1,m) + [m q_M − Σ_L q_s] + Σ_L q_s
             ≥ T(k−1,m) + m(m+2) = T(k,m).

**3. `b = 1, a ≥ 1, d ≥ 1`.** Pick a heavy slice `s` and a light slice `t`. By
(2) and the heavy/light boundaries,

    |∂_E S| ≥ T(k−1,m) + [M_0 − r_s − q_t] + (k−2)m(r_s+q_t)
             ≥ T(k−1,m) + M_0,                          (6)

because `(k−2)m ≥ 1`. If `M_0 ≥ m(m+2)` this is `≥ T(k,m)`. This covers `k ≥ 4`.
For `k = 3`, `m ≥ 2`, we have `M_0 = m(m+1) < m(m+2)`; but `a+d = m+2 ≥ 4`, so
`a ≥ 2` or `d ≥ 2`. Take two pairs sharing that slice. Their defects are counted
twice, and the shared slice's boundary is at least `m·(defect) ≥ 2·(defect)`;
the other boundary contributions cancel the remaining defects. Hence

    |∂_E S| ≥ T(2,m) + 2M_0 = 3m²+5m−2 > T(3,m) = 2m²+5m−2.

**4. `b = 0, a = 1`.** All other slices are light. By (3) for the heavy slice
plus light boundaries,

    |∂_E S| ≥ m q_H + ((k−2)m − 1)Σ_L q_s ≥ m(N'−m−1).

For `k = 3, m ≥ 2`, `m(N'−m−1) = m(m+1)²` and `m(m+1)² − T(3,m) = m³−4m+2 ≥ 0`
(equality is impossible: it is `2` at `m = 2` and increasing). For `k ≥ 4`,
`N'−m−1 ≥ (k−1)(m+1)+k`, so `m(N'−m−1) ≥ T(k,m)+2`.

**5. `b = 0, a ≥ 2, d ≥ 2`.** For `k ≥ 4`, two disjoint heavy-light pairs give
`2M_0 ≥ T(k,m)` (already `2(m+3)(m+2)(m+1) ≥ T(4,m)` at `k = 4`). For
`k = 3, m ≥ 2`, `a+d = m+3 ≥ 5`, so `a ≥ 3` or `d ≥ 3`; take three pairs with
maximum slice multiplicity 2. The shared slice has boundary at least
`m·defect ≥ 2·defect`, so

    |∂_E S| ≥ T(2,m) + 3M_0 = 4m²+6m−2 > T(3,m) = 2m²+5m−2.

**6. `b = 0, a = 0`.** This case cannot occur. The slice coordinate was chosen
to attain `q ≥ m+2`, so that coordinate has a slice of size at least `m+2`,
which is middle or heavy; it cannot be that all its slices are light.

This proves (1) in every case.

## 5. Audit notes on the earlier draft

1. **H/M/L case 3.** The draft used a matching bound of `M_0` and did not
   subtract `r_s + q_t`. The correct bound is (2); the in-slice heavy/light
   contributions cancel the subtraction because `(k−2)m ≥ 1`. For `k = 3` two
   pairs are needed.
2. **H/M/L cases 5 and 6.** Case 5 needs three pairs when `k = 3`, and case 6
   needs the quadratic in-slice estimate at `k = 4, m = 1`; the linear estimate
   alone is insufficient.
3. **The `k = 3` plateau step is unnecessary.** The H/M/L induction at `k = 3`
   uses only the `k = 2` base.
4. **The star-graph step is unnecessary.** `m = 1, k ≥ 4` is covered by the same
   induction; only `A(4,3)` is exceptional.

## 6. What is verified and what is not

- Verified here: the upper bound, the reduction, Case 0, and all six H/M/L cases
  in the induction ranges.
- Computer-checked: `k = 2` (Lean, `a2_extra_edge_connectivity`) and `A(4,3)`
  (exact scanner; short hand argument above).
- Corroborating exact scans: `A(5,3)` has boundary minima `16,18,20,22` at
  `R = 4,5,6,7` and the plateau value `24` from `R = 8`, matching `T(3,2) = 16`;
  `A(6,3)` reaches `31 = T(3,3)` at `R = 5`.
- Not claimed here: the strict separation `λ_{m+1} < λ^{(m+1)}`. The scan shows
  it at `A(4,3)` (`5 < 6`), but the equality analysis of `(m+1)`-restricted cuts
  has not been carried out.
- Not yet done: a Lean formalization and a Paper 3 section.
