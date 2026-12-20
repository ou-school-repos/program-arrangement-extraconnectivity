# Zero slack at `k = 3`, `h = m`

**Status (2026-12-20): hand proof for `m >= 16`, computer-assisted for
`2 <= m <= 15`, not machine-checked.** It does not cover `2 <= h < m`.

**Claim.** For `m >= 2`, `kappa^(m)(A(m+3,3)) = 2m^2 + 2m`.

Put `T = 2m^2 + 2m`.

## Reduction

**Upper bound.** `m+1` words of one line form an `m`-restricted cut of size `T`
(the upper-bound paragraph of `thm:restricted`; it needs no large slack).

**Lower bound.** Let `S` have minimum degree `>= m`, `2|S| <= |V|`, `R = |S|`.
We show `|dS| >= T`.

- If `S` contains a full line, `Claims.full_line_boundary` gives
  `|dS| >= 2m(m+1) = T`.
- Otherwise, for `m <= 15` this is the finite check in
  `2026-12-19-coupled-slicing-scan.md` (`bin/scan_partition_dp 15`).

So let `m >= 16` and let `S` contain no full line. A clique of minimum degree
`m` has `m+1` words of one line, so `S` is not a clique, and `R >= 2m`.

## Slicing

Slice along any one coordinate. The `t <= m+3` nonempty slices `Q_s` lie in
`A(m+2,2)`, with `q_s = |Q_s|`, union of projections `Pi`, `P = |Pi|`. Let
`Phi(q)` be the least vertex boundary of `q` words in `A(m+2,2)`.

A word `y` of `Pi` has a vertical line of `m+1` words, of which `c(y)` are in
`S`, so these lines give `(m+1)P - R` boundary words. The other boundary words
of slice `s` lie in `B_s = dQ_s` with `|B_s| >= Phi(q_s)`, and at most `P - q_s`
of them project into `Pi`. Hence

```text
|dS| >= (m+1)P - R + sum_s max(0, Phi(q_s) - P + q_s)          (1)
|dS| >= (m+1-t)P + sum_s Phi(q_s).                              (2)
```

There is no full line, so `c(y) <= m`. A word of `Q_s` then has at most
`min(t,m) - 1` neighbors in other slices, so `Q_s` has minimum degree at least
`h' = m + 1 - min(t,m) >= 1`, and `q_s >= h' + 1 >= 2`.

Suppose `|dS| < T`. By (1), `(m+1)P - R < T`. Since `R <= |V|/2`,

```text
P <= Q = (m+3)(m+2)/2 + 2m,
```

because `|V|/2 = (m+1)(m+2)(m+3)/2` and `T/(m+1) = 2m`.

## The profile inequality

For `m >= 16`: `Phi(2) = 3m-1`, and `Phi(q) >= 4m-4` for `3 <= q <= Q` (with
`q <= |A(m+2,2)|`).

`Phi` is given by `Claims.boundary_profile_two_small` and `_large` with
`n = m+2`. Write `s*(v) = ceil(2 sqrt v)` and `a(s) = (m+1)s - s^2/2`. The
function `a` is concave and `a(4) = a(2m-2) = 4m-4`, so `a >= 4m-4` on
`[4, 2m-2]`.

- **Small branch**, `q <= floor((m+2)^2/4)`. Here `s = s*(q)`,
  `q <= floor(s^2/4)` and `Phi = (m+1)s - q - floor(s^2/4) >= a(s)`. For
  `q = 2`, `s = 3` and `Phi = 3m-1`. For `q >= 3`, `4 <= s <= m+2 <= 2m-2`.
- **Large branch.** Here `r = q - m - 1`, `s = s*(r)`, `r <= floor(s^2/4)` and
  `Phi = (m+1)(s+1) - q - floor(s^2/4) >= a(s)`. Since
  `q >= floor((m+2)^2/4) + 1`, we have `r >= floor(m^2/4) + 1`, so `s >= m+1`.
  Since `q <= Q`, we have `4r <= 2m^2 + 14m + 8 <= (2m-3)^2` for `m >= 13`, so
  `s <= 2m-2`.

## Few slices: `t <= m-1`

Now `h' = m+1-t >= 2` and `q_s >= m+2-t >= 3`.

**`t = 1`.** A clique slice would have `m+1` words of a line, a full line. So
the slice is not a clique, `q = P = R >= 2m`, and (2) gives
`|dS| >= 2m^2 + 4m - 4 >= T`.

**Some slice is not a clique.** Two non-adjacent words in it have at least `h'`
neighbors there and at most 2 common neighbors, so `q_s >= 2h'`. Hence
`P >= 2(m+1-t)`, and (2) with `Phi(q_s) >= 4m-4` gives

```text
|dS| >= 2(m+1-t)^2 + t(4m-4) = 2(m+1)^2 + 2t^2 - 8t >= 2m^2 + 4m - 6 >= T.
```

**Every slice is a clique**, `2 <= t <= m-1`. A clique of `q` words has boundary
`q(m-1) + m + 1`, increasing in `q`, and `P >= m+2-t`. So (2) gives

```text
|dS| >= (m+1-t)(m+2-t) + t((m+2-t)(m-1) + m+1).
```

This is concave in `t`. It equals `3m^2 - m + 2` at `t = 2` and `4m^2 - 6m + 8`
at `t = m-1`, both at least `T`.

## Many slices: `t >= m`

Every `q_s >= 2`, so `Phi(q_s) >= 3m-1`.

**`P <= 3m-1`.** By (2), `|dS| >= (m+1-t)P + t(3m-1)`. This is linear in `P`. At
`P = 0` it is at least `m(3m-1) >= T`. At `P = 3m-1` it is `(m+1)(3m-1) >= T`.

**`P >= 3m`.** Write (1) as

```text
|dS| >= (m+1)P - sum_s b_s,     b_s = min(q_s, P - Phi(q_s)).
```

Let `b = max b_s`, attained at a slice with `q` words. If `b <= 0`, then
`|dS| >= (m+1)3m >= T`. Otherwise `P >= Phi(q) + b`, `t <= m+3` and `b <= q`, so

```text
|dS| >= (m+1)P - (m+3)b >= (m+1)Phi(q) - 2b >= (m+1)Phi(q) - 2q.
```

For `q = 2` this is `3m^2 + 2m - 5 >= T`. For `q >= 3` it is at least
`4m^2 - 4 - 2Q = 3m^2 - 9m - 10`, which is at least `T` when `m >= 13`. Here
`q <= P <= Q`.

This contradicts `|dS| < T` in every case. QED

## Remarks

- No direction has to be chosen, and the level-set bound is not used.
- `h = m` is used in `q_s >= 2` when `t >= m`, and in the clique reduction. For
  `h < m` a slice may be a single word, and this argument does not apply as is.
- The corner tables in `2026-12-19-coupled-slicing-scan.md` are not used beyond
  `m <= 15`. Its windows grow with `m`, so the corner is not `R = 2h + O(1)`.
