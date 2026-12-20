# Zero slack at `k = 3`, `h = m`

**Current status (2026-12-20):** Paper 3 (`zero-slack-vertex.tex`) proves the
theorem by hand for every `m >= 2`, and Lean checks every `m >= 2`
(`ZeroSlackKappaThree.lean` for `m >= 10`, `ZeroSlackSmall.lean` below that);
the scan is an independent check. The sections
below record earlier, weaker states of the argument.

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

## Lowering the hand range to `m >= 5`

Notation as above. Only the cases `5 <= m <= 12` are new. Recall
`|dS| >= (m+1)P - sum_s b_s` with `b_s = min(q_s, P - Phi(q_s))`, `t <= m+3`,
and `P <= floor((T - 1 + |V|/2)/(m+1))`.

At the end of a block (fixed `s`), `Phi = (m+1)s - 2 floor(s^2/4)`; inside a
block `Phi` falls by one per step of `q`. So minima are read off block ends and
the cap.

### The common case: `Phi >= f` on `[3, P]`

Suppose this holds with `f` as in the table. Then:

- **`t = 1`:** `mq + Phi(q)` with `q >= 2m` is at least `T`.
- **`2 <= t <= m-1`, a non-clique slice:** `|dS| >= 2(m+1-t)^2 + tf >= T`.
  (All-clique slices are handled above.)
- **`t >= m`, `P <= 3m+3`:** `(m+1-t)P + t(3m-1)` is linear in `P` and in `t`;
  its corners are at least `T`.
- **`t >= m`, `P >= 3m+4`:** `b_s <= max(2, P - f)`, where the `2` covers
  `q_s = 2`. If `P >= f+2`, then `|dS| >= (m+3)f - 2P >= T` (table). Otherwise
  `|dS| >= (m+1)P - 2(m+3) >= 3m^2+5m-2 >= T`.

| `m` | `T` | cap on `P` | `f` | `P` covered | `(m+3)f - 2P` at the top |
| --: | --: | ---------: | --: | ----------- | -----------------------: |
|   7 | 112 |         58 |  24 | `P <= 44`   |                      152 |
|   8 | 144 |         70 |  26 | `P <= 62`   |                      162 |
|   9 | 180 |         83 |  29 | `P <= 79`   |                      190 |
|  10 | 220 |         97 |  32 | all         |                      222 |
|  11 | 264 |        112 |  40 | all         |                      336 |
|  12 | 312 |        128 |  44 | all         |                      404 |

### The top of the range for `m = 7, 8, 9`

Here some large slice has a small boundary, but they cannot all be large,
because `sum_s q_s = R <= |V|/2`. Pick `alpha >= 0` with `b_s <= alpha + q_s/2`.
This is automatic when `q_s <= 2 alpha`; otherwise it follows from
`Phi(q_s) + q_s/2 >= P - alpha`. Then, for every `t`,

```text
|dS| >= (m+1)P - (m+3) alpha - |V|/4.
```

| `m` | `P`      | `alpha`       | needed for `q > 2 alpha` | minimum of `Phi + q/2` there | result            |
| --: | -------- | ------------- | -----------------------: | ---------------------------: | ----------------- |
|   7 | `45..58` | `(8P-292)/10` |                `<= 40.8` |            `40`, then `42.5` | `>= T = 112`      |
|   8 | `63..70` | `P - 49`      |                     `49` |                         `54` | `291.5-2P >= 151` |
|   9 | `80..83` | `P - 57`      |                     `57` |                  at least 57 | `354-2P >= 188`   |

For `m = 7` the value `40` occurs only for `q <= 20`, which lies above `2 alpha`
only when `alpha < 10`, where `P - alpha < 39.2`.

### `m = 5, 6`: use the smaller side

`S` is the smaller side after deleting `dS`, so `R <= (|V| - |dS|)/2`. Hence
`P <= floor((T - 1 + |V|)/(2(m+1)))`, and if `b_s <= alpha + beta q_s` for all
slices then

```text
(1 - beta/2) |dS| >= (m+1)P - (m+3) alpha - beta |V|/2.
```

The common case above applies unchanged (`P <= 3m+3` corners and the two-vertex
slices included).

| `m` | `T` | `\|V\|` | cap on `P` | `f` on `[3, P]` | common case covers |
| --: | --: | ------: | ---------: | --------------: | ------------------ |
|   5 |  60 |     336 |         32 |              14 | `P <= 26`          |
|   6 |  84 |     504 |         41 |              20 | `P <= 34`          |

- **`m = 6`, `P = 35..41`:** `beta = 1/2`, `alpha = (7P - 189)/9`. For
  `q > 2 alpha` one needs `Phi(q) + q/2 >= (2P + 189)/9 <= 30.2`; on `[13, 41]`
  the minimum is `32`, at `q = 16`.
- **`m = 5`, `P = 28..32`:** `beta = 1/2`, `alpha = (6P - 129)/8`. For
  `q > 2 alpha` one needs `Phi(q) + q/2 >= (2P + 129)/8`, which is at most
  `24.2`; the minimum there is at least `24`, with `24` only at `q = 12`, where
  `P = 28, 29` need `23.2, 23.4` and `P >= 30` has `2 alpha > 12`.
- **`m = 5`, `P = 27`:** `beta = 1/4`, `alpha = 27/4`. For `q <= 9` use
  `b_s <= q_s`; for `10 <= q <= 24`, `Phi(q) >= 81/4 - q/4`; for `q >= 25`,
  `Phi(q) >= 14`. Then `(7/8)|dS| >= 162 - 54 - 42 = 66`, so `|dS| > 60`.

### `m <= 4`

At `m = 4`, `P = 20`, the same line method is short by a little. `2 <= m <= 4`
still rests on the scan.

**Status of this section:** hand arithmetic for `5 <= m <= 12`, rechecked by a
second reviewer. It is now in Paper 3 (`zero-slack-vertex.tex`), which uses the
smaller-side cap for all these `m` and so differs in some table entries.
