# Coordinate-averaged slice probe (2026-12-16)

Computational probe of the coordinate-summed one-slice step in
`src/slice_step_search.cpp`. All non-exact rows are local-search lower bounds
(plus deterministic star/lopsided seeds), not proofs.

## Columns

For a set `S` of `R` injective `K`-words, let `D = U(S) - sigma_K(R)` and let
`p` range over the active coordinates (`step(S, p, ...)` true). Write `B_p` for
the slice-boundary sum along `p`, and `r_{p,s}`, `D_{p,s}` for the slice sizes
and slice deficits. The new ratio-of-sums columns are

    AVG_f = 2 * (sum_p B_p) /
            sum_p ( f(R) - sum_s f(r_{p,s}) + D^2 - sum_s D_{p,s}^2 ),

with `f = R lg R` (`AVG_LG`), `2E(R)` (`AVG_E`),
`BL(R) = sum_{i<R} bit_length(i)` (`AVG_BL`), and `CL(R) = R clog2 R`
(`AVG_CL`). Each is the ratio of the sums, not a per-coordinate minimum. The
implementation compares it with the per-coordinate minimum columns `STEP_*` and
the global `ALL_* = 2X/(f(R) + D^2)` columns.

Build/run:

    g++ -O2 -std=c++17 -o /tmp/slice_step_search src/slice_step_search.cpp
    /tmp/slice_step_search 800 1
    /tmp/slice_step_search 800 2

Both seeds gave identical maxima. The R sweep is
`{2,3,4,5,6,7,8,9,10,12,15,16,17,18,24,32,33,34,40,48,64}` and K includes `32`;
cells with `K*R <= 12` are exhaustive, the rest use hill climbing, lopsided
seeds and deterministic star seeds. Every reported row passed the slice
recurrence check.

## Observed maxima

| column      | max ratio |   K |   R | mode       |
| ----------- | --------: | --: | --: | ---------- |
| `STEP_LG`   |     9.590 |  32 |  33 | climb/star |
| `STEP_E`    |    31.000 |  32 |  33 | climb/star |
| `STEP_FREE` |    62.000 |  32 |  33 | climb/star |
| `SPLIT`     |     5.654 |   3 |  64 | climb      |
| `ALL_LG`    |     1.371 |   2 |   3 | exact      |
| `ALL_E`     |     1.500 |   2 |   3 | exact      |
| `STEP_BL`   |    10.333 |  32 |  33 | climb/star |
| `STEP_CL`   |     1.632 |  32 |  33 | climb/star |
| `ALL_BL`    |     2.000 |   2 |   2 | exact      |
| `ALL_CL`    |     1.333 |   2 |   2 | exact      |
| `AVG_LG`    |     9.590 |  32 |  33 | climb/star |
| `AVG_E`     |    31.000 |  32 |  33 | climb/star |
| `AVG_BL`    |    10.333 |  32 |  33 | climb/star |
| `AVG_CL`    |     1.632 |  32 |  33 | climb/star |

For the original K range `K <= 16`, the largest coordinate-summed ratios are
already at `K = 16, R = 17`: `AVG_LG = 5.468`, `AVG_E = 15`, `AVG_BL = 6`,
`AVG_CL = 10/7 = 1.429`. At `K = 8, R = 9` they are `3.091, 7, 3.5, 7/6`.

Maxima per tested non-power-of-two R (all K):

|   R | `ALL_LG` | `ALL_CL` | `AVG_LG` | `AVG_E` | `AVG_BL` | `AVG_CL` |
| --: | -------: | -------: | -------: | ------: | -------: | -------: |
|   9 |    1.046 |    0.918 |    3.091 |   7.000 |    3.500 |    1.167 |
|  10 |    1.040 |    0.947 |    1.389 |   2.000 |    1.477 |    1.067 |
|  12 |    0.887 |    0.853 |    0.977 |   1.000 |    1.062 |    0.930 |
|  15 |    0.799 |    0.790 |    0.994 |   1.021 |    1.065 |    0.980 |
|  17 |    0.851 |    0.771 |    5.468 |  15.000 |    6.000 |    1.429 |
|  18 |    0.823 |    0.758 |    1.080 |   1.175 |    1.103 |    0.947 |
|  24 |    0.788 |    0.765 |    0.912 |   0.920 |    0.946 |    0.895 |
|  33 |    0.787 |    0.751 |    9.590 |  31.000 |   10.333 |    1.632 |
|  34 |    0.775 |    0.742 |    0.938 |   0.987 |    0.946 |    0.843 |

The composite sizes `R = 18` (9+9) and `R = 34` (17+17) showed no inflation. The
spikes are at the single-star sizes `R = K+1`: `9, 17, 33`.

## Counterexamples

### 1. Global `C = 1` for LG is false

The exact `K = 2, R = 3` witness is

    (0 1), (2 3), (4 5)

Here `U = 6`, `sigma_2(3) = 4`, `D = 2`, `X = 6`, and
`2X / (3 lg 3 + D^2) = 12 / 8.754888 = 1.370663 > 1`. The `K = 2, R = 2` witness
`(0 1), (2 3)` also gives `4 / 3 > 1` (`D = 1`, `X = 2`).

### 2. Coordinate-summed CL exceeds `4/3`

The `K = 16, R = 17` single star has `D = 17`, `B_p = 15` on every coordinate,
and per-coordinate denominator `CL(17) - CL(16) + 17^2 - 17^2 = 85 - 64 = 21`.
Thus `AVG_CL = 2*16*15 / (16*21) = 10/7 = 1.428571 > 4/3`. Its witness is:

    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30)
    (1 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30)
    (0 3 4 6 8 10 12 14 16 18 20 22 24 26 28 30)
    (0 2 5 6 8 10 12 14 16 18 20 22 24 26 28 30)
    (0 2 4 7 8 10 12 14 16 18 20 22 24 26 28 30)
    (0 2 4 6 9 10 12 14 16 18 20 22 24 26 28 30)
    (0 2 4 6 8 11 12 14 16 18 20 22 24 26 28 30)
    (0 2 4 6 8 10 13 14 16 18 20 22 24 26 28 30)
    (0 2 4 6 8 10 12 15 16 18 20 22 24 26 28 30)
    (0 2 4 6 8 10 12 14 17 18 20 22 24 26 28 30)
    (0 2 4 6 8 10 12 14 16 19 20 22 24 26 28 30)
    (0 2 4 6 8 10 12 14 16 18 21 22 24 26 28 30)
    (0 2 4 6 8 10 12 14 16 18 20 23 24 26 28 30)
    (0 2 4 6 8 10 12 14 16 18 20 22 25 26 28 30)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 27 28 30)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 29 30)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 31)

The `K = 32, R = 33` single star is worse: `D = 49`,
`CL(33) - CL(32) = 198 - 160 = 38`, `B_p = 31`, so
`AVG_CL = 2*32*31 / (32*38) = 31/19 = 1.631579`. It is generated by the base
word `(0,2,4,...,62)` and, for `p = 0,...,31`, the leaf replacing coordinate `p`
by `2p+1`. Explicitly:

    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (1 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 3 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 5 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 7 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 9 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 11 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 13 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 15 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 17 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 19 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 21 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 23 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 25 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 27 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 29 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 31 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 33 34 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 35 36 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 37 38 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 39 40 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 41 42 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 43 44 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 45 46 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 47 48 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 49 50 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 51 52 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 53 54 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 55 56 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 57 58 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 59 60 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 61 62)
    (0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34 36 38 40 42 44 46 48 50 52 54 56 58 60 63)

The same `K = 32, R = 33` star also gives `AVG_LG = 9.590`, `AVG_E = 31`, and
`AVG_BL = 10.333` (numerator `2*32*31 = 1984`; per-coordinate denominators
`33 lg 33 - 32 lg 32 = 6.465`, `2`, and `6`, respectively). Global `ALL_CL`
stayed at `4/3` (attained by the `K = 2, R = 2` witness); no strict `C = 4/3`
counterexample to the global CL inequality was observed.

## Boundedness and pigeonhole

The coordinate-summed ratio is a denominator-weighted average of the
per-coordinate ratios, so an averaged bound `C` implies some coordinate step
with constant `C`. The data do **not** support a universal finite constant for
LG, E, or BL: on the single-star family `R = K+1`, the symmetry gives equal
ratios on every active coordinate. For `K = 8, 16, 32` these are:

|   K |   R | `AVG_LG` | `AVG_E` | `AVG_BL` | `AVG_CL` |
| --: | --: | -------: | ------: | -------: | -------: |
|   8 |   9 |    3.091 |       7 |      3.5 |      7/6 |
|  16 |  17 |    5.468 |      15 |        6 |     10/7 |
|  32 |  33 |    9.590 |      31 |   10.333 |    31/19 |

For these stars `D = D_big`, so `AVG_E = K-1` and
`AVG_LG = 2(K-1) / (log2 K + 1/ln 2 + o(1))`, which grows without bound along
`K = 2^j`; `AVG_BL` also grows like `2(K-1)/log2 K`. Because the single star is
symmetric across its `K` active coordinates, all its per-coordinate ratios are
equal to the averaged ratio: `STEP_* = AVG_*` on this family. Thus there is no
dimension-uniform constant even for the best-coordinate columns of these three
potentials: `STEP_LG <= 2` and `STEP_BL <= 2` are refuted by the stars, as is
the previously tested `STEP_CL <= 4/3` (`10/7` at `K=16`, `31/19` at `K=32`). In
contrast, `AVG_CL = 2(K-1)/(K + log2 K + 1) -> 2`, matching the observed values
`7/6, 10/7, 31/19`; the coordinate-averaged and best-coordinate CL columns do
not cross `2` on this tested family, so `C = 2` remains a candidate (not a
proved step inequality).
