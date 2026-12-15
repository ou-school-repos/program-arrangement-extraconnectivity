# Residual connectivity of star cuts

Status: residual-component theorem formalized as
`Arrangement.StarCut.star_cut_two_components`, and the `kappa_g` corollary
formalized as `Arrangement.ExtraConnectivity.star_boundary_isGExtraCut` and
`kappa_le_star_boundary`; all are in the proof audit. The stronger numerical
bound `|W| >= k(k-1)m` remains paper-only; the full-star boundary count is
formalized in `Arrangement.FullStar.card_boundary_fullStar`.
Checked computationally on small cells as described below. Novelty has not been
checked against the literature.

## Statement

Let `n > k >= 3`, `m = n-k`, let `v` be a vertex of `A(n,k)`, and let `S` be any
set with `v in S` and `S` contained in the closed neighbourhood `N[v]`. This
covers the full Star `S = N[v]` and every partial star, including the Rook-Star.

**Theorem.** `A(n,k) - N(S)` has exactly two components, `S` and `W = V \ N[S]`,
and `|W| >= km+1 >= |S|`.

**Corollary.** `N(S)` is a `g`-extra cut for every `0 <= g <= |S|-1`, so
`kappa_g(A(n,k)) <= |N(S)|`.

This is an upper bound only. It does not use, or feed into, the lower bound
`kappa_g >= min Phi(r)` in `phase-envelope-theory.md`, section 7.

## Proof

`S` is connected through `v`, and no edge joins `S` to `W`. It remains to show
that `W` is connected and large enough.

Relabel so that `v = (1,...,k)`. For a vertex `x`, let `h(x)` be the number of
positions with `x_i != i`. Every vertex of `S` has `h <= 1`, so every vertex of
`N[S]` has `h <= 2`. Hence every vertex with `h >= 3` lies in `W`. In particular
the set `D = {x : h(x) = k}` lies in `W`, because `k >= 3`.

### Every vertex of W reaches D inside W

Take `x in W`. Since `v in S`, `x` is not in `N[v]`, so `h(x) >= 2`.

- If `h(x) = 2`, some position `l` has `x_l = l` (as `k >= 3`). Since `m >= 1`,
  some symbol `s` is unused by `x`; `s != l` because `l` is used. Setting
  `x_l := s` gives a neighbour with `h = 3`, which lies in `W`.
- If `3 <= h(x) < k`, repeat the same move. Each step raises `h` by one, so the
  path stays in `W` and ends in `D`.

This includes the transposed copies of `v` (`x_i = j`, `x_j = i`). They have
`h = 2` but graph distance 3 from `v`: a direct swap would repeat a symbol, so a
spare symbol is needed. Hence they lie in `W`. Since `k >= 3`, there is a fixed
position `l` outside `{i,j}`, so the ascent move applies.

### D is connected

Draw `x` as the digraph on the symbols `[n]` with an arc `i -> x_i` for each
position `i in [k]`. In-degrees are at most one. The symbols `k+1,...,n` are
sinks. The digraph is a disjoint union of paths ending at sinks and directed
cycles, and `x in D` means there are no loops. Call a symbol of in-degree zero a
_hole_; there are exactly `m >= 1`, each the head of a path (a lone sink is a
trivial path). A move redirects one arc `i -> x_i` to `i -> s` for a hole
`s != i`; then `x_i` becomes a hole. Each such move is an edge of `A(n,k)` and
stays in `D`.

1. **Remove cycles.** Pick `i` on a cycle and any hole `s`. A hole is not on a
   cycle, so `s != i`. Redirecting `i` to `s` joins the whole cycle to the front
   of the path headed by `s`. The number of cycles drops by one.
2. **Merge paths.** Let `P` be the path ending at sink `k+1`, with head `p`. For
   another nontrivial path `Q`, ending at sink `q`, let `i` be the vertex with
   `i -> q`. Redirect `i` to `p` (`i != p` as they lie on different paths). This
   puts all of `Q`'s positions in front of `P`. Repeat until there is one
   nontrivial path `w_1 -> ... -> w_k -> k+1`.
3. **Rotate prefixes.** Take `2 <= l <= k` and `1 <= j < l`. Redirect `w_l` to
   the hole `w_1`. This closes `w_1,...,w_l` into a cycle and leaves a path with
   head `b = w_{l+1}` (or `b = k+1` if `l = k`). Now redirect `w_j` to the hole
   `b`. The word becomes `w_{j+1},...,w_l, w_1,...,w_j, w_{l+1},...,w_k`: the
   first `l` letters, rotated by `j`.

The rotations of the first two letters and of all `k` letters are a
transposition and a `k`-cycle that generate the symmetric group. So every word
is reachable. All edges are undirected, so any two vertices of `D` are
connected. QED for connectivity.

### Size

Choose `x_1, x_2, ...` in order with `x_i != i`. At step `i` at most `i` symbols
are forbidden, so there are at least `n-i` choices and
`|D| >= (n-1)(n-2)...(n-k)`. For `k >= 3` this product includes the distinct
factors `n-1 >= k`, `n-2 >= k-1` and `n-k = m`. Therefore
`|W| >= |D| >= k(k-1)m >= 2km >= km+1`. QED.

## Full Star boundary

The formula below is formalized in Lean as
`Arrangement.FullStar.card_boundary_fullStar`, and gives the parameterized
upper bound `Arrangement.FullStar.kappa_le_fullStar_formula` (with the
`A(10,5)` instance `kappa_le_fullStar_A10_5`).

For `S = N[v]`, a vertex with `h = 2`, differing at positions `i,j`, is adjacent
to `S` exactly when it is not the transposition: if, say, `x_i != j`, then
resetting `x_j := j` is injective and gives a leaf. If it is the transposition,
resetting either position breaks injectivity. For a fixed pair, each of `x_i`,
`x_j` has `m+1` options among the two freed symbols and the `m` spares, other
than its own original symbol. Remove the `m` equal spare choices and the one
transposition: `(m+1)^2 - m - 1 = m(m+1)`. So

```text
kappa_g(A(n,k)) <= C(k,2) m (m+1)     for n > k >= 3, 0 <= g <= km.
```

Examples: `kappa_30(A(11,6)) <= 450`, `kappa_42(A(13,7)) <= 882`,
`kappa_126(A(25,7)) <= 7182`. The formula also reproduces earlier searched cuts:
180 in A(9,6), 168 in A(10,8) and 4368 in A(20,8).

## Rook-Star in A(22,17)

The 18-vertex set (the centre plus one leaf per position, with spare symbols
used with multiplicities 4,4,3,3,3) is a partial star, so the theorem applies. A
direct recount of its boundary gives `|N(S)| = 1313`, `D = 17`, `X = 115`. Hence
`kappa_17(A(22,17)) <= 1313`. The Hamming expression at `R = 18` is 1314.

## Why k >= 3 is needed

In `A(n,2)` the transposition of `v` has no neighbour in `V \ N[N[v]]`, so
deleting the full Star's boundary isolates it. For `g = |S|-1 >= 1` that cut is
not valid. Partial stars with `k = 2` are not covered here. The cases `k = 1` (a
clique) and `m = 0` (no edges) are also excluded.

## Finite check

`python3 scripts/star_cut_check.py` (random seed 1, no code shared with the C++
tools; includes the A(22,17) recount) ran every cell with `2 <= k <= 7`,
`k < n <= 11` and `n!/(n-k)! <= 60000`:

- For each cell with `k >= 3`, the full Star gave exactly two components of the
  stated sizes, `|N(S)|` matched the formula, and `D` was connected.
- 672 partial-star trials with `k >= 3` (empty, single-leaf, all-but-one and
  random leaf sets) had no failures.
- Every `k = 2` full Star left an isolated vertex.

The check supports the proof but is not part of it.
