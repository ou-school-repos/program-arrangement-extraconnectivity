# Rooted profile bounds for the degree-aware slice analysis

Status 2026-12-14. Analytic bounds for the attachment-degree refinement of the
slice recursion; no set search.

## Lemma R: full and one-short stars

Let `A(n,k)` have `m=n-k`, and let `u` be a vertex. Its degree is `km`.

- **Full degree (`d=km`).** If `|Q|=km+1` and `u` has all `km` neighbours in
  `Q`, then `Q=N[u]`, and
  `|∂Q| = C(k,2) m(m+1)`.
  Indeed `N[u]` has `km+1` vertices, so `Q=N[u]`; a boundary vertex is obtained
  by changing two coordinates with distinct symbols outside `supp(u)`, giving
  `C(k,2)m(m+1)`.
- **One short (`d=km−1`) in `A(9,4)` (`k=4, m=5`).** Write `u` for the root,
  delete one of its 20 neighbours, and add one extra vertex `x∉N[u]`. Direct
  local counting of `W(A)` and `W(x)` gives
  `|∂Q| ≥ 187`, attained when `x` is at Hamming distance 2 from `u` (108 of the
  distance-2 choices give 187). For `x` at distance ≥3 the boundary is at least
  195. Thus the top two rooted values are 180 and 187, both strictly above the
  unrooted minimum `Φ_{9,4}(21)` (best known value 163, model/annealing).

## Partial-star bound (`scripts/check_rooted_profile_bound.py`)

Let `A=Q∩N(u)`, `|A|=d`, with `d_p` neighbours of `u` in direction `p` and
`d^α` using symbol `α∈[n]\supp(u)`. The external neighbours of `A` outside
`N[u]` form a union `W(A)` of sets of size `(k-1)m`; two sets intersect in one
vertex exactly when their directions and symbols both differ, and triple
intersections are empty. Hence

\[
|W(A)|=d(k-1)m-\binom d2+\sum_p\binom{d_p}2+\sum_\alpha\binom{d^\alpha}2
\ge B_{\min}(d),
\]

where `B_min(d)` is the minimum over `0-1` `k×m` patterns with `d` ones.
Since `Q` has `a-1-d` points outside `N[u]` that can absorb at most that many
vertices of `W(A)`,

\[
|\partial Q|\ge (km-d)+\max\bigl(0,\ B_{\min}(d)-(a-1-d)\bigr).
\]

For `A(9,4)`: `B_min(0..20) = 0,15,29,42,54,66,78,89,99,109,118,127,135,143,
150,156,162,168,173,177,180`.

## Bottleneck evaluation (`(21,1,1,1,1,1)`, `P=21`)

In the `(21,1^5)` configuration, five singleton slices attach at a projection
`u∈Q`, `|Q|=21`. A singleton at symbol `i` absorbs at most
`min(16, deg_Q(u))` neighbours of `u` (at most 16 because one of the five
available replacement symbols is `i`, and the slice graph excludes the large
slice's own symbol). It therefore contributes at least
`20−min(16,d)`. With the constant term `(m+1)P−R=100`,

\[
|N|\ge 100+|\partial Q|+5\bigl(20-\min(16,d)\bigr).
\]

Using the partial-star bound and the proved recursive value `L_{9,4}(21)=144`
gives minimum **279** (at `d=13`; `d=14–16` give 280–282), still below 298.
Even replacing the proved value by the best known (unproved)
`Φ_{9,4}(21)=163` gives **283** (at `d=16`).
The exact top values give 300 (`d=20`) and 307 (`d=19`).

So the bottleneck now reduces to a **moderate-degree rooted profile**: to make
the total at least 298 one needs rooted bounds `|∂Q| ≥ 163,168,173,178` at
`d=13,14,15,16` (and `|∂Q| ≥ 178` for `d=17–20`, already met at `d=19,20` by
the exact top values). The best known 21-set (`|∂Q|=163`) has maximum internal
degree 5, so the degree tradeoff is real; proving these moderate-degree bounds
is the next analytic lemma, after which the degree-state DP should be rerun.
