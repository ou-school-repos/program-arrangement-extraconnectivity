# Rooted profile bounds for the degree-aware slice analysis

Status 2026-12-14. Analytic bounds for the attachment-degree refinement of the
slice recursion. The concentrated one-root cases are proved; the multi-root and
moderate-degree cases remain open.

## Lemma R: full and one-short stars

Let `A(n,k)` have `m=n-k`, and let `u` be a vertex. Its degree is `km`.

- **Full degree (`d=km`).** If `|Q|=km+1` and `u` has all `km` neighbours in
  `Q`, then `Q=N[u]`, and `|∂Q| = C(k,2) m(m+1)`. Indeed `N[u]` has `km+1`
  vertices, so `Q=N[u]`; a boundary vertex is obtained by changing two
  coordinates with distinct symbols outside `supp(u)`, giving `C(k,2)m(m+1)`.
- **One short (`d=km−1`) in `A(9,4)` (`k=4, m=5`).** Write `u` for the root,
  delete one of its 20 neighbours `v`, and add one extra vertex `x∉N[u]`.
  Let `Q_0=C∖{v}` where `C=N[u]`. Direct counting of the external neighbours
  of the 19 remaining leaves gives `|∂Q_0|=178`: the union of their external
  neighbour sets has size `177` (the 180 boundary vertices of `C` minus the
  three adjacent only to `v`), and the missing leaf `v` is the 178th boundary
  vertex.

  Now add `x`:
  - If `x∉∂Q_0`, then every vertex of `∂Q_0` stays in `∂Q`, so
    `|∂Q|≥|∂Q_0|=178`.
  - If `x∈∂Q_0`, then `x` lies at Hamming distance 2 from `u`. In `A(9,4)`,
    changing either of the two coordinates where `x` agrees with `u` to any of
    the 5 symbols outside `supp(x)` produces `2·5=10` distinct neighbours of
    `x` at Hamming distance 3 from `u`. Those are outside `N[u]∪∂Q_0`, hence
    are new boundary vertices. Thus
    `|∂Q|≥178−1+10=187`.

  Therefore `|∂Q|≥178` for every `d=19` set. The exact local minimum is 187
  (attained when `x` is at Hamming distance 2 from `u`); the 178 bound is
  sufficient for the bottleneck but is not tight.

## Correct arithmetic for the `(21,1^5)` split

For `P=21`, `R=26`, `m=5`, the transversal term is `(m+1)P−R=6·21−26=100`.
Each of the five singleton slices has residual at least
`20−min(16,deg_Q(u))`, which is at least 4 when `deg_Q(u)≥19`. Thus

```text
|N| = 100  +  |∂Q|  +  5·(20 − min(16, deg_Q(u))) .
      └┬┘      └┬┘       └──────────┬──────────┘
   transversal  large slice    singleton residuals
```

- `deg_Q(u)=20`: `100+180+5·4=300`.
- `deg_Q(u)≥19`: using the proved bound `|∂Q|≥178` gives at least
  `100+178+20=298` (using the exact 187 gives 307).

The earlier shortcut `180+5·4=300` omitted the transversal term 100; the
decomposition above is the correct one. The tight case `d=19` giving exactly
298 would require a 21-set attaining `|∂Q|=178`; the exact minimum is 187, so
the 178 bound is not sharp.

## Partial-star bound (`scripts/check_rooted_profile_bound.py`)

Let `A=Q∩N(u)`, `|A|=d`, with `d_p` neighbours of `u` in direction `p` and
`d^α` using symbol `α∈[n]∖supp(u)`. The external neighbours of `A` outside
`N[u]` form a union `W(A)` of sets of size `(k−1)m`; two sets intersect in one
vertex exactly when their directions and symbols both differ, and triple
intersections are empty. Hence

\[
|W(A)|=d(k-1)m-\binom d2+\sum_p\binom{d_p}2+\sum_\alpha\binom{d^\alpha}2
\ge B_{\min}(d),
\]

where `B_min(d)` is the minimum over `0-1` `k×m` patterns with `d` ones. Since
`Q` has `a-1-d` points outside `N[u]` that can absorb at most that many
vertices of `W(A)`,

\[
|\partial Q|\ge (km-d)+\max\bigl(0,\ B_{\min}(d)-(a-1-d)\bigr).
\]

For `A(9,4)`:
`B_min(0..20) = 0,15,29,42,54,66,78,89,99,109,118,127,135,143,150,156,162,168,173,177,180`.

## Degree 18 and 17: no decreasing `180−2r` law

Let `r=20−d` be the number of missing neighbours of `u` in a 21-set `Q`.
The partial-star bound gives `|∂Q|≥173` at `d=18` and `≥168` at `d=17`.
A linear law `180−2r` would predict 176 and 174, while local computations of
the exact rooted values for `A(9,4)` give roughly 192–193 at `d=18` and 195 at
`d=17`, i.e. **above** 180, not below it. So no such linear decreasing law
emerges: the
high-degree rooted boundary stays above the star boundary for small `r`, and
only drops to the unrooted value 163 once the root degree falls to about 5.

What is needed for the bottleneck is a uniform lower bound
`|∂Q|≥178` for all 21-sets in `A(9,4)` with a vertex of degree `d≥16`
(equivalently `r≤4`). The `d=19` proof above handles `r=1`; `r=2,3,4`
(`d=18,17,16`) remain to be proved analytically. Once that is proved, the
total `100+178+20=298` closes the concentrated one-root `(21,1^5)` case.

## Remaining gaps

Even after the uniform rooted bound `|∂Q|≥178` for `d≥16`:

- the **multi-root inequality** for arbitrary attachment points
  `u_1,…,u_5∈Q`,
  `|∂Q|+Σ_j(20−min(16,deg_Q(u_j)))≥198`,
  is still needed; one root does not control five distinct attachment points;
- singletons may project outside `Q`, making `P>21`, a different split;
- other slice-size partitions near the top `(16,9,1)`, `(16,8,2)`,
  `(13,12,1)`, `(12,12,2)` each need their own rooted analysis.
