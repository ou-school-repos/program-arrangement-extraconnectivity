# Folding transfer to Hamming product graphs

This note makes the proposed “Hamming boundary plus folding toll” model precise.
The identity and the coloring lower bound below are proved by direct counting.
The reduction of arbitrary arrangement sets to down-sets remains a conjecture.

Write `m=n-k` and `q=m+1`. Let `K_q^k` denote the Hamming graph on `[q]^k`, with
edges between words differing in exactly one coordinate. For a set `S` in
`A(n,k)`, let `Σ_p(S)` be its coordinate-p support and `e(S)=Σ_p(|Σ_p(S)|−1)`
its side excess.

## Exact identity for narrow sets

Call `S` **narrow** if `|Σ_p(S)|≤q` for every coordinate. Choose an injection
`ℓ_p:Σ_p(S)→[q]` in each coordinate and let `T⊆[q]^k` be the coordinatewise
image of `S`. The maps preserve equality in each coordinate, so they preserve
the number `U` of occupied coordinate roots and the induced edges within the
set.

For an external vertex `w`, let `μ(w)` be the number of coordinate directions in
which `w` lies on an occupied line. Define collision excess `X=Σ_w(μ(w)−1)`,
summing over external vertices with `μ(w)≥1`. Let `X_K(T)` be this quantity in
`K_q^k`. The line incidences within each coordinate direction are partitioned by
roots and are preserved by `ℓ`. Overlap between distinct coordinate directions
is a two-coordinate corner. Its image under the original coordinate labels is
either injective, in which case it is a shared neighbor in `A(n,k)`, or
noninjective, in which case that overlap disappears. No other type of overlap is
possible. For a corner with `μ≥2`, every coordinate value lies in the
corresponding support `Σ_p(S)`: a witness in another direction fixes that
coordinate's value from a member of `S`. Thus the original-label map is defined
on every corner used in `Λ`.

Let `Λ(T,ℓ)` be the sum of `μ(w)−1` over those external corners of `T` with
`μ(w)≥2` whose coordinatewise real-label image is noninjective. For each
occupied coordinate root, both graphs have exactly `q` points on its line: `q`
symbols in `K_q^k`, and the current symbol plus the `m` fresh symbols in
`A(n,k)`. Thus the total number of external line incidences is the same,
`Uq−k|S|`. Subtracting collision excess from this incidence total gives

```text
|∂A(S)| = Uq − k|S| − X_A(S)
|∂K(T)| = Uq − k|S| − X_K(T)
X_A(S) = X_K(T) − Λ(T,ℓ)
```

and therefore the exact identity

```text
|∂A(S)| = |∂K(T)| + Λ(T,ℓ),       Λ(T,ℓ) ≥ 0.
```

If `e(S)≤m`, the coordinate supports can be relabeled to be pairwise disjoint:
their total size is `k+e(S)≤k+m=n`. Then every corner image is injective, `Λ=0`,
and the arrangement boundary equals the Hamming-product boundary. This is the
precise sense in which the embedding budget removes the folding cost.

## Down-set coloring model

Let `T⊆[q]^k` be a coordinatewise down-set containing the zero word. Its nonzero
symbol nodes are pairs `(p,a)` with `a>0` appearing in coordinate `p`; there are
exactly `e(T)` nodes. To realize `T` in `A(n,k)`, map the zero in coordinate `p`
to a fixed base symbol `b_p`, with all `b_p` distinct, and map the nonzero nodes
to the `m` symbols outside the base word. Require:

1. Distinct nodes in the same coordinate receive distinct symbols, so the
   coordinate relabeling is injective.
2. Nodes that occur together in a word of `T` receive different symbols, so
   every image word is injective.

Call such an assignment a valid coloring. For each external Hamming corner `w`,
charge `μ_T(w)−1` if two of its nonzero symbol nodes receive the same color. Let
`κ_m(T)` be the minimum total charge over valid colorings, with value `∞` if
none exists. The identity above shows that each valid coloring realizes an
arrangement set with boundary `|∂K(T)| + charge`. Consequently, for every `R`,

```text
Φ_A(n,k)(R) ≤ min { |∂K(T)| + κ_m(T) :
                    T⊆[m+1]^k a down-set, |T|=R }.
```

This is the candidate-family direction only. Equality requires proving that an
arbitrary arrangement set can be replaced by one of these colored down-sets
without increasing boundary; neither the ordinary Hamming compression theorem
nor the identity supplies that step.

## Toll lower bound from symbol reuse

For every down-set `T` and valid coloring, if `e=e(T)` nonzero symbol nodes are
colored with `m` free symbols, then

```text
charge ≥ min { Σ_c binom(r_c,2) : r_1+…+r_m=e, r_c≥0 }
       ≥ max(0,e−m),
```

where `r_c` is the number of nodes assigned color `c`.

To see this, take two distinct nodes with the same color. They cannot occur
together in a word of `T`, or that word would fail to be injective. They cannot
be in the same coordinate by condition 1. Since `T` is a down-set, the unit word
for each node belongs to `T`. The word having just those two symbols nonzero is
therefore outside `T` but adjacent to both unit words. It is a two-direction
corner and contributes at least one to the folding charge. Different node pairs
give different corners. Thus every same-color pair is charged. Summing over
color classes proves the first bound; the second follows from `binom(r,2)≥r−1`
for every `r≥1` and at most `m` nonempty classes.

For `e=qm+s`, `0≤s<m`, convexity sharpens the purely pigeonhole part to
`κ_m(T) ≥ s·binom(q+1,2)+(m−s)·binom(q,2)`. Structural restrictions on which
corners actually occur can make the true toll larger.

For the radius-one Hamming ball in `K_{m+1}^k`, this lower bound is exact. Each
coordinate has `m` nonzero nodes, and the same-coordinate hard constraints force
those nodes to use all `m` colors. Thus every color class has one node in each
coordinate. Every pair of same-color nodes in distinct coordinates creates a
distinct external corner of multiplicity two, so

```text
κ_m(T) = m·binom(k,2),
|∂K(T)| = m²·binom(k,2),
|∂A(S)| = m(m+1)·binom(k,2).
```

This recovers the full-Star boundary formula directly from the folding model.

## Status of the profile conjecture

The proposed exact formula is

```text
Φ_A(n,k)(R) = min_{down-set T⊆[m+1]^k, |T|=R}
                   (|∂K(T)| + κ_m(T)),       for m≥2.
```

The formula fails at `m=1`: the five-vertex path in `A(5,4)` has boundary 11,
while the down-set coloring model gives 12. The reported small-cell checks for
`m≥2` support the conjecture but do not prove the compression step or the
narrow-set reduction. In particular, the narrow reduction must handle sets with
more than `m+1` symbols in a coordinate; the exact identity above does not cover
them.

The supplied `folding-lab.tar.gz` contains `fold2.py`, which imports `fold.py`,
but `fold.py` is absent from the archive. The model outputs therefore need a
complete source bundle before the reported sweeps are independently
reproducible.
