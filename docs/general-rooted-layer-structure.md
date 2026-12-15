# Rooted layers in the general arrangement graph

This note isolates the part of the rooted argument that is uniform in the
parameters. Write `m=n-k` and fix a root `u` of `A(n,k)`. Let `L_j` be the set
of vertices at graph distance exactly `j` from `u`.

## The first two layers

The root has `km` neighbours, so `|L_1|=km`. To describe `L_2`, choose two
coordinates `p,q`. Along a length-two path changing these coordinates, the
endpoint has one of two forms:

1. Both coordinates receive distinct symbols from the `m` symbols absent
   from `u`. There are `m(m-1)` endpoints.
2. One coordinate receives the original symbol from the other coordinate,
   which was freed by the first move, while the other receives one of the `m`
   absent symbols. There are `2m` endpoints.

These classes are disjoint, and each endpoint determines its changed coordinate
pair. Consequently

```text
|L_2| = binom(k,2) * m(m+1).
```

For a fixed `x in L_1`, there are exactly `(k-1)m` neighbours in `L_2`: choose
one of the other `k-1` coordinates and replace its symbol by one of the `m`
symbols available at `x` that make the endpoint distance two from `u`.
Two distinct vertices of `L_1` have at most one common neighbour in `L_2`.
If they change the same root-coordinate, they have no common `L_2` neighbour.
If they change different root-coordinates, a common endpoint must change those
two coordinates, and its entries there are forced. Thus, for any
`A subset L_1` with `|A|=d`, inclusion-exclusion through pairs gives the
uniform shadow estimate

```text
|N(A) intersect L_2| >= max(0, d(k-1)m - binom(d,2)).
```

Apply this to a set `Q` of size `a` containing `u`, with `d` of the root's
neighbours in `Q` and `t_2=|Q intersect L_2|`. The `L_1` and `L_2` boundary
contributions are disjoint, and at most `t_2` shadow vertices can be absorbed
by `Q`. Therefore the following rooted bound is uniform in `n,k,a,d`:

```text
|partial Q| >= km - d
             + max(0, d(k-1)m - binom(d,2) - t_2).
```

It is not expected to be sharp for large `d`; the next layer and stronger
incidence information are exactly what the parameter-specific LP tables add.

This bound is deliberately generic. In `A(9,4)`, the exact `B_min` table is
stronger once `d` is large; it exploits the full incidence pattern rather than
only pairwise codegrees.

## Neighbours from `L_2` to `L_3`

Every `x in L_2` differs from the root in two coordinates, say `p,q`. Changing
any untouched coordinate `r` to one of the `m` symbols available at `x` gives
a valid vertex differing from `u` in three coordinates. These `(k-2)m`
vertices are distinct and lie in `L_3`.

For the first endpoint type above (two absent symbols), changing either of the
two touched coordinates cannot reach `L_3`: every valid result is at distance
at most two from `u`. Thus its `L_3` degree is exactly `(k-2)m`. For the second
type (a transfer of one original root symbol), changing the other touched
coordinate to the root symbol freed by the transfer produces the coordinate
swap. That swap has graph distance three, and it is the only additional
`L_3` neighbour. Its `L_3` degree is exactly `(k-2)m+1`.

The two endpoint types occur respectively
`binom(k,2)m(m-1)` and `k(k-1)m` times. Hence the layer counts and degrees
reported for `A(9,4)` are instances of formulas valid for every `n>k`:

```text
|L_0| = 1
|L_1| = km
|L_2| = binom(k,2)m(m+1)
L_2-to-L_3 degrees = (k-2)m or (k-2)m+1.
```

For `A(9,4)`, `(m,k)=(5,4)`, these give layer sizes `1,20,180` and `L_2` to
`L_3` degrees `10` and `11`, with 120 and 60 vertices of the two types. This
recovers those local facts algebraically rather than treating them as isolated
enumeration output.

## What remains parameter-specific

The next rooted step is a lower bound on the outward boundary of a chosen set
in `L_3` (or in the union of layers at distance at least three). The current
`h(s)` tables use finite degree/codegree LP certificates tailored to particular
`(n,k)`. A general theorem would replace them with symbolic bounds depending on
`m,k`, while retaining the same incidence and wedge-count proof. The `A(10,5)`
capstone is then one parameter instance of a general rooted-layer/slice
recurrence, rather than the intended endpoint.
