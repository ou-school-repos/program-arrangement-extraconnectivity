# Slice induction as a proved recursion

Status 2026-12-14. This note records an analytic lower-bound recursion for
`Φ_{A(n,k)}(R)` and why its size/incidence relaxation does not reach 298 at
`A(10,5), R=26`.

## Exact slice formula

Fix a coordinate `q` of `A(n,k)`, write `m=n-k`, and let `Q_i` be the slice of
projections onto the other `k-1` coordinates at symbol `i∈[n]`:

- `a_i = |Q_i|`, `R = Σ_i a_i`;
- `P = |∪_i Q_i|` is the projection size;
- `Q_i ⊆ A(n-1,k-1)` on the alphabet `[n]∖{i}`, with boundary `∂Q_i` in that
  graph.

Then

```text
|N(S)| = (m+1)P − R + Σ_i |∂Q_i ∖ P|.
```

The first term counts neighbours obtained by changing coordinate `q` (for each
projection word `u∈P`, there are `m+1` available symbols and `r(u)` occupied
ones), and the second counts changes in the other coordinates whose target
projection lies outside `P`.

## Size relaxation and incidence refinement

For each slice, `∂Q_i ∩ P ⊆ (P-words avoiding i) ∖ Q_i`. Let `f_i` be the number
of words of `P` containing symbol `i`. Since projection words are injective
`(k-1)`-tuples,

```text
Σ_i f_i = (k-1)P,      0 ≤ f_i ≤ P-a_i (active i),      f_i ≤ P (inactive i).
```

Therefore

```text
|∂Q_i ∖ P| ≥ max(0, Φ_{n-1,k-1}(a_i) − (P − f_i − a_i)).
```

Minimising over the incidence vector `f` (closed form: fill zero-cost capacity
on inactive symbols and on negative-`c_i` active slices, then pay unit cost for
the remaining quota) gives a valid bound depending only on the slice-size
partition and `P`. The base `k=1` is `A(n,1)=K_n`, with `Φ(R)=n−R`.

`scripts/slice_induction_bound.py` evaluates this recursion.

## Results

- With the recursive bound alone, `L(A(10,5),26) = 244`.
- Even substituting the best known (model/annealing, not proved) `A(9,4)`
  profile for the slice profiles (`R=1..26`:
  `20,34,47,56,68,76,84,88,99,106,113,116,123,126,129,128,139,146, 153,156,163,166,169,168,179,186`)
  gives only **263**.
- The target is **298**, so the gap is **35** even with the best known `A(9,4)`
  values.
- Sanity checks: the recursive bound never exceeds the exact profiles; it is
  tight at `A(6,3), R=7` (25) but loses already at `A(5,3), R=5` (12 vs 14).

## Exact small profiles and the folded-model comparison

The exact `A(7,2)` profile (proved by integer programming) is

```text
R = 1..21:
10 14 17 16 19 18 20 19 18 20 19 18 | 20 19 18 20 19 18 19 18 17
```

The slice recursion is identical through `R=12` and lower from `R=13` onward
(`19 18 17 16 17 16 15 14 14`). Feeding the exact `A(7,2)` values into the
recursion leaves all `A(8,3)` bounds through `R=21` unchanged, so the loss
arises at the `A(8,3)` slice step rather than at the base.

For `A(8,3)` the proved recursion lower bound and the folded-model upper bound
agree closely at small `R` and separate later:

```text
R      1-8              9-16            17-21
rec    15 24 32 36 42   54 58 61 60    72 72 73 74 75
       46 49 48         64 68 70 69
fold   15 24 32 36 42   55 58 61 60    73 72 78 80 83
       43 46 49 48     66 68 71 70
```

The integer-programming run for `A(8,3)` did not prove useful lower bounds
past `R=2`; its best sets are upper bounds only. The gap at `R=17..21` is
therefore unresolved as an exact profile statement.

## Degree-augmented slice DP at `A(10,5), R=26`

`scripts/slice_induction_bound.py` adds a max-degree/rooted-layer refinement
to the top-level slice bound. For each partition and projection size `P`, let
`Q_1` be a largest slice of size `a_1` and `Delta` its maximum internal degree.
The rooted layered bound controls `|dQ_1|`; smaller slices absorb at most
`a_i * 4 min(4, Delta+1) + (P-a_1)` boundary points by the coordinate-clique
argument, and the exact incidence allocation is retained. Minimising over
`Delta` reduces the 482 sub-298 `(partition,P)` pairs (95 partitions) of the
plain recursion to 406 pairs across 81 partitions after the separately proved
`(21,1^5), P=21` case is removed. The worst survivors are star-well pairs such
as `(21,1^5), P=22` with bound 264; the two-slice overlap `(13,13), P=13` has
bound 296. Thus the generic degree bound still leaves a genuine residue
requiring the symbol-level absorption identities (as for `(21,1^5)`) or
relative-isoperimetry arguments. The extension of the `O3` degree/codegree LP
table through `s=26` supports all slice sizes and outside-root placements used
here.

For a smaller slice of size `a_i`, the absorption upper bound used in the
incidence allocation is
`a_i*Delta + min(a_i,P-a_1)*max(0, per_vertex_cap-Delta) + (P-a_1)`.
The positive part is necessary: if the outside-source cap is below `Delta`,
that slice may lie entirely inside `Q_1`, so outside points cannot be assumed
to reduce the absorption upper bound. The implementation applies this clamp;
the current `degree_augmented_dp.py` leaves 406 pairs / 81 partitions, and
`a94_degree_augmented.py` (with the A(9,4) lift below) leaves 316 pairs / 60
partitions.

## Why the relaxation is not tight at R=26

The bound 263 is attained by the partition `(21,1,1,1,1,1)` with `P=21`: one
21-point slice and five singleton slices whose projections all lie in the big
slice. This configuration is feasible (the multiplicity is `6=m+1`): take a
closed neighbourhood slice `Q_1 = N[u]` in `A(9,4)` and five other slices at the
same projection `u`. Its true boundary is **300**, not 263:

- `|∂Q_1| = 180` because a radius-one ball in `A(9,4)` has boundary
  `C(4,2)·5·6 = 180`, while the best known value `Φ_{9,4}(21)=163`
  (model/annealing, not proved) is attained by a different 21-set;
- each singleton slice contributes 4 external points, not 0, because
  `|N(u) ∩ Q_1| = 16 < 20`.

So the relaxation separately assumes that a slice attains `Φ(a_i)` and that its
boundary is absorbed by `P`. These cannot happen simultaneously: the set that
absorbs a singleton's boundary must contain its closed neighbourhood, while a
minimum-boundary slice does not. Closing the gap requires a **relative
isoperimetric profile** `min |∂Q ∖ P|` over pairs `Q ⊆ P` (including incidence
data), which is richer than slice sizes. In particular, the size-only slice DP
cannot prove 298 and route 1 needs that two-level state or an LP over local
overlap types (route 2).

## Joint-coordinate concentration (new reduction, not yet in Lean)

The slice bound may be applied in any of the 5 coordinates, so a set `S` with
`|S|=26` in `A(10,5)` is open only if **every** coordinate's slice partition is
among the survivors of `scripts/degree_augmented_dp.py`. Those survivors
(81 partitions) all have largest part `>=13`. Hence in every coordinate `p`
some symbol `c_p` occupies `a_p>=13` points. Two facts follow:

* If `a_p+a_q>26` the symbols differ, because no vertex repeats a symbol and
  `alpha_i(p)+alpha_i(q)<=|S|`. So for `a_p>=14` the centre
  `c=(c_1,...,c_5)` is a legal vertex.
* `sum_v d_H(v,c)=sum_p (26-a_p)<=65`, so `S` sits in a Hamming-concentrated
  neighbourhood of `c` (mean distance `<=2.5`; the Star has `a_p=21`, mean `~1`).

This turns the open problem into a bounded-radius problem around a centre,
which is where exact local identities (the `(21,1^5)` count, the two-root
bound of `scripts/singleton_star_v2.py`) apply. Restricting the A(9,4) slice
recursion to partitions with largest part `>=12..14` does *not* raise
`L_{9,4}(21..25)` (163 stays at R=25): the recursion minimum is attained at
large-part partitions already, so the loss really is the big-slice regime.
With the multiplicity of the maximum-degree attachment root maximised over
`c=1,...,min(5,r)`, `scripts/singleton_star_v2.py --lift` proves the
`(a,1^r)` lower bound reaches 298 for `a=20..25`. The cases `a<=19` remain
below target in this relaxation; for example `(19,1^7)` gives 291. These are
lower bounds for the slice relaxation, not boundary values of actual sets.

## A(8,3) layer constants (groundwork for the rooted lift one level down)

`scripts/check_layer_constants.py 8 3` (BFS from a root): layers
`1,15,90,213,17`; every L2 vertex has 5 or 6 L3-neighbours (60 with 5, 30 with
6); two L2 vertices share at most one L3 neighbour; two vertices have at most 4
common neighbours (adjacent) or 2 (non-adjacent). So the A(9,4) argument ports
with `L1=15-d`, `B_min(3,5,d)` (`0,10,19,27,35,42,49,56,62,67,72,77,81,85,88,90`),
shadow `5 t2 - C(t2,2) - t3`, and the `h83(t3)` LP table below.

With that, the root-degree layered bound in A(8,3) exceeds the proved
recursion value for large root degree: for `a=21` (recursion 75) it gives
72, 80, 83, 86, 88, 90 at `d=10..15`; for `a=25` (recursion 79) it gives
72, 76, 84, 89 at `d=12..15`. For `d<=9` it is weaker than the recursion, so
the gain applies only to sets with a high-degree vertex; a matching
small-degree isoperimetric bound is still missing. The degree-augmented lift at
A(9,4) is now implemented below.

### Outward H-boundary LP for A(8,3)

The rooted lift at A(9,4) also needs a lower bound for the outward boundary of
`O3` in `H={distance >= 3}` around a root of A(8,3). The BFS layers have sizes
`1,15,90,213,17`. In `H`, the three coordinate swaps have degree 5 and
pairwise disjoint neighborhoods; every other vertex has degree at least 12;
every pair has at most four common H-neighbors. These facts are asserted by
`scripts/check_layer_constants.py 8 3`.

The same degree/codegree LP used for A(9,4), now with three low vertices of
degree 5 and high vertices of minimum degree 12, gives the rigorous dual-bound
table

```text
h83(0..26) = 0, 5, 10, 12, 13, 14, 13, 14, 14, 14, 14, 14, 13, 13,
             12, 12, 11, 11, 10, 10, 9, 8, 8, 7, 6, 6, 5.
```

The LP solves each integer program to optimality and rounds its dual lower
bound up. For `t2` selected vertices in L2 and `t3` in H, the disjoint
L2-shadow and outward H-boundary contribute at least
`max(0,5*t2-C(t2,2)-t3,h83(t3))`. This strengthens the A(9,4) rooted lift
without enumerating candidate sets.

## Degree-augmented lift at A(9,4) (`scripts/a94_degree_augmented.py`)

Applying the degree-augmented slice bound to A(9,4) (slices in A(8,3), rooted
bound `g83` with the outward H-boundary LP below, minimised over the largest slice's maximum
degree) raises the proved A(9,4) profile for R=9..26 to

`99 104 111 116 122 126 129 128 135 139 148 155 159 159 166 168 172 176`

(old `95 102 109 116 122 126 129 128 135 139 143 145 144 152 157 162 163 168`),
e.g. R=21: 144 -> 159 (fold model 163), R=25: 163 -> 172 (model 179),
R=26: 168 -> 176 (model 186). Each new value is at most the fold-model upper
bound; at R=9 both bounds equal 99, proving that small profile cell exactly.
Fed forward, the A(10,5) R=26 degree-augmented residue drops from
406 pairs / 81 partitions to 316 pairs / 60 partitions (the `(a,1^r)` shapes
with `a=20..25` among them are closed by `singleton_star_v2.py`). Remaining:
partitions with slices of size at least 2 and `(a,1^r)` with `a<=19`.
Soundness rests on the BFS constants of `check_layer_constants.py`, the
outward H-boundary LP, and the generic absorption argument.

Chained one more level (A(8,3) from A(7,2) slices; `check_layer_constants.py 7 2`
gives L2->L3 degree 0 or 1, so the shadow term is dropped there): proved A(8,3)
becomes `... 73 72 76 76 76 76 80 81 82 82` for R=17..26 (old `72 72 73 74 75 76 78
77 79 78`; fold model for R=17..21: `73 72 78 80 83`), matching the model through
R=18. With it A(9,4) is `... 135 141 148 156 160 160 166 168 174 176` and the
A(10,5) R=26 residue is 316 pairs / 60 partitions.

`singleton_star_v2.py --lift` feeds the lifted A(9,4) profile into the `(a,1^r)`
bound. Its absorption estimate maximises over the number `c` of singleton
slices attached at the maximum-degree projection; fixing `c=5` would miss the
potentially worse distinct-root case `c=1`. For `a=20..25`, the resulting
profile lower bounds are at least 298 (306, 304, 304, 303, 300, 298 for
`a=25,24,23,22,21,20`, respectively). For `a=19` it gives 291, and lower
values of `a` remain open. The case where an outside projection contains the
large slice's fixed symbol is bounded separately using only the recursive
profile, since that projection is not a vertex of `A(9,4)`.

The bound's accounting is as follows. Write `x=P-a`, and let `E` be the
maximum number of `Q`-neighbours of a singleton projection in the large slice
`Q`. The large-slice residual is at least `max(0,G-x)`, since the `x` extra
pool words absorb at most `x` points of `|∂Q|`. If the maximum-degree
projection is a valid vertex of `A(9,4)`, let `c` singleton slices use that
projection, where `1<=c<=min(5,r)`. At most four of the `E` neighbours use any
one of the five allowable singleton symbols. Thus at least
`max(0,E-4(5-c))` neighbours use one of the `c` active labels; each such
neighbour is absorbed by only `c-1` of those singleton slices. The group's
absorption from `Q` is at most

$$
cE-\max(0,E-4(5-c)).
$$

Each of the `x` extra words absorbs at most one point per singleton. A distinct
valid projection has degree into `Q` at most
`E_2=min(E,max(6,a-E+4))`: it shares at most four neighbours with the maximum
root, while an invalid projection containing `s_1` has degree at most six.
Consequently, for each feasible root case and `c`,

$$
|N(S)| \ge 6(a+x)-26 + \max(0,G-x)
 + \max\left(0,20r-cE+\max(0,E-4(5-c))-cx
 -(r-c)(\min(16,E_2)+x)\right).
$$

Minimising this valid lower bound over the root cases, `E`, `c`, and `x`
produces the values reported above. If the maximum root contains `s_1`, it is
outside the `A(9,4)` host and the rooted-layer estimate is omitted; the
recursive `G=L_{9,4}(a)` and the generic per-singleton cap are used instead.
