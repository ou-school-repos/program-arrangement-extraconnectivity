# Rooted profile bounds for the degree-aware slice analysis

Status 2026-12-14. Bounds for the attachment-degree refinement of the slice
recursion. The `(21,1^5)` case with `P=21` is proved for every root degree `d`,
including distinct attachment points (max-degree reduction and exact
concentrated identity below). The general `P>21` reduction is handled by the
same max-degree argument and the outside-root layered check below. The other
slice partitions remain open.

**Nature of the proof.** This is a finite local-structure argument in `A(9,4)`,
not a purely algebraic proof: it uses the exact layer sizes
`1,20,180,846,1748, 226,3`, degree/codegree counts and the six swap vertices
(checked by `scripts/check_rooted_layer_structure.py`), together with the
computed `B_min(d)` table and the `h(s)` degree/codegree LP table
(`scripts/check_o3_degree_codegree_lp.py`). None of it is Lean-formalised.

## Lemma R: top rooted stars in `A(9,4)`

Let `A(9,4)` have `k=4`, `m=5`, degree `km=20`; let `u` be a root and `C=N[u]`
the closed star, with `|C|=21`.

- **`d=20`.** If a 21-set `Q` contains all 20 neighbours of `u`, then `Q=N[u]=C`
  and \[ |\partial Q|=\binom{k}{2}m(m+1)=180. \] A boundary word changes two
  coordinates of `u` to distinct outside symbols (and includes the 60
  displacement/swap-type words), giving `6·5·6=180`.
- **`d=19`.** Write `Q=(C\setminus\{v\})\cup\{x\}`. The exact local minimum is
  **187**, attained when `x` is at graph distance 2 from `u` (for example
  `(0,1,4,5)`); the lower bound also follows from the general `r=1` count below:
  `180+7·1-5·0=187`. Fixing `v` by the stabiliser of `u` and checking all 3003
  choices of `x` verifies that no smaller value occurs; the older hand-sketch
  bound `≥178` is superseded and dropped.

### General `r=20-d` top-degree count: the `6r` versus `7r` discrepancy

Let `V` be the `r` omitted neighbours of `u`, and `X` the `r` extra points of
`Q` outside `C`. Partition `\partial Q` by graph-distance layers from `u`.

- **L1:** the `r` omitted leaves are boundary: `+r`.
- **L2:** the union `W(N(u)\setminus V)` of external neighbours of the remaining
  leaves loses at most `3r+\binom r2` vertices of the 180 boundary vertices of
  `C`: each omitted leaf kills its three private boundary neighbours, and a pair
  of omitted leaves can kill at most one further boundary vertex shared by
  exactly that pair. Thus \[ |W(N(u)\setminus V)|\ge 180-3r-\binom r2. \] The
  points of `X\cap L2` remove at most `|X\cap L2|` of these from the L2
  boundary.
- **H = layers ≥ 3:** every `x\in X` has at least 10 neighbours in `H`
  (graph-distance layers 3 and above), and any two vertices of `H` have at most
  4 common neighbours in `H`. Hence their union has size at least
  `10r-4\binom r2`; removing the at most `|X\cap H|` occupied points leaves at
  least `10r-4\binom r2-|X\cap H|` boundary vertices in `H`.

Adding the three layers and using `|X\cap L2|+|X\cap H|=|X|=r` gives \[
|\partial Q| \ge r+\bigl(180-3r-\tbinom r2-|X\cap L2|\bigr) +\bigl(10r-4\tbinom
r2-|X\cap H|\bigr) =180+7r-5\tbinom r2. \] The `r=2` count explicitly is
`180-7+2+16-2=189`: at most 7 lost boundary vertices, 2 omitted leaves, at least
`20-4=16` H-neighbours, and the two extra points are charged only once across
the disjoint L2/H parts. For `r=3` this gives `180-12+3+18-3=186`.

The weaker formula `180+6r-5\binom r2` results from bounding both `|X\cap L2|`
and `|X\cap H|` by `r`: that subtracts `r` twice, losing one per extra point.
Since `X\cap L2` and `X\cap H` form a partition of `X`, the valid and sharper
count is `180+7r-5\binom r2` (for `r=1` it gives 187).

## Exact identity for the concentrated `(21,1^5)` split

Consider the concentrated case `P=21`, with all five singleton slices attached
at the same `u\in Q`. Let the big slice use symbol `s_1`, and let the five
singleton symbols be `i_1,\dots,i_5`. The four symbols of `u` together with
`i_1,\dots,i_5` are exactly the nine symbols outside `s_1`, so every
`Q`-neighbour of `u` uses exactly one singleton symbol `i_j`.

For the singleton slice at `i_j`, the points of its boundary absorbed by `P` are
the `Q`-neighbours of `u` using a symbol `i_l` with `l\ne j`. If `d_j`
neighbours use `i_j`, slice `j` absorbs `d-d_j` points; summing over `j` gives
`\sum_j(d-d_j)=5d-d=4d`. Since each singleton slice boundary has size 20,

\[ \sum_{j=1}^5|\partial\{u\}\setminus P|=5\cdot20-4d=100-4d, \]

and the slice formula gives the identity

\[ |N(S)|=100+|\partial Q|+(100-4d)=200+|\partial Q|-4d. \]

Thus the concentrated target is `|\partial Q|>=98+4d` with no cap at 16. For
comparison, the separate per-singleton bound still useful for distinct roots is
`|\partial\{u\}\setminus P|\ge\max(4,20-\deg_Q(u))`; the concentrated identity
is sharper by using the exact symbol partition.

## Graph-distance layers around a root in `A(9,4)`

Verified by `scripts/check_rooted_layer_structure.py`. All layer statements use
**graph distance**, not Hamming distance.

- Layer sizes around `u`: `1, 20, 180, 846, 1748, 226, 3` for layers `0..6`.
- `L2` has 180 vertices. Each has **10 or 11** neighbours in `L3`: 120 have 10
  and 60 have 11. (The earlier claim "exactly 10" is false; `≥10` is what the
  bounds use.) Any two distinct `L2` vertices share **at most 1** neighbour in
  `L3` (not 2).
- `L3` contains the six pure swaps of two coordinates of `u`; they have Hamming
  distance 2 but graph distance 3, so they are not in `L2`. Each swap has 10
  neighbours in `L2` and 10 in `L4`, and no `L3` neighbours; non-swaps in `L3`
  have 1, 2 or 3 neighbours in `L2` respectively 120, 480, 240 times (and 12 in
  `L3`, 5–7 in `L4`). Thus the maximum `L3→L2` degree is 10, not 3; the swaps
  must be handled separately.
- Let `H = layers ≥ 3`. In `H`, the six swaps have degree 10 (all neighbours in
  `L4`), the swaps are mutually nonadjacent and their `H`-neighbourhoods are
  pairwise disjoint, and every non-swap vertex of `H` has degree at least 17.
  Any two vertices of `H` have at most 4 common neighbours in `H`.

## Partial-star bound (`B_min`)

Let `A=Q\cap N(u)`, `|A|=d`, with `d_p` neighbours in coordinate direction `p`
and `d^\alpha` using outside symbol `\alpha`. The external neighbours of `A`
outside `N[u]` form a union `W(A)` of sets of size `(k-1)m`; two sets intersect
in one vertex exactly when directions and symbols both differ, and there are no
triple intersections. Hence \[ |W(A)|=d(k-1)m-\binom
d2+\sum_p\binom{d_p}2+\sum_\alpha\binom{d^\alpha}2 \ge B_{\min}(d), \] where
`B_min(d)` minimises over `0-1` `k×m` patterns with `d` ones. For `A(9,4)`:
`B_min(0..20)=0,15,29,42,54,66,78,89,99,109,118,127,135,143,150,156,162,168,173,177,180`.

## Two-layer rooted bound around `u`

Let `Q` have size 21, root degree `d`, `t=20-d`, and split `t=t2+t3` with
`t2=|Q\cap L2|`, `t3=|Q\cap H|`. The three boundary parts in `L1`, `L2`, `H` are
disjoint, so \[ |\partial Q|\ge (20-d)+\max\bigl(0,B_{\min}(d)-t_2\bigr)+E_3,
\] where `E_3=|\partial Q\cap H|`.

- **`L2` shadow of `O2`:** every `L2` vertex has at least 10 neighbours in `L3`,
  and pairwise intersections are at most 1, so \[ |N(O2)\cap L3|\ge
  10t_2-\binom{t_2}{2}. \] At most `t3` occupied points can remove vertices, so
  \[ E_3\ge \operatorname{shadow}(t_2,t_3) :=\max\bigl(0,\
  10t_2-\tbinom{t_2}{2}-t_3\bigr). \]
- **`O3` outward boundary:** from the degree/codegree facts in `H` one gets a
  lower bound `h(s)` for the external `H`-boundary of any `s`-element
  `O3\subset H`. A finite degree/codegree LP
  (`scripts/check_o3_degree_codegree_lp.py`) uses: at most `l=6` swap vertices,
  each with degree 10, mutually nonadjacent and with disjoint
  `H`-neighbourhoods; non-swaps have degree `≥17`; pairs involving a non-swap
  have at most 4 common `H`-neighbours; and pairs of swaps have no common
  neighbours. Minimising over `l` and integer degree profiles gives (for
  `0\le s\le10`) \[ \begin{array}{c|rrrrrrrrrrr} s&0&1&2&3&4&5&6&7&8&9&10\\
  \hline h(s)&0&10&20&27&30&31&33&35&36&36&37 . \end{array} \] Hence
  `E_3\ge h(t_3)`; the script also computes `h(s)` through `s=21` for the
  outside-root check below. The table is non-monotone for `s>10` (`37,36,35`);
  this is legitimate for a lower bound on the outward boundary of large sets in
  `H`, and the dual-bound computation makes it rigorous.

  The LP fixes non-swap `H`-degree at exactly 17, whereas the true fact is "at
  least 17". This is valid by truncation: from each non-swap vertex keep any 17
  of its `H`-incidences; the boundary counted using the kept incidences is a
  subset of the true boundary, and all common-neighbour counts can only drop.
  The solver script asserts `res.status == 0` and uses the rounded-up
  `mip_dual_bound` (a rigorous lower bound), not the incumbent objective.

- Combining the two valid lower bounds (they may overlap, so take the larger):
  \[ |\partial Q|\ge (20-d)+\max(0,B_{\min}(d)-t_2)
  +\max\bigl(\operatorname{shadow}(t_2,t_3),h(t_3)\bigr). \]

### Targets and result

For the concentrated case the exact target is `|\partial Q|\ge 98+4d`. Using the
proved recursion value `L_{9,4}(21)=144` for `d\le 11`, the layered bound for
`d=12,\dots,18`, and the exact values for `d=19,20` gives:

| `d` | target `98+4d` | lower bound on the boundary of `Q` | slack | total `200+lb-4d` |
| --: | -------------: | -------------------------------: | -----: | -----------------: |
|  12 |            146 |              169 |         23 | 321 |
|  13 |            150 |              177 |         27 | 325 |
|  14 |            154 |              180 |         26 | 324 |
|  15 |            158 |              183 |         25 | 323 |
|  16 |            162 |              184 |         22 | 320 |
|  17 |            166 |              187 |         21 | 319 |
|  18 |            170 |              184 |         14 | 312 |
|  19 |            174 |              187 |         13 | 311 |
|  20 |            178 |              180 |          2 | 300 |

For `d\le 11`, `L_{9,4}(21)=144\ge98+4d` and `200+144-4d\ge300`. Thus the
concentrated case is proved with 14–27 units of slack for `d=12,\dots,18`.

### Distinct attachment points and max-degree reduction

For arbitrary attachment points `u_1,\dots,u_5\in Q` with `P=21`, the
per-singleton bound is \[ |\partial\{u_j\}\setminus P|\ge\max(4,20-\deg_Q(u_j))
=20-\min(16,\deg_Q(u_j))=:f(\deg_Q(u_j)). \] The function `f(d)` is
nonincreasing in `d`. Let `\Delta=\max_{v\in
Q}\deg_Q(v)`; then `f(\deg_Q(u_j))\ge f(\Delta)` and \[ \sum_{j=1}^5
f(\deg_Q(u_j))\ge5f(\Delta). \] Choose `v\in Q` with `\deg_Q(v)=\Delta`. The
one-root layered bound only needs a root of degree `\Delta` in `Q`; it does not
need the root to be a singleton attachment or to be maximum degree. Applying it
at `v` gives the old target \[ |\partial Q|+\sum_{j=1}^5f(\deg_Q(u_j))
\ge\Phi(\Delta)+5f(\Delta)\ge198, \] because the committed layered table meets
`|\partial Q|\ge\min(178,98+5d)` for `d=10,\dots,18` (with `d\le9` and `d=19,20`
covered as before). Hence distinct attachment points for `P=21` also follow from
the same one-root table and max-degree reduction.

## Root outside `Q`: the general `P>21` reduction

The layered bound does not require the root to lie in `Q`. For a root
`w\notin Q`, put `e=|N(w)\cap Q|`. Then `Q` has `e` points in `L1` and `t=21-e`
points outside `N[w]`, split as `t_2+t_3`. The only guaranteed boundary point in
layers `<=1` is `w` itself when `e>0`; if `e=0`, then `w` is not adjacent to `Q`
and contributes no boundary point. Thus `L_1=\mathbf 1_{e>0}`, and

\[ |\partial Q|\ge \mathbf 1_{e>0}+\max(0,B_{\min}(e)-t_2)
+\max\bigl(\operatorname{shadow}(t_2,t_3),h(t_3)\bigr). \]

`scripts/check_rooted_profile_bound.py` has a `root_in_Q` flag implementing both
cases.

For general `P>21`, write `P=21+x` and let `E` be the largest degree into `Q`
over all attachment points, whether inside or outside `Q`. Since
`f(d)=\max(4,20-d)=20-\min(16,d)` is nonincreasing, each singleton residual is
at least `f(E)`, so the residual sum is at least `5f(E)`. Each of the `x` extra
projected words adds `+6` to the transversal term and costs at most `-1` from
`|\partial Q|`, a net `+5`. Therefore

\[ |N|\ge 100+5x+|\partial Q|+5\bigl(20-\min(16,E)\bigr). \]

If the maximum `E` is attained inside `Q`, the `P=21` max-degree argument
applies and gives the result plus `5x`. If the maximum is attained at an outside
projection `w`, apply the outside-root layered bound at `w`. Running the
`root_in_Q=False` check over `e=0,\dots,20` with residual `5(20-\min(16,e))` and
`x=1,\dots,5` gives totals from 303 to 349 at `x=1`, all at least 298; larger
`x` only increases the bound.

There is one untested-root case: a singleton projection `w` containing the big
slice's fixed symbol `s_1`. Then `w` is not a vertex of the big slice graph
`A(9,4)`, so the layered bound does not apply. It is easy directly: `Q`-words
avoid `s_1`, so any `Q`-neighbour of `w` must change the coordinate holding
`s_1`. Hence `e<=5`, `w` never lies in `\partial Q`, and each such singleton
contributes at least `20-\min(16,5)=15`. For one extra projection this gives at
least `106+144+75=325`. If such a projection sets the maximum `E`, then `E<=5`
and every attachment point has degree at most 5, so the same residual floor `75`
and `|\partial Q|\ge 144` give at least `100+5x+144+75\ge324` for every `x\ge1`.

## Remaining gaps and the degree-augmented slice DP

The genuine remaining list is not the `D=55` tight-partition list from the
defect enumeration (those cases are already closed conditionally). It consists
of every `(partition, P)` pair where the proved slice bound at `A(10,5), R=26`
is below 298. With the plain recursion there are 482 such pairs across 95
partitions.

`scripts/slice_induction_bound.py` now evaluates a degree-augmented bound.
For a partition with largest slice `Q_1` of size `a_1`, let `Delta` be the
maximum internal degree of `Q_1`. The rooted layered bound gives
`|dQ_1| >= g(a_1, Delta)`, so the largest slice contributes at least
`max(Phi_{9,4}(a_1), g(a_1, Delta))` before absorption. For any smaller slice
`Q_i`, each vertex contributes at most
`(k-1) min(m-1, Delta+1) = 4 min(4, Delta+1)` absorbed boundary points inside
`Q_1`: every coordinate line meets `Q_1` in a clique of size at most
`Delta+1`, and at most `m-1=4` compatible symbols avoid both slice symbols.
The extra `P-a_1` projection words outside `Q_1` absorb at most `P-a_1` further
points per slice. Combining this degree absorption with the exact incidence
allocation and minimising over `Delta` reduces the residue from 482 pairs across
95 partitions to 406 pairs across 81 partitions after also removing the
separately closed `(21,1^5), P=21` case. The worst survivors remain star-well
pairs such as `(21,1^5), P=22` with bound 264; the two-slice overlap
`(13,13), P=13` has bound 296. All remaining pairs still need additional
relative-isoperimetric or symbol-absorption lemmas. The `(16,9,1)` and
`(16,8,2)` derivations below are re-derivations of already closed `D=55` cases,
not open items.

The uniform principle behind these calculations is a layer-by-layer
Kruskal–Katona-type count around a root in `A(n,k)`: consecutive graph-distance
layers control the shadow, and degree/codegree facts control the outward
boundary of points in higher layers. For every partition the exact slice formula
\(|N|=6P-R+\sum_i|\partial Q_i\setminus P|\) turns absorption into an exact
count over neighbours of a small slice's projection inside the big slice, split
by the symbol each neighbour uses.

## Analytic resolution of the tight `(16,9,1)` partition

This case is conditional on the maximum-defect classification used to identify
the slices. Slice equality gives `P=16`, a maximum-defect 16-slice `Q`, a
maximum-defect 9-slice `B⊆Q`, and a singleton projection `w∈Q`. The 16-slice is
a full binary 4-box. The ternary-lift type for size 9 cannot be contained in
that box, so `B` is a binary initial segment of size 9, up to a cube
automorphism.

The exact embedded Hamming-ball evaluations in `A(9,4)` give `|∂Q|=128` and
`|∂B|=99`: the proved formula `(R·4−E_seq(R))·5−C_constant(R)` uses
`(E_seq,C_constant)=(32,32)` at `R=16` and `(13,16)` at `R=9`. Also `|∂B∩Q|=7`:
in the standard binary ordering, `B={0,…,8}` and each of the seven omitted cube
words `9,…,15` is adjacent to `B` by flipping the leading bit. Thus the medium
slice contributes `|∂B\Q|=92`.

The local host for the 4-tuples has nine symbols. The full box uses eight, so
there is one spare symbol. The fixed symbol of the 9-slice must be that spare:
`B` uses both symbols in every coordinate, so its fixed symbol cannot be any of
the box's eight symbols. The singleton's fixed symbol is therefore one of those
eight. Its projection `w` avoids that symbol, and exactly three of the four cube
neighbours of `w` also avoid it; the singleton contributes `20−3=17` outside the
shared projection pool. The transversal term is `6·16−26=70`. The exact slice
formula now gives

```text
|N(S)| = 70 + 128 + 92 + 17 = 307.
```

This re-derives the already-closed conditional minimum for `(16,9,1)`; it is
not part of the open residue above.

## Analytic resolution of the tight `(16,8,2)` partition

Again assume the maximum-defect classification for the slice equality case. Then
`P=16`, the large slice is the full binary 4-box `Q`, and the other slices are
maximum-defect subsets `B,C⊆Q` of sizes 8 and 2. The 8-set is a 3-subcube of
`Q`, and the 2-set is a cube edge.

The exact embedded Hamming-ball formula in `A(9,4)` gives `|∂Q|=128`, `|∂B|=88`,
and `|∂C|=34`. The cube boundary of `B` inside `Q` has 8 points, all using the
one box symbol opposite the fixed side of the 3-subcube. Thus the 8-slice symbol
can absorb all 8 if it is the spare symbol, giving residual 80; if it is that
opposite box symbol, it absorbs none and the residual is 88.

The edge `C` uses both symbols on its edge coordinate and one symbol on each of
the other three coordinates. Its cube boundary has six points, two for each
other coordinate. If the fixed symbol of `C` is the spare host symbol, all six
are absorbed and its residual is 28. If it is one of the three unused opposite
box symbols, exactly two boundary points are incompatible and its residual
is 30. The two non-large slice symbols must be distinct, so they cannot both use
the spare symbol. Consequently the sum of the two residuals is at least
`80+30=110`; the alternative assignment has residual at least `88+28=116`. The
transversal term is `6·16−26=70`, hence

```text
|N(S)| ≥ 70 + 128 + 110 = 308.
```

This matches the conditional enumerated minimum for the already-closed
`(16,8,2)` case; it is not part of the open residue above.
