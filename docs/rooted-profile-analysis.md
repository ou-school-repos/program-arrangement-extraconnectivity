# Rooted profile bounds for the degree-aware slice analysis

Status 2026-12-14. Bounds for the attachment-degree refinement of the slice
recursion. The `(21,1^5)` case with `P=21` is proved for every root degree `d`,
including distinct attachment points (by the max-degree reduction below). The
`P>21` case and the other slice partitions remain open.

**Nature of the proof.** This is a finite local-structure argument in `A(9,4)`,
not a purely algebraic proof: it uses the exact layer sizes `1,20,180,846,1748,
226,3`, degree/codegree counts and the six swap vertices (checked by
`scripts/check_rooted_layer_structure.py`), together with the computed
`B_min(d)` table and the `h(s)` degree/codegree LP table
(`scripts/check_o3_degree_codegree_lp.py`). None of it is Lean-formalised.

## Lemma R: top rooted stars in `A(9,4)`

Let `A(9,4)` have `k=4`, `m=5`, degree `km=20`; let `u` be a root and `C=N[u]`
the closed star, with `|C|=21`.

- **`d=20`.** If a 21-set `Q` contains all 20 neighbours of `u`, then `Q=N[u]=C`
  and
  \[
  |\partial Q|=\binom{k}{2}m(m+1)=180.
  \]
  A boundary word changes two coordinates of `u` to distinct outside symbols
  (and includes the 60 displacement/swap-type words), giving `6·5·6=180`.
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
  exactly that pair. Thus
  \[
  |W(N(u)\setminus V)|\ge 180-3r-\binom r2.
  \]
  The points of `X\cap L2` remove at most `|X\cap L2|` of these from the L2
  boundary.
- **H = layers ≥ 3:** every `x\in X` has at least 10 neighbours in `H`
  (graph-distance layers 3 and above), and any two vertices of `H` have at
  most 4 common neighbours in `H`. Hence their union has size at least
  `10r-4\binom r2`; removing the at most `|X\cap H|` occupied points leaves at
  least `10r-4\binom r2-|X\cap H|` boundary vertices in `H`.

Adding the three layers and using `|X\cap L2|+|X\cap H|=|X|=r` gives
\[
|\partial Q|
\ge r+\bigl(180-3r-\tbinom r2-|X\cap L2|\bigr)
   +\bigl(10r-4\tbinom r2-|X\cap H|\bigr)
=180+7r-5\tbinom r2.
\]
The `r=2` count explicitly is `180-7+2+16-2=189`: at most 7 lost boundary
vertices, 2 omitted leaves, at least `20-4=16` H-neighbours, and the two extra
points are charged only once across the disjoint L2/H parts. For `r=3` this
gives `180-12+3+18-3=186`.

The weaker formula `180+6r-5\binom r2` results from bounding both
`|X\cap L2|` and `|X\cap H|` by `r`: that subtracts `r` twice, losing one per
extra point. Since `X\cap L2` and `X\cap H` form a partition of `X`, the valid
and sharper count is `180+7r-5\binom r2` (for `r=1` it gives 187).

## Correct arithmetic for the concentrated `(21,1^5)` split

For `P=21`, `R=26`, `m=5`, the transversal term is `(m+1)P-R=6·21-26=100`.
Each of the five singleton slices attached at `u\in Q` contributes at least
`20-\min(16,\deg_Q(u))`. Thus
\[
|N| = 100 + |\partial Q| + 5\bigl(20-\min(16,\deg_Q(u))\bigr).
\]
The earlier shortcut `180+5·4=300` omitted the transversal 100; the full
groups are `100` (transversal) `+180` (or rooted boundary) `+20` (singleton
residuals), giving 300 in the degree-20 case.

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
  have 1, 2 or 3 neighbours in `L2` respectively 120, 480, 240 times (and 12
  in `L3`, 5–7 in `L4`). Thus the maximum `L3→L2` degree is 10, not 3; the
  swaps must be handled separately.
- Let `H = layers ≥ 3`. In `H`, the six swaps have degree 10 (all neighbours in
  `L4`), the swaps are mutually nonadjacent and their `H`-neighbourhoods are
  pairwise disjoint, and every non-swap vertex of `H` has degree at least 17.
  Any two vertices of `H` have at most 4 common neighbours in `H`.

## Partial-star bound (`B_min`)

Let `A=Q\cap N(u)`, `|A|=d`, with `d_p` neighbours in coordinate direction `p`
and `d^\alpha` using outside symbol `\alpha`. The external neighbours of `A`
outside `N[u]` form a union `W(A)` of sets of size `(k-1)m`; two sets intersect
in one vertex exactly when directions and symbols both differ, and there are no
triple intersections. Hence
\[
|W(A)|=d(k-1)m-\binom d2+\sum_p\binom{d_p}2+\sum_\alpha\binom{d^\alpha}2
\ge B_{\min}(d),
\]
where `B_min(d)` minimises over `0-1` `k×m` patterns with `d` ones. For
`A(9,4)`:
`B_min(0..20)=0,15,29,42,54,66,78,89,99,109,118,127,135,143,150,156,162,168,173,177,180`.

## Two-layer rooted bound around `u`

Let `Q` have size 21, root degree `d`, `t=20-d`, and split
`t=t2+t3` with `t2=|Q\cap L2|`, `t3=|Q\cap H|`. The three boundary parts in
`L1`, `L2`, `H` are disjoint, so
\[
|\partial Q|\ge (20-d)+\max\bigl(0,B_{\min}(d)-t_2\bigr)+E_3,
\]
where `E_3=|\partial Q\cap H|`.

- **`L2` shadow of `O2`:** every `L2` vertex has at least 10 neighbours in `L3`,
  and pairwise intersections are at most 1, so
  \[
  |N(O2)\cap L3|\ge 10t_2-\binom{t_2}{2}.
  \]
  At most `t3` occupied points can remove vertices, so
  \[
  E_3\ge \operatorname{shadow}(t_2,t_3)
     :=\max\bigl(0,\ 10t_2-\tbinom{t_2}{2}-t_3\bigr).
  \]
- **`O3` outward boundary:** from the degree/codegree facts in `H` one gets a
  lower bound `h(s)` for the external `H`-boundary of any `s`-element
  `O3\subset H`, `s\le 10`. A finite degree/codegree LP
  (`scripts/check_o3_degree_codegree_lp.py`) uses: at most `l=6` swap vertices,
  each with degree 10, mutually nonadjacent and with disjoint
  `H`-neighbourhoods; non-swaps have degree `≥17`; pairs involving a non-swap
  have at most 4 common `H`-neighbours; and pairs of swaps have no common
  neighbours. Minimising over `l` and integer degree profiles gives
  \[
  \begin{array}{c|rrrrrrrrrrr}
  s&0&1&2&3&4&5&6&7&8&9&10\\ \hline
  h(s)&0&10&20&27&30&31&33&35&36&36&37 .
  \end{array}
  \]
  Hence `E_3\ge h(t_3)`.
- Combining the two valid lower bounds (they may overlap, so take the larger):
  \[
  |\partial Q|\ge (20-d)+\max(0,B_{\min}(d)-t_2)
     +\max\bigl(\operatorname{shadow}(t_2,t_3),h(t_3)\bigr).
  \]

### Targets and result

For the `(21,1^5)` split with `P=21`, the target is
\[
|\partial Q|\ge 198-5\bigl(20-\min(16,d)\bigr)=\min(178,98+5d).
\]
For `d=10,\dots,18` these targets are
`148,153,158,163,168,173,178,178,178`.

Evaluating the bound in `scripts/check_rooted_profile_bound.py` and minimising
over all splits `t2+t3=20-d` gives:

| `d` | target | layered `|\partial Q|` lower bound | worst `(t2,t3)` | total `100+lb+singletons` |
|---:|---:|---:|---:|---:|
| 10 | 148 | 157 | (4,6) | 307 |
| 11 | 153 | 163 | (4,5) | 308 |
| 12 | 158 | 169 | (4,4) | 309 |
| 13 | 163 | 177 | (3,4) | 312 |
| 14 | 168 | 180 | (3,3) | 310 |
| 15 | 173 | 183 | (3,2) | 308 |
| 16 | 178 | 184 | (2,2) | 304 |
| 17 | 178 | 187 | (2,1) | 307 |
| 18 | 178 | 184 | (1,1) | 304 |

For `d\le 9`, `\min(16,d)=d` and the proved slice-recursion value
`L_{9,4}(21)=144` gives `100+144+5(20-d)\ge 299`. For `d=19,20`, the exact
values 187 and 180 give 307 and 300. Therefore the one-root `(21,1^5)` case
with `P=21` has total at least 298 for every root degree `d`.

### Max-degree reduction: distinct attachment points for `P=21`

For `P=21`, all five singleton slices project into `Q`. Let
`u_1,\dots,u_5\in Q` be their attachment points and let `\Delta=\max_{v\in Q}
\deg_Q(v)`. The singleton residual
\[
f(d)=20-\min(16,d)
\]
is nonincreasing in `d`, so `f(\deg_Q(u_j))\ge f(\Delta)` for every `j`, and
\[
\sum_{j=1}^5 f(\deg_Q(u_j))\ge 5f(\Delta).
\]
Choose a vertex `v\in Q` with `\deg_Q(v)=\Delta`. The one-root bound above only
assumes that the chosen root has degree `d` in `Q`; it does not assume that the
root is the maximum-degree vertex. Applying it at `v` gives
\[
|\partial Q|\ge \Phi(\Delta),
\]
where `\Phi(d)` is the one-root layered lower bound at degree `d`. Hence
\[
|\partial Q|+\sum_{j=1}^5 f(\deg_Q(u_j))
\ge \Phi(\Delta)+5f(\Delta)\ge 198
\]
because the one-root table proves `\Phi(d)+5f(d)\ge 198` for every `d`. Thus
the multi-root inequality for `P=21` follows from the one-root bounds and
max-degree reduction; distinct attachment points are not a separate gap.

## Remaining gaps

- **`P>21`:** singletons may project outside the large slice's projection.
  This is **not** automatically easier: a singleton at a new projection
  `w\notin Q` costs `m+1=6` in the transversal term and removes `w` from
  `\partial Q` (`-1`), but it can still absorb up to `\min(16,\deg_Q(w))` from
  the pool, the same cap as before. The net is only about `+5` if no new
  structure appears; if `w` is adjacent to many vertices of `Q`, then `Q` is
  forced to be star-like, a case that needs its own check.
- **Other slice partitions:** the slice DP's next minimisers include
  `(16,9,1)`, `(16,8,2)`, `(13,12,1)`, `(12,12,2)`, `(10,8,8)`, `(9,9,8)`
  and `(8,8,8,2)`. They all live in `A(9,4)`, so the same local facts carry
  over. The immediate next case is `(16,9,1)`; a uniform rooted layer
  inequality covering all partitions would avoid extending this case by case.

The uniform principle behind these calculations is a layer-by-layer
Kruskal–Katona-type count around a root in `A(n,k)`: consecutive graph-distance
layers control the shadow, and degree/codegree facts control the outward
boundary of points in higher layers.
