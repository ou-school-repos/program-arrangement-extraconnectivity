# Audit: the Engine C counterexample and the level-set replacement

Context: the `k = 3` zero-slack approach to `κ^(h)(A(m+3,3)) = (2h+3)m - h`,
sliced along one coordinate, where `Q_s ⊆ Ω = A(m+3,2)`, `c(x)` is the slice
multiplicity, `Π` the projection, `P = |Π|`, `R = |S|`.

## The counterexample is real

Take `m = 5`, so `Ω = A(8,2)`, `|Ω| = 56`, `|A(8,3)|/2 = 168`, target
`T(3,5,5) = 60`, and `t_0 = ceil((m+3)/2) = 4`. With `T = {(0,1),(0,2)} ⊆ Ω` and
`A = Ω \ (T ∪ ∂_Ω T)`, direct enumeration gives

```text
|T| = 2,  |∂_Ω T| = 17,  |A| = 37,  |∂_Ω A| = 17.
```

Thus `Φ_{8,2}(37) ≤ 17`, so `floor((m+1)/2) Φ(37) = 3·17 = 51 < 60`, while
`t_0 |A| = 148 ≤ 168`. The volume is feasible and the boundary bound is below
the target. This does not refute the theorem; it refutes the deduction
`Φ(core) small ⟹ |core| ≤ 4` used by Engine C (the vertex boundary of `A(n,2)`
dips again near the full set through complement closures).

## The level-set inequality

For `L_t = {x ∈ Ω : c(x) ≥ t}` (`1 ≤ t ≤ m+1`, `L_1 = Π`) and
`M(y) = max_{x ∈ N_Ω[y]} c(x)`:

```text
|∂_V S| ≥ sum_{t=2}^{m+1} Φ_{m+3,2}(|L_t|) + sum_{y in Π} (m+1 - M(y)),
(m+1)P - R = sum_{t=2}^{m+1} (P - |L_t|).
```

The second line is exact since `sum_t |L_t| = R`. The first line audits as
follows:

- `|∂_V S| = sum_{y in Π} (m+1-c(y)) + sum_s |B_s \ Π|`.
- For `y ∈ Π`, `m+1-c(y) = (m+1-M(y)) + #{t ≥ 2 : y ∈ ∂L_t}`: the count is
  `max(0, M(y) - max(c(y),1))`, and `M(y) ≥ c(y)`.
- For `y ∉ Π`, `#{t ≥ 2 : y ∈ ∂L_t} = max(0, M(y)-1)`. A neighbour `x` of `y`
  with `c(x) = M(y)` lies in `M(y)` slices; for each, `(s,y)` is a valid word
  except possibly `s = y_1` or `s = y_2`, and at most one of those can occur, so
  `B_s \ Π` supplies at least `M(y)-1` distinct vertices. These are disjoint
  from the `Π` term.
- Summing over all `y ∈ Ω` gives `sum_{t≥2} |∂L_t| ≥ sum_{t≥2} Φ(|L_t|)`.

Numerical check on the tight families (exact `Φ` by enumeration):

| Set                           | `Φ` at sizes `t≥2` | `sum (m+1-M)` | RHS | E = `∂_V S` |
| ----------------------------- | -----------------: | ------------: | --: | ----------: |
| 4-cycle in `A(5,3)`           |                  0 |             8 |   8 |          12 |
| 3-cube in `A(6,3)`            |                 12 |             8 |  20 |          24 |
| fiber clique, `h=2`, `A(6,3)` |                8+8 |             1 |  17 |          19 |

Caveat: the inequality has slack on the ties and alone does not reach the target
there (`20 < 24` on the 3-cube), so it has to be combined with the exact slice
bound, which is tight on them. The `bin/scan_coupled_slicing` scan at
`m = h ∈ {2,3,5}` up to size 8 finds no missed sets, but the counterexample lies
at volume 148 and is invisible to size-capped scans.

## Full-line case, `k = 3` (formalized)

`Claims.full_line_boundary` (`FullLineBoundary.lean`): if `S` has at most half of
`A(m+3,3)` and contains every word over one two-letter prefix, then
`|dS| >= 2m(m+1)`, the target at `h = m`. The proof uses the level-set bound and
`kappa(A(m+3,2)) = 2(m+1)`; one level set with its boundary covering everything
is handled by the projection bound `(m+1)P - R`.

The same argument for general `k >= 3` would need `kappa(A(n,k)) = k(n-k)`.
The repo only has `connected_of_faults_lt_slack` (fewer than `n-k` faults), so
the general case is not proved here. The statement is for the last coordinate;
the other coordinates follow by symmetry, which is not formalized.
