# Coupled slicing at `k = 3`: do the slice bounds reach `m = h`?

**Status (2026-12-19): small scans only; not a proof.**

Target: `κ^(h)(A(m+3,3)) ≥ T = (2h+3)m − h` for `2 ≤ h ≤ m`. Slice along one
coordinate: `Q_s ⊆ A(m+2,2)`, `Π` their union, `P = |Π|`, `R = |S|`. From
`|∂S| = (m+1)P − R + Σ_s |B_s \ Π|`,

    |∂S| ≥ (m+1)P − R + Σ_s max(0, Φ(|Q_s|) − P + |Q_s|),

with `Φ(q)` the minimum vertex boundary of `q` words in `A(m+2,2)`. The bound
may be taken in the best of the three coordinates. It uses only `R`, `P` and
the slice sizes.

`src/scan_coupled_slicing.cpp` (`bin/scan_coupled_slicing m h limit`) checks
it on every connected non-clique set of minimum degree `≥ h` with at most
`limit` words.

| `m h limit` | sets | sets with bound `< T` |
|---|---:|---:|
| 2 2 8 | 6310 | 0 |
| 3 2 7 | 20193 | 0 |
| 3 3 8 | 291 | 0 |
| 4 2 6 | 10956 | 0 |
| 4 3 7 | 744 | 0 |
| 4 4 8 | 24 | 0 |

So on these sets the high-multiplicity core bound is never needed. The script
also prints it, and the version with the true `|B_s|`.

**Not covered:** sets larger than `limit`, `m ≥ 5`, and `k ≥ 4`. The open step
is to prove the displayed bound is `≥ T` for all such `S` with `2|S| ≤ |V|`;
cliques are handled separately.
