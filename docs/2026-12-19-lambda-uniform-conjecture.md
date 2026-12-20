# A uniform conjecture for extra edge connectivity beyond the fiber clique

**Status (2026-12-19): conjecture, supported by finite scans.** Not proved.

For `k ≥ 3`, `m ≥ 1` and `m+1 ≤ h < (m+1)(m+2)/2`,

    λ_h(A(k+m,k)) = λ_h(A(m+2,2)) + (k−2)·m·(h+1).

Equivalently, small optimal sets live in one copy of `A(m+2,2)` obtained by
fixing `k−2` positions, where the profile is proved (Paper 3).

It agrees with the proved values: `h = m+1` gives `T(k,m)`, and the same
expression at `h ≤ m` gives the zero-slack value. At `h = m+2`, `m ≥ 2`, it is
the `T(k,m)+km−4` of `2026-12-19-lambda-mplus2-research.md`. That note's `m = 1`
value `4k−6` at `h = 3` lies outside the range above.

## Scans

`scripts/scan_extra_profile.cpp` minimizes over sets whose components have at
least `h+1` vertices, up to a total size limit. It does not check that the
complement is a valid side, and says nothing about larger sets.

| Graph                  | size limit | `h` checked | mismatches |
| ---------------------- | ---------: | ----------- | ---------: |
| A(4,3), A(5,4), A(6,5) | 12, 12, 11 | 2           |          0 |
| A(5,3)                 |         12 | 3–5         |          0 |
| A(6,4)                 |          9 | 3–5         |          0 |
| A(6,3)                 |         10 | 4–9         |          0 |
| A(7,4)                 |          8 | 4–7         |          0 |
| A(7,3)                 |          9 | 5–8         |          0 |

## Proof route

- Upper bound: the `A(m+2,2)` optimal set has `m` outside neighbors per vertex
  for each of the `k−2` fixed positions. Complement validity is still to check.
- Lower bound, large sets: the Laplacian gap `m`.
- Lower bound, the rest: the heavy/middle/light slice induction of the `h = m+1`
  proof with target `λ_h(A(m+2,2)) + (k−2)m(h+1)`; middle slices close exactly,
  since the target grows by `m(h+1)` per step. The heavy/light inequalities have
  not been rechecked for this target.
