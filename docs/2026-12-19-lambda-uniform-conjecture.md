# A uniform conjecture for edge boundaries beyond the fiber clique

**Status (2026-12-19): conjecture, supported by finite scans.** Not proved.

Write `Θ_{n,k}(R)` for the minimum edge boundary over `R` vertices of `A(n,k)`.
For `k ≥ 3`, `m ≥ 1` and `R < (m+1)(m+2)`,

    Θ_{k+m,k}(R) = Θ_{m+2,2}(R) + (k−2)·m·R,

that is, small optimal sets live in one copy of `A(m+2,2)` obtained by fixing
`k−2` positions. The right side is explicit (`thm:a2-profile`). If larger sets
never do better, then for `h` below that range

    λ_h(A(k+m,k)) = min over R ≥ h+1 of the right side.

**Correction.** An earlier version added `(k−2)m(h+1)` to `λ_h(A(m+2,2))`. That
is false in general: the `A(m+2,2)` minimum need not sit at `R = h+1`. First
failure `m = 4`, `h = 11..13`, where `Θ_{6,2}(12) = 38` but `Θ_{6,2}(15) = 36`.
`--minima` in the script lists these cases.

It agrees with the proved `h = m+1` value `T(k,m)` and the zero-slack values,
with the `h = m+2` candidate of `2026-12-19-lambda-mplus2-research.md`, and with
that note's `4k−6` at `m = 1`, `R = 4`.

## Scans

`src/scan_extra_profile.cpp` compares both sides size by size.

| Graph                  | sizes `R` checked | mismatches |
| ---------------------- | ----------------- | ---------: |
| A(4,3), A(5,4), A(6,5) | 1–5               |          0 |
| A(5,3)                 | 1–11              |          0 |
| A(6,3), A(7,3)         | 1–9               |          0 |
| A(6,4)                 | 1–8               |          0 |
| A(7,4)                 | 1–7               |          0 |

No scan reaches `m = 4` at the sizes where the two forms differ.

## Open steps

- Upper bound: each vertex of the embedded set has `m` outside neighbors per
  fixed position. Complement validity is still to check.
- Lower bound: extend the heavy/middle/light slice induction of the `h = m+1`
  proof to the per-size statement. The heavy/light inequalities have not been
  rechecked for it.
- Sizes beyond the range must not give a smaller boundary.
