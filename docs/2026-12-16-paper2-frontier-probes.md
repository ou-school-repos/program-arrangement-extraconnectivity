# Paper 2 frontier probes (2026-12-16)

Status: computational probes and partial Lean progress only. These are not
proofs of the three open frontier claims.

## 1. Uniform-in-`K` slope conjecture

Conjecture under test:
`2 X(W) <= C (R log2(R+1) + Delta^2)`, with `C` independent of `K`, where
`Delta = U(W) - sigma_K(R)`.

A local-search probe over `K in {3,4,6,8,12,16,20}`, `R in {8,16,32,64}` found
no violation and observed ratios `2X/(R log2(R+1)+Delta^2) <= 0.72` and
`X/(R Delta) <= 0.50` on short runs. This supports the conjecture but does not
prove it. The remaining uniform-in-`K` gap is still open.

## 2. Arbitrary-width semi-cube plateaus

The Lean collision half is now proved as
`Arrangement.cross_collisions_erase_poolBox_le`: erasing any `T` from a full
pool box leaves at most `|T| (K - 1)` cross-collisions.

The remaining equality-case probe for Lev-Rudnev Theorem 2.4 checks slices
just below a closed semi-cube `M = (s+1)^i s^(K-i)`. For `K = 3,4` up to
`M = 250` and `K = 5` up to `M = 600`, no exceptions were found (111 and 261
equality cases respectively). For `K = 2` the coordinate-slice list form has
many alternative equality lists, so a `K >= 3` formulation is required. This
supports semi-cube rigidity and arbitrary-width plateaus, but equality
classification and the resulting `kappa_g` plateau theorem remain unformalized.

## 3. `A(10,5)` lower bound

No new lower bound closed here. The status remains:
`Phi_{10,5}(26) >= 298` and `kappa_25(A(10,5)) = 298` are open; the Lean side
proves the matching upper bound `kappa_25 <= 298`. The residual slice/wedge and
fiber-cascade obligations remain the blockers documented in
`docs/capstone-proof.md` and `docs/two-slice-relative-boundary.md`.
