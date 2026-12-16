# Paper 2 frontier probes (2026-12-16)

Status: computational probes and partial Lean progress only. These are not
proofs of the three open frontier claims.

## 1. Uniform-in-`K` slope conjecture

Conjecture under test: `2 X(W) <= C (R log2(R+1) + Delta^2)`, with `C`
independent of `K`, where `Delta = U(W) - sigma_K(R)`.

A local-search probe over `K in {3,4,6,8,12,16,20}`, `R in {8,16,32,64}` found
no violation and observed ratios `2X/(R log2(R+1)+Delta^2) <= 0.72` and
`X/(R Delta) <= 0.50` on short runs. This supports the conjecture but does not
prove it. The remaining uniform-in-`K` gap is still open. A later
`slice_step_search` probe (see
`docs/2026-12-16-coordinate-averaged-slice-probe.md`) also refutes the
coordinate-summed ratio as a bounded-constant route: at single stars `R=K+1`,
`AVG_CL` rises from `10/7` at `K=16` to `31/19` at `K=32`, and `AVG_E=K-1`.
Since a single star is coordinate-symmetric, `STEP_* = AVG_*` there; the same
witnesses refute `STEP_LG <= 2`, `STEP_BL <= 2`, and `STEP_CL <= 4/3`. The
`C = 2` CL one-slice candidate remains unrefuted but unproved.

## 2. Arbitrary-width semi-cube plateaus

The Lean collision half is now proved as
`Arrangement.cross_collisions_erase_poolBox_le`: erasing any `T` from a full
pool box leaves at most `|T| (K - 1)` cross-collisions.

The remaining equality-case probe for Lev-Rudnev Theorem 2.4 checks slices just
below a closed semi-cube `M = (s+1)^i s^(K-i)`. For `K = 3,4` up to `M = 250`
and `K = 5` up to `M = 600`, no exceptions were found (111 and 261 equality
cases respectively). For `K = 2` the coordinate-slice list form has many
alternative equality lists, so a `K >= 3` formulation is required. This supports
semi-cube rigidity and arbitrary-width plateaus, but equality classification and
the resulting `kappa_g` plateau theorem remain unformalized.

## 3. `A(10,5)` lower bound and the unconditional slice cascade

The three-level heavy/light cascade `A(9,4) -> A(8,3) -> A(7,2)` is now
formalized in `proofs/Arrangement/SliceCascade.lean` (Research library). With
heavy-slice thresholds `107 -> 36 -> 14`, the proved chain gives:

- `a72_cascade_data`: for `|F| <= 13` in `A(7,2)`, the component complement has
  size at most `1` and `10 |R| <= |F|`;
- `a83_cascade_data`: for `|F| <= 35` in `A(8,3)`, the complement has size at
  most `3` and `32 |R| <= 3 |F|`;
- `a94_cascade_data`: for `|F| <= 106` in `A(9,4)`, the complement has size at
  most `21` and `10 |R| <= |F|`;
- `a105_cascade_remainder_cap`: for every `F` in `A(10,5)` with `|F| <= 297`,
  there is a component with at most `60` vertices outside it.

Consequently `kappa25_A105_ge_298_of_profile_window` reduces
`kappa_25(A(10,5)) >= 298` to the finite window `26 <= r <= 60`: if every
profile value `Phi_{10,5}(r)` is at least `298` on that window, then every
25-extra cut has size at least `298`. Feeding `Phi_{9,4}(q) >= 107` for
`22 <= q <= 1512` (`A94ProfileCascade.lean`) into the exact plain-recursion
audit closes the arithmetic states for `52 <= r <= 60`. Assuming in addition the
still-unproved target `Phi_{9,4}(q) >= 170` on `27 <= q <= 60`, the audit closes
`33 <= r <= 60` with minimum bound `299` at `r=33`; the remaining sub-`298`
plain states are confined to `27 <= r <= 32` (`584` states, all with slices at
most `26`), alongside the `R=26` residual (`461` states). These are finite
arithmetic checks, not yet encoded as Lean profile certificates; no lower bound
`298` is proved yet.
