# Plan: unconditional all-K attainment of the slice recursion (Paper 2)

Decision (user, 2026-12-16): formalize Lev-Rudnev Theorem 2.4 unconditionally.
No named-`Prop` shortcut. K = 4 and K > 4 attainment, the ternary band and the
sub-quadratic slope are all Paper 2 material, not future work.

## Reduction (proved in Lean)

`defect_le_Fk : defect S <= Fk K |S|`. `attain_succ` stacks a nested level-K
family into level K+1. The reduction was `Fk K R = cube K R` for all K, R, where
`cube K R = K*R - sigma_K(R)` and sigma_n is the Lev-Rudnev recursion (9). This
is now **proved unconditionally** in `Proofs`: `Arrangement.T24_all` (Lev-Rudnev
Theorem 2.4), `Arrangement.Fk_eq_cube`, and
`Arrangement.maxRealizedDefect_eq_cube` in `Arrangement/LevRudnevAttain.lean`,
with `Arrangement.Claims` wrappers and `ProofAudit` checks.

## Phases (each gated by a C++ check before Lean)

1. DONE `src/lev_rudnev_arith_check.cpp`: Lemma 2.3'(i)(ii)(iii) and Theorem 2.4
   (Fb form), n<=6, m<=300: 0 failures. DONE `src/cube_order_check.cpp`:
   cube-order prefixes have defect `Fk` (K<=5, R<=120). DONE
   `src/cube_order_slices_check.cpp`: slicing a prefix along ANY fixed
   coordinate gives (a) lower-dim prefixes, (b) non-increasing sizes, (c)
   single-point growth R -> R+1 (K<=4, R<=120).
2. DONE (Lean, `LevRudnevThm24.lean`): Section 5 slab-list theorem `T24_all` and
   the Stage A/B assembly, including the axis-swap step. The list-form
   development `LevRudnevTheorem.lean` was an unfinished duplicate and has been
   removed.
3. DONE (Lean, commits f732c34, 3e36a68): sigma*n without roots,
   chain/face/shell facts, and Lemma 2.3 (i)(ii)(iii) for every dimension
   (`LR_all`, `LR3_all`; axioms propext/choice/Quot.sound only). Proof is
   arithmetic via the shell recursion `sigma_shell` (sigma_N(x) = sigma_N(B_t) +
   sigma*{N-1}(x - B*t) on B_t <= x <= B*{t+1}), no geometry. (original item)
   define sigma_n without roots (chain sizes (s+1)^i s^(n-i),
   `Nat.findGreatest`), `#eval` against `Fk`; prove Lemma 2.3'; then Theorem
   2.4; then `Fk K = cube K`. Work in sigma (no subtraction) until the last
   step.
4. DONE (Lean, `LevRudnevAttain.lean`, `LevRudnevSlice3.lean`): nested
   alpha-slice family `Fam_all`; all-K attainment `maxRealizedDefect_eq_cube`
   for K, R >= 1. This covers K = 4 and every K > 4.
5. DONE (Lean, `KappaTernaryClosed.lean`, `Claims.lean`): exact ternary-band
   `kappa_ternary_range_closed` and the second plateau `kappa_ternary_plateau`
   for every K >= 3.

## Sub-quadratic slope thread (active, Paper 2)

Finding (2026-12-16): for fixed `K >= 2` the slope threshold `mu*(K,R)` grows at
least linearly in `R`, so `O(R/log R)` cannot hold at fixed `K`; and it is
sub-quadratic.

- Proved (`Arrangement/LevRudnevSlope.lean`): `2 X <= (sum_p |pi_p|)^2`, hence
  `2 C_max <= sigma_K(R)^2`, and
  `2 (R^2 - R) <= sigma_K(R)^2 + 2 mu* cube(K,R)`.
- Lower bound (`LevRudnevSlopeSharp.lean`, `slope_linear_lower_bound`): for
  `K >= 2` and `R > (K*2^K)^K`, `R <= 2*K*mu*`; so `mu* = Omega_K(R)` at every
  sufficiently large volume (no asymptotic escape needed).
- Upper bound (`LevRudnevSlopeLinear.lean`, `slope_linear_upper_bound`):
  `mu* <= ceil(K(K-1)(4R + cube)/2)`, from `I_pq <= 4R + Delta^2` with
  `Delta = U - sigma_K(R)`. Together, `mu* = Theta_K(R)` is proved in Lean.
  (`slope_upper_bound`, `O(R^(2-2/K))`, is superseded for large `R`.)
- `src/cmax_exact.cpp` computes `C_max` from the slice structure of
  maximum-defect sets (brute-force checked for R <= 8: K=2, R=5..8 and K=3,
  R=5,6). For K=2,3,4 and R<=40 it gives `C_max <= 12`.
- `O(R/log R)` is still consistent with the binary range (`R <= 2^K`), where
  `K >= log2 R`.

At maximum defect the top collision count is linear,
`collisionMax_top_le_linear : C_max <= 2*(K*K-K)*R`, and the exact boundary
profile holds at linear slack
`exact_profile_linear_slack : n >= max(K*R, K-1 + ceil(K(K-1)(4R+cube)/2))`.
Open: sharp constants, and the sharp scale uniform in `K` (the proof gives
`O(K^3 R)`).

## Negative result: unit-removal induction on R does not work

`src/unit_removal_check.cpp` tests whether, for every partition, some part can
lose one point with a V-drop at most `d_{K+1}(R) = c_{K+1}(R) - c_{K+1}(R-1)`.
It fails (73 to 384 violating partitions per K, R <= 26, e.g. K=2, R=9, list
(9)): non-optimal lists carry slack the induction cannot see. Do not retry;
follow the Lev-Rudnev route (Lemma 2.3' via int\*/boundary recursion (11), then
Section 5 on slab lists).

## Theorem 2.4 (list form `T_N`): status after Lemma 2.3

`T_N`: for a nonempty list L of positive sizes,
`sigma_N(sum L) <= max L + sum sigma_{N-1}(L_z)`. Numerical findings (all
committed tools, N<=5/6, R<=40):

- `src/slab_normal_form.cpp`: Lemma-2.3 transfers on non-max slabs never raise
  Phi (0 increases) but leave many normal forms; transfers alone do not prove
  T_N.
- `src/greedy_cap_check.cpp`: greedy partition (c,..,c,r mod c) is NOT optimal
  for non-closed caps (r=8, c=5). Dead end.
- `src/step3_check.cpp`, `src/P_region_check.cpp`, `src/P2_check.cpp`: for I
  closed in dim N-1, F = cl*(I)-I, H>=1, 0<=D<=H*F, 0<=x<I:
  `P2: sigma_N(H*I+D+x) <= I + H*sigma_{N-1}(I) + sigma_{N-1}(D) + sigma_{N-1}(x)`
  holds in every tested case; it first fails at D = H*F+1. After greedy valid
  transfers every list has at most ONE slab below I = int*(max). Proof
  architecture (to formalize): (1) strong induction on a transfer measure,
  removing all but one small slab via LR1*{N-1}; (2) medium slabs share the
  shell [I, a_0]: T*{N-1} on the residues d*z gives Phi >= Psi; (3) P2. P2 is
  proved by LR1*{N-1} when H = s (J = sI closed in dim N), and when D <= I (then
  the list (I^H, D, x) has max I < a*0, so induction on a_0 applies). The
  remaining case H > s+1 is the paper's axis swap (Step 1.3): needs the
  slice-size function alpha_c(m) of I_d(m) along coordinate 1 with sum alpha_c =
  m, alpha_c nonincreasing, sigma_d(m) = alpha_0(m) + sum_c
  sigma*{d-1}(alpha_c(m)), alpha_c monotone in m. alpha is ALSO the slice-size
  function needed for the nested family (phase 4), so it is shared
  infrastructure.

## All-g extra-connectivity (proved 2026-12-16)

`kappa_all_g_sandwich` (`Arrangement/KappaAllG.lean`, promoted to `Proofs`,
exposed in `Claims` and checked by `ProofAudit`): for `K >= 3`, every `g`, and
`m >= ((g+1)K)^4`,

`(m+1) sigma_K(g+1) - C(K,g) <= kappa_g(A(K+m,K)) <= (m+1) sigma_K(g+1) - (g+1)K`,

with `C = Rm (Rm + K)`, `Rm = floor(((g+1)K)^2/4)`. Hence
`kappa_g(A(n,K))/n -> sigma_K(g+1)` for fixed `K`, `g` (the limit itself is a
remark, not a Lean statement).

Bridge corollary (`Arrangement.sigma_add_E_seq_eq_iff`,
`Claims.sigma_add_E_seq_eq_mul_iff`):
`sigma K R + E_seq R = K*R ↔ R <= 3*2^(K-1)` for `K,R >= 1`.

Numerical observation, not proved: at `K=3`, `sigma_3 = 27` on `R = 25..27` and
`3R + C_max` equals 79, 80, 81 (`src/cmax_exact.cpp table 3 24 28`). If
`kappa_g = min_{r>g} Phi(r)` at large `n`, this is a width-3 plateau
`kappa_24 = kappa_25 = kappa_26`.
