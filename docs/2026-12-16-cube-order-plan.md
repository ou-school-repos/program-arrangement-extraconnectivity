# Plan: unconditional all-K attainment of the slice recursion (Paper 2)

Decision (user, 2026-12-16): formalize Lev-Rudnev Theorem 2.4 unconditionally.
No named-`Prop` shortcut. K = 4 and K > 4 attainment, the ternary band and the
sub-quadratic slope are all Paper 2 material, not future work.

## Reduction (already in Lean)

`defect_le_Fk : defect S <= Fk K |S|`. `attain_succ` stacks a nested level-K
family into level K+1. Missing: `Fk K R = cube K R` for all K, R, where
`cube K R = K*R - sigma_K(R)` and sigma_n is the Lev-Rudnev recursion (9).
Induction: `Fk (K+1) = Fb (Fk K) = Fb (cube K)`, so the whole gap is the
arithmetic inequality `Fb (cube K) R <= cube (K+1) R`, which is Theorem 2.4 in
defect form.

## Phases (each gated by a C++ check before Lean)

1. DONE `src/lev_rudnev_arith_check.cpp`: Lemma 2.3'(i)(ii)(iii) and Theorem 2.4
   (Fb form), n<=6, m<=300: 0 failures. DONE `src/cube_order_check.cpp`:
   cube-order prefixes have defect `Fk` (K<=5, R<=120). DONE
   `src/cube_order_slices_check.cpp`: slicing a prefix along ANY fixed
   coordinate gives (a) lower-dim prefixes, (b) non-increasing sizes, (c)
   single-point growth R -> R+1 (K<=4, R<=120).
2. TODO paper proof of Section 5 on slab-size lists (nonincreasing positive
   lists, objective m*0 + sum sigma*{n-1}(m_z)); Step 1.3 "four lines" claim is
   UNVERIFIED: check it numerically first.
3. DONE (Lean, commits f732c34, 3e36a68): sigma*n without roots,
   chain/face/shell facts, and Lemma 2.3 (i)(ii)(iii) for every dimension
   (`LR_all`, `LR3_all`; axioms propext/choice/Quot.sound only). Proof is
   arithmetic via the shell recursion `sigma_shell` (sigma_N(x) = sigma_N(B_t) +
   sigma*{N-1}(x - B*t) on B_t <= x <= B*{t+1}), no geometry. (original item)
   define sigma_n without roots (chain sizes (s+1)^i s^(n-i),
   `Nat.findGreatest`), `#eval` against `Fk`; prove Lemma 2.3'; then Theorem
   2.4; then `Fk K = cube K`. Work in sigma (no subtraction) until the last
   step.
4. TODO Lean: `nested_succ`: explicit slice sizes lambda_c(R) (monotone in R,
   single growth), `stackSet` gives nested level-K family from level K-1; defect
   via `defect_stackSet`. Induction from the K=2 square-shell family gives all
   K. Corollary: K=4, K>4.
5. TODO ternary band `KappaTernaryClosed` (coordinate with the other session:
   check for an existing file first).

## Sub-quadratic slope thread (active, Paper 2)

Open: bound on `C_d - C_max` below `R^2 - R` for k >= 3
(docs/2026-12-15-frozen-hull-roadmap.md). Tool to write: exact `C_max(K,R)`
(collision tie-break among max-defect sets) for small K and R above `3*2^(K-1)`;
this also tests the unverified anisotropy claim (K=3, R=14, pool sides 3 x 2:
two max-defect slices with collision counts 3 and 4). Note
`SliceBoxFiber.box_fiber_collision_bound` is an inequality, not the equality
another session's paste claimed.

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
