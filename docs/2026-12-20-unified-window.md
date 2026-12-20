# Unified lambda_{m+r} (1 <= r <= m, m >= 4): plan and verified inequalities

Target: lambda_{m+r}(A(k+m,k)) = Z_r(k,m) = (m+1)(k-1)m + r*k*m - r(r+1).
Lean today: r = 1, 2, 3, 4 (EdgeNextWindow*, EdgeSecondWindow*, EdgeThirdWindow,
EdgeFourthWindow).  Evidence for all r <= m: `src/lambda_check.cpp` (exact on
A(6,2), annealing on A(7,2), A(8,2), A(8,3), A(9,3); no value below the formula).

## Correction to an earlier remark

An audit note objected that the linear-slope bound F gives only 28 at
m = r = 4, k = 2 (target 32).  F is used only inside the k >= 3 induction; the
k = 2 base is the A(n,2) profile.  At k = 3, R = 11, m = r = 4:
3mR - F(R) = 132 - 60 = 72 >= Z_4(3,4) = 68.  The audit's displayed surplus
(2m-r)(m-r)+3m+r has an arithmetic slip, but the sign is right.

## Route (no exact profile beyond 2m+2 is needed)

1. Sizes m+r+1 .. 2m+1: small-set lemma (EdgeSmallProfile).
2. Size 2m+2: two-lines lemma.
3. Sizes 2m+3 .. 2m+r-1 (only for r >= 4): linear-slope bound
   2e(S) <= F(R) = 2m^2 + 4m + 3m(R - 2m - 2), R <= 3m-1.
   Proof by strong induction on R: delete a word with 2 deg <= 3m (cost 3m, the
   slope of F), else the largest proper slice has a >= (3m+5)/4 words and
   2e(S) <= F'(a) + F'(R-a) + 2(R-a), F' = profile / F.
4. Sizes R >= 2m+r with every slice <= m+r words: slice sum,
   k(k-2) m (2m+r) >= (k-1) Z_r(k,m).  (Starting at 2m+4 instead fails for large r.)
5. Otherwise H/M/L induction on k with thresholds m+r, step Z_k - Z_{k-1} = m(m+1+r).
   2 Z_{k-1} >= Z_k holds except at r = m, k = 3, where 2 Z_2 = Z_3 - m.
   That family: b = 2, a = 0: cross estimate at the larger middle slice
   (q_u >= 2m+1) gives 2 Z_2 + (m-1) q_u >= Z_3.  b = 2, a >= 1: a light slice
   exists (half-volume check, `r=m d>=1`), one heavy-light pair adds m(m+1) >= m.
6. Base k = 2 from the A(n,2) profile: q = 1: (s-r)(2m-1-r-s) >= 0 (zero at s = r);
   q >= 2: 2m^2 - Z_r(2,m) = (m-r)(m-r-1) >= 0.

## Checked in exact integers

`scripts/check_unified_window.py 40 10` sweeps m in [4,40], r in [1,m], k in [3,10]:
every inequality above holds except `b >= 2` at (k = 3, r = m), which is the
family handled by step 5.  The split step of the F lemma holds for m <= 80.
`src/edge_profile_search.cpp` finds true maxima far below F for R in [2m+3, 3m-1],
m = 6, 7, 8, k = 2, 3 (for instance m = 8, R = 23: 200 against F = 280).

## Lean plan

Prove F as its own module (strong induction, as `inner2_2m3`), then one module
parameterized by r from the start (witness over Fin r); do not substitute constants
into EdgeFourthWindow.  Instantiate r = 5 (m >= 5) as a check.
