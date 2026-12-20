# Edge profile at R = 2m+3 (hand proof, not yet in Lean)

Status: hand proof for m >= 4 and every k >= 2. Evidence:
`src/edge_profile_search.cpp` (annealing, m <= 7, k <= 5, no counterexample) and
`scripts/check_rook_edge_bound.py` (exhaustive check of the rook-graph lemma for
m = 3, 4).

**Claim.** Let m = n-k >= 4 and |S| = 2m+3 in A(n,k). Then 2|E(S)| <= 2m^2+4m+4
= 2m(m+2)+4. The bound is attained by two full lines joined by m edges plus one
word adjacent to one word of each line.

Notation: P(R) = R(R-1) for R <= m+1 and (m+1)m + (R-m)(R-m-1) for m+1 <= R <=
2m+1 (small-set lemma); P(2m+2) := 2m(m+2) (two-lines lemma). T := 2m^2+4m+4.
Split fact: if A is a slice or a line part and B = S\A, every word of B has at
most one neighbor in A, so 2e(S) <= 2e(A) + 2e(B) + 2|B|.

## Proof

**Step 0. A word of degree <= 2.** Delete it: 2e(S) <= 2m(m+2) + 4 = T. So
assume the minimum degree is >= 3.

**Step 1. A proper slice with p >= m+2 words** (p <= 2m+2). Put A = the slice, c
= 2m+3-p. If p = 2m+2: 2e(S) <= 2m(m+2) + 0 + 2 < T. If m+2 <= p <= 2m+1, with x
= p-m in [2, m+1]: 2e(S) <= (m+1)m + x(x-1) + c(c+1), c = m+3-x. This is convex
in x. At x = 2 it equals T; at x = m+1 it is 2m^2+2m+6 <= T. So <= T.

**Step 2. Otherwise** every slice in every non-constant coordinate has <= m+1
words. At least two coordinates are non-constant (else S lies in a line, |S| <=
m+1). Let M be the largest slice size. A line in direction p lies in one slice
of another non-constant coordinate, so it has <= M words; so every degree is <=
(M-1)+(M-1). Hence M >= 3.

- **M = 3.** 2e(S) <= 4|S| = 8m+12 <= T since 2m^2-4m-8 >= 0 for m >= 4.
- **4 <= M <= m.** Split off a largest slice A, a = M, x = m+3-a: 2e(S) <=
  a(a-1) + [(m+1)m + x(x-1)] + 2(m+x) (small-set lemma applies to B, |B| <=
  2m+1). Convex in a; at a = 4 and at a = m both endpoints equal 2m^2+2m+12 <= T
  for m >= 4.
- **M = m+1.** A is a slice with m+1 words, B = S\A has m+2, 2e(B) <= m^2+m+2.
  - A not a clique: 2e(A) <= m(m+1)-2 (evenness), so 2e(S) <= T.
  - A a clique, i.e. a full line, and e(A,B) <= m+1: 2e(S) <= m(m+1) + m^2+m+2 +
    2(m+1) = T.
  - A a full line (direction q) and e(A,B) = m+2: every b in B has exactly one
    neighbor a_b in A, hence b = a_b with one coordinate r_b != q replaced by a
    symbol s_b. Two words b, b' are adjacent iff r_b = r_b' and (a_b = a_b' or
    s_b = s_b'). (Different a: they differ at q, so they must agree at r, i.e.
    s_b = s_b'; different r means two coordinates differ.) So B is a disjoint
    union, over r, of rook graphs on cells (a, s). A row (fixed a) is on one
    r-line: <= m cells. A column (fixed s) lies on one q-line; m+1 cells would
    give a full line parallel to A with m+1 edges to A, but two disjoint
    parallel full lines are joined by <= m edges (cross_full_lines). So <= m.
    **Rook lemma.** c cells with all rows/columns <= m: e <= C(m,2)+3 if c =
    m+2, and e <= C(m,2)+1 if c = m+1. Proof: let rho be the largest row or
    column size, say a row. If rho <= 2 then e <= c(rho-1) <= m+2. If 3 <= rho
    <= m then e <= C(rho,2) + C(c-rho+1,2) (the big row, each outside cell sees
    <= 1 cell of it, and pairs outside), convex in rho with both endpoints <=
    C(m,2)+3 (resp. +1). Summing over classes r (sizes sum to m+2, no edges
    between classes, convexity): e(B) <= C(m,2)+3, so 2e(B) <= m(m-1)+6. Then
    2e(S) <= m(m+1) + m(m-1) + 6 + 2(m+2) = 2m^2+2m+10 <= T for m >= 3.

All cases give 2e(S) <= T. QED.

## Consequences / next

- lambda*{m+4}: needs this at R = 2m+3, then the slice-sum branch (m >= ?) and
  the light-slice lemma at m+4 (profile m^2+m+12 <= (m+4)m needs m >= 6? check:
  profile(m+4) = (m+1)m + 12 <= (m+4)m iff m >= 4), plus the induction step with
  Z_k - Z*{k-1} = m(m+5) and base k = 2 from the A(n,2) profile. Target:
  (m+1)(k-1)m + 4km - 20.
- Lean: Step 2 reuses `clique_line`, `cross_full_lines`, `inner2_split`; the
  rook lemma and the (a,r,s) parametrization are the new work.
