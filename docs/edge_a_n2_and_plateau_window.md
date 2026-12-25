# Edge boundaries in A(m+2,2) and the A(m+3,3) plateau window

Status of each statement is marked. A(m+2,2) is the (m+2)x(m+2) grid without its
diagonal; cells are adjacent when they share a row or a column.

## Lemma (proved here, not machine-checked)

A set S of c <= 2m cells has edge boundary at least m c.

With row counts r_i and column counts s_j, the boundary is 2(m+1)c - sum r_i^2 -
sum s_j^2, so the claim is

    T = sum r_i^2 + sum s_j^2 <= (m+2) c.

Let a be the largest row count and b the largest column count; both are at most
m+1. If a+b <= m+2 then T <= (a+b) c <= (m+2) c.

Otherwise write a+b = m+2+t with t >= 1, and fix a row and a column attaining a
and b. Let e be the number of cells of S outside both, and x_i, y_j their row
and column counts. Every such cell has x_i + y_j <= e+1, so sum x^2 + sum y^2 <=
e(e+1). Convexity gives a^2 + b^2 <= (m+1)^2 + (t+1)^2.

- The two lines meet in a cell of S. Then c = a+b-1+e, e <= m-1-t, and T <=
  a^2 + b^2 + (a-1) + (b-1) + 5e + e^2. Hence (m+2)c - T >= t(m-1-t) + e(m-3-e).
  Both terms are nonnegative for e <= m-3; the only other case is t = 1, e =
  m-2, where the sum is 0.
- They do not. Then c = a+b+e, e <= m-2-t, and T <= a^2 + b^2 + a + b + 5e +
  e^2. Hence (m+2)c - T >= m + t(m-1-t) + e(m-3-e) >= 0. QED

## Theorem (machine-checked): the profile of A(n,2)

Filling the grid row after row, taking the fullest columns first, attains the
minimum edge boundary at every size, for every n >= 3
(`Arrangement.Claims.a2_edge_profile`). This replaces the earlier exhaustive
observation for n <= 7, which `scripts/check_edge_a_n2.py` still reproduces.

## Conjecture (tested on very small sizes only)

For R <= (m+2)(m+1), some minimum-boundary set of R words of A(m+3,3) lies in a
copy of A(m+2,2), that is

    Theta_{m+3,3}(R) = Theta_{m+2,2}(R) + m R.

`tests/test_edge_slice_window.cpp` (exhaustive up to symmetry) finds no set
beating the bound at any size R <= (m+2)(m+1) for m = 1, 2, 3, which covers the
whole in-slice part of the window there. For m = 4 it reached size 14 of 30
within 55 s. For m >= 4 the statement is unproved.

## Consequence, conditional on the conjecture

Let m(m+1)+2 <= R <= (m+2)(m+1) and c = (m+2)(m+1) - R <= 2m. Complements have
equal boundary, so the lemma gives Theta\_{m+3,3}(R) >= m c + m R = m(m+1)(m+2),
the plateau value. That would settle the open window of the paper except the
sizes (m+2)(m+1) < R <= (m+2)^2, which do not fit in one copy.

## Window bound, two proved cases (draft, not machine-checked)

Let S be a set of R words of A(m+3,3), m >= 4, with m(m+1)+2 <= R <= (m+2)^2.
The paper settles m <= 3 by computer and all larger R <= N/2 by the spectrum.
Put V = (m+2)(m+1) and N = (m+3)V. The claim is |dS| >= mV. A _slice_ fixes one
coordinate to one symbol; it is a copy of A(m+2,2), and each of its words has
exactly m neighbors outside it.

### Case A: some slice holds q >= V - 2m words of S

Let T be that part, U = S \ T and d = |U|. Then |dS| = |dT| + |dU| - 2e(T,U).

- |dT| = (boundary of T inside the slice) + mq. The first term equals the
  boundary of the V-q <= 2m remaining words of the slice, so by the lemma it is
  at least m(V-q).
- A word outside the slice has at most one neighbor in it, so e(T,U) <= d.
- d <= N/2 and the Laplacian gap of A(m+3,3) is m, so |dU| >= md(1 - d/N) >=
  md/2 >= 2d.

Adding up, |dS| >= mV. Equality holds for the whole copy, for m+1 full rows, and
for the complement in a copy of a set attaining the lemma with 2m words.

### Case B: every slice holds at most q\* <= V (1 - 2V/(3R)) words of S

An edge leaving S changes one coordinate, so it lies inside a slice for each of
the other two. Hence 2|dS| is at least the sum, over all 3(m+3) slices, of the
boundary inside the slice. That is at least mq(1 - q/V) for a slice with q words
(the Poincare bound for A(m+2,2)). The slice sizes add to 3R, so 2|dS| >=
3mR(1 - q\*/V) >= 2mV.

### Case C: the middle, V (1 - 2V/(3R)) < q < V - 2m

Take the largest slice and keep T, U, d = R - q as in case A. Put t = V - q, so
2m < t <= 2V^2/(3R) (first inequality strict), and R = V + s with -2m <= s <=
m + 2, d = t + s >= t - 2m. Let L(t) be any lower bound for the boundary of t
words inside the slice. As in case A, using e(T,U) <= d,

    |dS| - mV >= (L(t) - mt) + |dU| - 2d.

Bounds used: L(t) >= mt(V-t)/V; |dU| >= md(1 - d/N); and |dU| >= d(3m - d + 1).

**C1: t <= 4m, m >= 20.** The deficit mt - L(t) is at most mt^2/V < 16m. Write t
= 2m + j with 1 <= j <= 2m, so d >= j.

- d > 2m. Here d <= 5m + 2 and md/N <= 1, so |dU| - 2d >= d(m - 3) > 16m.
- d <= 2m. |dU| - 2d >= d(3m - d - 1), concave in d, so it is at least
  min(j(3m - j - 1), 2m(m - 1)). The second is at least 16m. For j >= m the
  first is concave in j and beats mt^2/V at both j = m and j = 2m.
- d <= 2m and j <= m. Let E(c) be the most induced edges on c words of the
  slice. The lemma gives E(2m) <= m^2, and deleting a vertex of minimum degree
  gives E(c)(1 - 2/c) <= E(c-1). Hence E(c) <= m c(c-1)/(2(2m-1)), so mt - L(t)
  <= mtj/(2m-1). And (3m - j - 1)(2m - 1) >= m(2m + j) for 1 <= j <= m (linear
  in j, true at both ends), so j(3m - j - 1) covers it.

**C2: t > 4m, m >= 20.** Here t/V <= 2V/(3R) <= 2V/(3(V - 2m)) < 0.73. Put d0 =
t - 2m <= d. Since d < N/2, d(1 - d/N) m - 2d increases with d, and md0/N <
0.73, so |dU| - 2d >= (t - 2m)(m - 2.73). The difference (t - 2m)(m - 2.73) -
mt^2/V is concave in t. At t = 4m it is positive, and at t = 0.73 V it is
positive at m = 20 and, divided by mV, increasing in m.

**11 <= m <= 19.** `tests/test_edge_window_cases.cpp` checks every (R, q) of the
middle range in integers. It adds the degree bound for slices, the bound m(m+1),
and for U two more bounds: every slice of U also has at most q words, so 2|dU|
is at least three times the least slice sum over m+3 slices; and |dU| >= 2m(m+1)
when m+1 <= d <= N/2. It passes for every m from 11 to 60, and finds a pair open
at R = m(m+1)+1, where a smaller boundary exists.

Together with cases A and B this gives |dS| >= mV on the whole window for every
m >= 11. These are hand and integer-program proofs, not Lean.

## Sorted-slice bound: the whole window

Slice by one coordinate with sizes `q_1 >= ... >= q_{m+3}`. Lines in that
direction hold at most m+1 words, so they give mR - 2P boundary edges, where P
counts pairs of S differing only there. Slices i < j share at most q_j tails, so
P <= sum (j-1) q_j and

    |dS| >= sum_j ( L(q_j) + q_j (m - 2(j-1)) ),

with L(t) a lower bound for the boundary of t words of A(m+2,2). Slice along the
direction of the largest slice q, and also use 2|dS| >= 3 F_q(R). Together with
case B, `tests/test_edge_window_sorted.cpp` finds no window size open for m from
5 to 20 with proved L, and none at m = 4 with the exact A(6,2) profile. With
m >= 11 from above and m <= 3 from the paper, this covers every m.
