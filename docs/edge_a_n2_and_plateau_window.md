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

## Observation (exhaustive for n <= 7)

Filling the grid row after row, taking the fullest columns first, attains the
minimum edge boundary at every size. `scripts/check_edge_a_n2.py` checks this
and the lemma. Whether the profile is already in the literature is not yet
checked.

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
Put V = (m+2)(m+1) and N = (m+3)V. The claim is |dS| >= mV. A *slice* fixes one
coordinate to one symbol; it is a copy of A(m+2,2), and each of its words has
exactly m neighbors outside it.

### Case A: some slice holds q >= V - 2m words of S

Let T be that part, U = S \ T and d = |U|. Then
|dS| = |dT| + |dU| - 2e(T,U).

* |dT| = (boundary of T inside the slice) + mq. The first term equals the
  boundary of the V-q <= 2m remaining words of the slice, so by the lemma it is
  at least m(V-q).
* A word outside the slice has at most one neighbor in it, so e(T,U) <= d.
* d <= N/2 and the Laplacian gap of A(m+3,3) is m, so
  |dU| >= md(1 - d/N) >= md/2 >= 2d.

Adding up, |dS| >= mV. Equality holds for the whole copy, for m+1 full rows, and
for the complement in a copy of a set attaining the lemma with 2m words.

### Case B: every slice holds at most q* <= V (1 - 2V/(3R)) words of S

An edge leaving S changes one coordinate, so it lies inside a slice for each of
the other two. Hence 2|dS| is at least the sum, over all 3(m+3) slices, of the
boundary inside the slice. That is at least mq(1 - q/V) for a slice with q words
(the Poincare bound for A(m+2,2)). The slice sizes add to 3R, so
2|dS| >= 3mR(1 - q*/V) >= 2mV.

### What remains

For m >= 4: sets whose largest slice q satisfies
V (1 - 2V/(3R)) < q < V - 2m. At R near V this is V/3 < q < V - 2m.

The set of m full rows of a copy plus one word, of size m(m+1)+1, has boundary
below mV. It falls in neither case, since its largest slice is V - 2m - 1.
