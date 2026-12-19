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
