# lambda\_{2m+1}(A(k+m,k)) = Y(k) := (2m+2)km - 2m(m+2) = 2(k-1)m^2 + (2k-4)m (m >= 4, k >= 2)

Y(k) - Y(k-1) = 2m(m+1); Y(k) = Z\_{m+1}(k) + 2. Hand proof, no machine run
needed beyond `scripts/check_two_lines_value.py` (exact integers, sweep m <=
40).

## Witness

Two parallel full lines (same free coordinate, other coordinates equal except
one), joined by m edges: 2e = 2m(m+1) + 2m = 2m(m+2), size 2m+2, boundary Y(k).
For k = 2 two rows. The outside is connected and larger than 2m+2.

## Lower bound. S = smallest component, 2m+2 <= R <= |V|/2.

- k = 2: A(n,2) profile at R >= 2m+2 (q >= 2) is >= 2m^2 = Y(2).
- k >= 3, 2m+2 <= R <= 3m: slope lemma (extended from 3m-1 to 3m, below). With R
  = 2m+2+t: k m R - F(R) - Y(k) = (k-3) m t >= 0.
- k >= 3, R >= 3m+1, every slice has <= 2m+1 words. A slice of x words has
  boundary
  > = (k-2) m x - m [x = 2m+1] (profile: x m - P(x) = e(m-e-1), x = m+1+e, which
  > is -m at e = m). Per coordinate at most c = floor(R/(2m+1)) slices have size
  > 2m+1. Summing: (k-1)|bdry S| >= k m ((k-2)R - c). This is >= (k-1) Y(k) for
  > all R >= 3m+1: at R = 3m+1 (c = 1) the difference/m is m(k^2-2k-2) - k^2 +
  > 3k - 4 >= 0 (k=3: m-4), and for R >= 4m+2 (c <= R/(2m+1)) the margin is
  > 2m(k^2-2k-1) - 4 > 0 at R = 4m+2 and grows with R.
- k >= 3, R >= 3m+1, some slice >= 2m+2. Same H/M/L step with light q <= 2m+1,
  heavy N-q <= 2m+1, middle between; increment Y(k)-Y(k-1) = 2m(m+1) = m(m+1+r),
  r = m+1. Light/heavy boundary >= (k'-1) m x - m[x = 2m+1]; a loss of m is
  harmless: it still gives
  > = x (m-1 >= 1), and >= 2x even at x = 2m+1 (2m^2 >= 2(2m+1)). Heavy count <=
  > n'-1 since (n'-1)^2 > 4m+2.
  - b >= 2: Y(j+2) >= 2m(m+1) for j >= 1 (Y(3) = 4m^2+2m). Exceptional j = 0 (k
    = 3): 2Y(2) = 4m^2, Y(3) = 4m^2+2m, short 2m. b >= 3: 6m^2 >= Y(3). b = 2,
    no heavy: cross at the larger middle slice, q_a >= 2m+2: gain (m-1) q_a >
    2m. b = 2, some heavy: |H| <= m since (m-1)(m+2)(m+1) > 2(m+1)(2m-3); so a
    light slice exists and one pair adds (m+1)m >= 2m.
  - b = 1: no heavy: cross adds m q_t >= 2m(m+1). Heavy present: j = 0 two pairs
    give 2(m+1)m; j >= 1 one pair gives >= (m+2)(m+1)m >= 2m(m+1).
  - b = 0: one heavy slice: |bdry| >= mN' - m >= Y(k) since N' - 2(j+2)m - 2j - 3 >=
    m^2 - m + j^2 + j - 1. Two heavy, two light: j = 0 four pairs 4(m+1)m >=
    Y(3); j >= 1 two pairs 2(m+j+1)(m+1)m >= Y(j+3).

## Slope lemma through R = 3m (R = 2m+1+s, 2 <= s <= m-1, F(R) = 2m^2+(3s+1)m)

Deficit D = F(R) - F(a) - F(b) - 2b, concave in a on each regime, so endpoints
suffice:

- a >= 2m+2: b(3m-b-1) > 0.
- m+2 <= a <= 2m+1, b <= m+1 (a = m+1+x): D = sm - s^2 - m - s + 2x(m+s-x);
  endpoints (3s-1)m - s^2 - s >= 2sm - m > 0 and (3s-3)m - s^2 + s - 2 >= 2sm -
  3m + 2s - 2 > 0.
- m+2 <= a, b >= m+2: D = (3s-3)m - s^2 - s + 2x(s-x), x in [1, s-2]; endpoints
  (3s-3)m - s^2 + s - 2 > 0 and (3s-3)m - s^2 + 3s - 8 >= 2sm - 3m + 2s - 8 >=
  m-4 >= 0.
- (3m+5)/4 <= a <= m+1, b <= 2m+1: D = m^2+(3s-2)m - a^2 + a - y^2 - y, y =
  m+1+s-a; endpoint a = m+1: (3s-3)m - s^2 - s > 0; a = (3m+5)/4: 16D =
  6m^2+(40s-52)m-16s^2-8s-2, concave in s, equal 6m^2+28m-82 at s=2 and
  30m^2-68m-10 at s=m-1, both > 0.
- b >= 2m+2 (a <= s-1): D = a(3m-a+3) - 4m - 2s - 2, increasing in a; at 4a =
  3m+5, 16D >= 27m^2 - 30m + 35 > 0. The Lean lemma `inner2_slope` currently
  stops at 3m-1; extending it needs the hypothesis a+b <= 3m only.
