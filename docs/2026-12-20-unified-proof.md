# Hand proof: lambda_{m+r}(A(k+m,k)) = Z_r(k,m) for m >= 4, 1 <= r <= m

Z_r(k) := (m+1)(k-1)m + r k m - r(r+1).  Z_r(k) - Z_r(k-1) = m(m+1+r).
Tools already in Lean: `inner2_slope` (2e(S) <= slopeBound for |S| <= 3m-1, which is the
profile up to 2m+1 and 2m^2+4m+3m(R-2m-2) after), the light-slice bound, the distinguished
slice cross estimate, the pair estimate, the A(n,2) profile.  Every inequality below was
expanded by hand; none needed a computer.

## 0. Reduction
Let S be a smallest component of an (m+r)-extra cut, m+r+1 <= R = |S| <= |V|/2.
It suffices to show |bdry S| >= Z_r(k).  Induct on k; k = 2 is section 1.

## 1. k = 2 (A(m+2,2) profile)
Write R = q(m+1)+t.  q = 1, t = s - ... i.e. R = m+1+e with r <= e <= m:
excess = (e-r)(2m-1-e-r) >= 0 [e + r <= 2m-1 unless e = r = m, where e-r = 0].
q >= 2: the profile is >= 2m^2 and 2m^2 - Z_r(2) = (m-r)(m-r-1) >= 0.

## 2. k >= 3, small R
Since bdry S = R k m - 2e(S):
(a) R = m+1+e, r <= e <= m (profile): excess = (e-r)(km - e - r - 1) >= 0, as km >= 3m >= 2m+1.
(b) R = 2m+2+t, 0 <= t, R <= 2m+r-1 <= 3m-1 (slope bound), k = 3+d:
    excess = (2m-r)(m-r) + r + d m (m+1-r+t) >= r > 0.
    (Expand: k m R - (2m^2+4m+3mt) - Z_r(k); km(2m+2) - (m+1)(k-1)m = (m+1)m(k+1); then
     (m+1)m(4+d) - 2m^2 - 4m - rm(3+d) + r(r+1) = 2m^2 - 3rm + r^2 + r + d m (m+1-r);
     the leftover (k-3)m t = d m t.)

## 3. R >= 2m+r, every slice (every coordinate) has <= m+r words
Light bound: a slice of x <= m+r words of A(n,k-1) has >= (k-2) m x outside edges,
because the profile gives 2e <= xm there ((m+j)m - (m(m+1)+j(j-1)) = (j-1)(m-j) >= 0).
Summing over k coordinates: (k-1)|bdry S| >= k(k-2) m R.  With K = k-1 and R >= 2m+r,
k(k-2)m R - (k-1) Z_r(k) >= E_K(r) := (K^2-2)m^2 - K^2 m - (K+1) r m + K r(r+1).
E_3 - E_2 ... in general E_{K+1}-E_K = (2K+1)m(m-1) + r(r+1-m) >= 5m(m-1) - (m-1)^2/4 > 0,
and E_2(r) = 2r^2 - (3m-2)r + 2m^2 - 4m has discriminant -7m^2+20m+4 < 0 (m >= 4).

## 4. R >= 2m+r, some slice of size >= m+r+1
Slice by that coordinate, K' = k-1 >= 2, N = (m+K')_{K'} slice volume, n' = m+K'.
L = {q <= m+r}, H = {N - q <= m+r}, M = rest (q >= m+r+1, N-q >= m+r+1).
Disjoint since N >= (m+1)(m+2) > 2(m+r).  Facts:
* light: >= q (K'-1) m;  heavy: >= (N-q)(K'-1)m;  middle: >= Z_r(K') (ih, or ih on the complement).
* |H| <= n'-1: else n'(N-m-r) <= |S| <= (n'+1)N/2 gives (n'-1)N <= 2n'(m+r), but
  (n'-1)N >= (n'-1)^2 n' > 2(m+r) n' since (m+1)^2 > 4m.
* cross: m q_t <= |cross| + sum_{s != t} q_s;  pairs: each heavy-light pair adds (n'-1)_{K'}.
Target: Z_r(K'+1) = Z_r(K') + m(m+1+r).  Write K' = j+2.

**b = |M| >= 2.** Need Z_r(K') >= m(m+1+r).  Z_r(j+2) - m(m+1+r) = (m+1)jm + r(j+1)m - r(r+1) - ... 
precisely (m+1) j m + r((j+1)m - r - 1).  For j >= 1 this is >= r(2m-r-1) >= 0.  For j = 0 it
equals r(m-r-1) >= 0 when r <= m-1.  Exceptional family: **j = 0, r = m** (k = 3): 2 Z_m(2) = 4m^2,
Z_m(3) = 4m^2+m, short by m (N = (m+2)(m+1), n' = m+2).
* b >= 3: 3 Z_m(2) = 6m^2 >= 4m^2+m.
* b = 2, H = empty: take the larger middle slice a, q_a >= 2m+1.  Cross estimate:
  |bdry| >= 2 Z_m(2) + m q_a - q_b >= 2Z_m(2) + (m-1) q_a >= 2 Z_m(2) + (m-1)(2m+1) > + m.
  (light slices' own boundaries m q_s >= q_s cancel the light terms.)
* b = 2, H nonempty: |H| <= m.  Indeed |H| >= m+1 would give
  2(m+1)(N-2m) + 4(2m+1) <= (m+3)N, i.e. (m-1)N <= 4m^2-4m-4, but
  (m-1)N >= (m-1)(m^2+3m+2) = m^3+2m^2-m-2 > 4m^2-4m-4.  So |L| = m+3-2-|H| >= 1.
  One heavy-light pair adds F = (m+1)m >= m.

**b = 1.**  H = empty: cross at the middle slice gives T + m q >= Z_r(K') + m(m+r+1). 
H nonempty (so L nonempty, |H|+|L| = n' >= 6 means one has >= 2 elements for j = 0):
j = 0: two pairs add 2(m+1)m >= m(m+1+r) as r <= m+1.  j >= 1: one pair adds
(m+j+1)_{j+2} >= (m+2)(m+1)m >= m(m+1+r).

**b = 0** (then H or ... nonempty since a slice has >= m+r+1 words and not light).
* |H| = 1: the heavy slice's complement bound plus cross at it plus light terms:
  |bdry| >= m N.  Need m N >= (m+1)(j+2)m + r(j+3)m, i.e. N >= (m+1)(j+2) + r(j+3);
  with r <= m and N >= (m+j+2)(m+j+1): difference >= m^2 - 2m + j^2 + 2j > 0.
* |H| >= 2, |L| >= 2 (as n'+1 = |H|+|L| and H <= n'-1 ... counts force it):
  j = 0: four pairs (2x2 grid), each slice in <= 2 pairs, c = 2 <= m: adds 4(m+1)m;
  need 4(m+1)m >= Z_m-type bound Z_r(3) = 2(m+1)m + 3rm - r(r+1):
  difference = 2m^2 + 2m - 3rm + r^2 + r = (m-r)(2m-r) + 2m + r > 0.
  j >= 1: two disjoint pairs, 2 (m+j+1)(m+1)m >= m[(m+1)(j+2)+r(j+3)]: difference of brackets
  >= 2m^2 - m + j > 0 (worst r = m).

## 5. Witness
Full coordinate line L through u plus r <= m words of a perpendicular line through u
(k >= 3; for k = 2 fill a row to m+1+r).  2e = m(m+1) + r(r+1), so the boundary is Z_r(k);
a word off S reaches a word with <= 2 neighbors in S, hence both sides are connected and
the outside has >= km-1 >= m+r+1 words.

## Scope
m >= 4 and 1 <= r <= m.  For r = m+1 (h = 2m+1) the extremizer changes to two parallel
lines (boundary (2m+2)km - 2m(m+2) = 2(k-1)m^2 + (2k-2)m ... ) and Z_{m+1} undershoots.
