# A collision bound with constants independent of K

Math is fenced as text so the formatter cannot change signs. Numerical checks:
`src/uniform_slope.cpp` (not used in the proof). The proof is by hand; in Lean,
Theorem 6, Theorem 2, Corollary 3(a), Proposition 10, and the `K = 2` and
`R <= 2^K` base branches of Theorem 1 are formalized (`KUniformTheorem6.lean`,
`KUniformTree.lean`, `KUniformSection4.lean`, `KUniformSection4Large.lean`).

```text
THEOREM 1. For every K >= 1, n, and S in A(n, K) with |S| = R >= 1,

    X(S) <= C ( CL(R) + Delta(S)^2 ),   CL(R) = R ceil(log2 R),  C = 16920.

THEOREM 2. If moreover R <= 3 * 2^(K-1) and Delta = Delta(S) >= 1, then

    X(S) <= R (24 log2 Delta + 42) + 12 Delta^2.

COROLLARY 3 (slope mu*(K, R) of Paper 2).
  (a) R <= 3 * 2^(K-1):  mu*(K, R) <= 54 R.
  (b) all K, R:  mu*(K, R) <= 2C R ceil(log2 R), and every deficit
      Delta >= log2 R satisfies X <= 3C R Delta.
  (c) K, R >= 2:  mu*(K, R) >= (R - 1)^2 / (R min(K, log2(R)/2)),
      which is >= R / (2 min(K, log2(R)/2)) for R >= 4.
```

SHARPENED: `paper2/sections/06a-uniform-slope.tex` also proves C_max(K, R) < R
for all K, R >= 1 (Lean: `RigidCollisionTight.lean`) and mu\*(K, R) <= 21300 R
for all K and R (by hand), so the logarithm in (b) is gone.
`src/rigid_recursion.cpp` has numerical checks. Section 6 below proves the
conjectured order R / log2 R for R <= 3 \* 2^(K-1) at every deficit Delta >=
ceil(log2 R)^2 (paper: Theorem `thm:largedef`, Corollary
`cor:uniform-slope`(d)). Section 7 treats the smaller deficits, so mu\* has
order R / log R for 4 <= R <= 3 \* 2^(K-1), uniformly in K (paper: Theorem
`thm:smalldef`, Corollary `cor:uniform-slope`(e)). Section 8 proves X <= C R
Delta / K for R > 3 \* 2^(K-1) and Delta >= K log2 K (paper: Theorem
`thm:u-above`, Corollary `cor:uniform-slope`(g)); the bound on mu\* there is
still 21300 R.

This replaces the K-dependent constant of `all-k-telescoping.md`. It uses that
file's Lemmas 1 and 2 and inputs (I1)-(I4), but not Propositions R, L, S,
Theorem H, or any scan. K = 3 and K = 4 are included.

## 0. Notation and the K-free deficit

```text
As in all-k-telescoping.md: slices Q_s of S along q, a_s = |Q_s|, b_q of them,
P_q = |pi_{-q} S|, P = pi_{-q} S, U = sum P_c, Delta = U - sigma_K(R),
delta_q = P_q + sum_s sigma_{K-1}(a_s) - sigma_K(R) >= 0,
L_q = sum_s |boundary of Q_s in G[P]| (Hamming), X(S) <= sum_s X(Q_s) + L_q,
drop_q = CL(R) - sum_s CL(a_s) >= 0, d = d(R) = ceil(log2 R).
y_q = R - max_s a_s.

f(m) = maximum number of edges of an m-point set in a hypercube. Known:
(F1) f(x+y) >= f(x) + f(y) + min(x, y);
(F2) f(2^m + r) = m 2^(m-1) + f(r) + r, 0 <= r <= 2^m;
(F3) a log2(a)/2 - c0 a <= f(a) <= a log2(a)/2, c0 = 1 - log2(3)/2 < 0.2076.
Lower half of (F3), by induction with (F2), a = 2^m + r, t = r/2^m < 1: with H
the binary entropy and pi = t/(1+t), the claim reduces to
H(pi)/2 - (1-c0) pi <= c0; the left side is at most
log2(1 + 2^(-2(1-c0)))/2, and this equals c0 because 4^c0 = 4/3.

e(S) = sum over all lines l of S, in all directions, of (|l| - 1) = K R - U(S).
STARRED DEFICIT  D*(S) = f(R) - e(S).
(S1) D*(S) >= 0. Add constant coordinates until 2^K >= R; e is unchanged and
     sigma_K(R) = K R - f(R) there.
(S2) So sigma_K(R) >= K R - f(R) always, with equality exactly for
     R <= 3 * 2^(K-1) (Lean, `sigma_add_E_seq_eq_iff`). Hence
     Delta(S) <= D*(S), with equality in that range.
(S3) delta*_q := D*(S) - sum_s D*(Q_s) = P_q - R + f(R) - sum_s f(a_s).
(S4) If parts x_1 + ... + x_b = R are all <= N, then
     N - R + f(R) - sum f(x_i) >= 0 (stack nested optimal sets). So delta*_q >= 0.

(X)  X(S) <= R^2. If w is outside S and D(w) is the set of directions in which
     w has a neighbor in S, w contributes |D(w)| - 1 <= C(|D(w)|, 2). Choosing
     one neighbor per direction gives pairs of S at Hamming distance 2, and such
     a pair has only two common neighbors.

(C)  Let S^c push every q-line down to an initial segment. P_q is unchanged and
     no other projection grows, so U(S^c) <= U(S). The bottom slice of S^c is
     P. By (I2) and (S3) for S^c: Delta(P) <= Delta(S), D*(P) <= D*(S).
     Here S^c is a subset of N^K; its words need not be injective. That is
     enough: sigma_K(|T|) <= U(T), (I2), (S1) and (S3) hold for every finite
     T in N^K, and X is never applied to S^c.

(DR) If y_q >= R/8 then drop_q >= R/8. If all a_s <= 2^(d-1), drop_q >= R.
     Otherwise the largest slice has more than R/2 points, the others have at
     most 2^(d-1), and drop_q >= sum of the others = y_q.
```

## 1. Sets dominated by one slice in every coordinate

```text
LEMMA 1. Suppose R >= 2 and y_q < R/8 for every q. Then
  (a) D*(S) >= 0.29 R;     (b) if R >= 2^K, Delta(S) >= K R / 8.
Proof. Some b_q >= 2, so y_q >= 1 and R > 8; hence log2 R - 3 > 0.
(a) Call the most popular value of each coordinate 0. Let
S_i = {z in S : z_1 = ... = z_i = 0}, W_i = S_{i-1} \ S_i, w_i = |W_i|. Then
w_i <= y_i < R/8, sum w_i <= R, |S_K| <= 1. A line of S_{i-1} meeting both S_i
and W_i has direction i, and there are at most w_i of them, so
e(S_{i-1}) <= e(S_i) + e(W_i) + w_i. Summing, with (F3),
  e(S) <= sum_i (w_i log2(w_i)/2 + w_i) <= R (log2 R - 3)/2 + R
        = R log2(R)/2 - R/2.
So D*(S) >= (1/2 - c0) R.
(b) P_q >= max a_s > 7R/8, so U > 7KR/8. Write R = n 2^K + r, n >= 1, r < 2^K.
sigma_K is subadditive (disjoint translates), so
sigma_K(R) <= n K 2^(K-1) + K r <= 3KR/4. []
```

So in this case (R >= 2) X <= R^2 <= 12 D\*(S)^2, and X <= 64 Delta(S)^2 if R >=
2^K. In every other case some q has y_q >= R/8, so b_q >= 2 and drop_q >= R/8.

## 2. The K-free argument (starred deficit)

```text
LEMMA 2 (merging, starred). For each q there is a set D of slices with
sum_{s in D} a_s <= delta*_q and b' P_q < 2R, b' = b_q - |D|.
Proof. (K = 1: all parts and P_q are 1, D is empty.) As Lemma 2 of
all-k-telescoping.md, with (S4) for (I3): by (F1) a merge
whose smaller part is x increases sum f by at least x. []

LEMMA 3. b_q <= 3 + 4 delta*_q.
Proof. After the merges b' parts remain, and what is left of delta*_q, say
h <= delta*_q - |D|, equals P_q - R + f(R) - sum f(parts).
Order the parts x_1 >= x_2 >= ..., and split into consecutive groups of four, plus
at most three left over. Inside a group, joining x_1 with x_2, x_3 with x_4, and
the two pairs gains at least x_2 + x_3 + 2 x_4 by (F1). Joining a later group, or
a left-over part, to everything before it gains at least its size. In total
  f(R) - sum f(parts) >= (R - x_1) + x_4 + sum_{later groups} (gain inside),
and the gain inside is >= 4. As P_q >= x_1, h >= 1 + 4(g - 1), g = floor(b'/4),
when g >= 1. Since b' <= 4g + 3, b' <= 3 + 4h, also for g = 0. Add |D|. []

LEMMA 4 (degree versus deficit). For a finite set P with p points, every degree in
G[P] is at most 2 d(p) + 6 D*(P).
Proof. Fix z. Take the directions whose line through z has at least two points of
P, in any order c_1, c_2, ... Let A_0 = P and A_i = the slice of A_{i-1} along c_i
that contains z. The c_i-line of z lies in A_{i-1}. With delta*_i the starred
delta of A_{i-1} along c_i, (S3) and (S1) give sum delta*_i <= D*(P). By Lemma 3
the line contributes at most 2 + 4 delta*_i to the degree. The quantity
ceil(log2 |A_i|) drops at most d(p) times. If it does not drop at step i, write
|A_{i-1}| = 2^m + r and |A_i| = 2^m + x with 1 <= x < r <= 2^m; y = r - x. The other
slices have sum f <= f(y), so by (S3), (F2) and (F1)
  delta*_i >= |A_i| - |A_{i-1}| + f(|A_{i-1}|) - f(|A_i|) - f(y)
            = f(r) - f(x) - f(y) >= min(x, y) >= 1,
and 2 + 4 delta*_i <= 6 delta*_i. []

PROPOSITION 5. Let E* = D*(S). For every q, L_q <= 4.6 R + 9 delta*_q E*.
If delta*_q = 0 then L_q < R.
Proof. Take D from Lemma 2, t = delta*_q. For s not in D use P_q - a_s; for s in
D use a_s times the maximum degree of G[P]. By Lemma 4 and (C),
  L_q <= b' P_q - R + sum_D a_s + t (2d + 6E*) < R + t (1 + 2d + 6E*).
If t = 0 this is L_q < R. If t >= 1 then 1 <= t <= E*. If E* >= d, then
2td <= 2tE*. If E* < d, then 2td <= 2d^2 <= 3.6 R. []

THEOREM 6. For every K and S: X(S) <= 37 CL(R) + 12 D*(S)^2.
Proof. Induction on R; R = 1 gives X = 0. Let R >= 2. If every y_q < R/8 use Lemma 1(a). Otherwise take q with
y_q >= R/8; then 4.6 R <= 37 drop_q, and
D*(S)^2 - sum_s D*(Q_s)^2 >= delta*_q E*. Sum the bounds for the slices. []
```

Theorem 6 has no K in it. For R ≤ 3·2^(K-1) it is Theorem 1.

## 3. Removing the logarithm when R <= 3 \* 2^(K-1) (Theorem 2)

```text
Known (Lean, `three_mul_cross_collisions_le`): if e(S) = f(R) and
R <= 3 * 2^(K-1), then 3 X(S) <= 2R. Adding constant coordinates with new
symbols changes neither X nor e (a word that uses a value not used by S in that
coordinate has |D(w)| <= 1), so 3X <= 2R whenever D*(S) = 0.

Proof of Theorem 2, for D* and any K; E* = D*(S) >= 1. Build a tree from S. A
node T with D*(T) = 0, or with every y_q(T) < |T|/8, is a leaf. Any other node
is sliced along some q with y_q >= |T|/8, so each child has at most 7/8 of the
points. Then X(S) <= sum over inner nodes of L + sum over leaves of X.
- Inner nodes: L <= 4.6 |T| + 9 (D*(T)^2 - sum over children of D*^2).
- Leaves with D* > 0: X <= 12 D*^2. With the previous line, all quadratic terms
  telescope to at most 12 E*^2.
- Leaves with D* = 0 are disjoint, so they contribute at most 2R/3.
- Sum of |T| over inner nodes: at depth j they are disjoint, D* sums to at most
  E*, and each has D* >= 1. So there are at most E* of them, with total size at
  most R min(1, E* (7/8)^j). Let theta be the fractional part of log_{8/7} E*.
  Summing over j gives R (log_{8/7} E* + 1 - theta + 8 (7/8)^(1-theta)), which by
  convexity in theta is at most R (log_{8/7} E* + 8) <= R (5.2 log2 E* + 8).
Total: R (24 log2 E* + 42) + 12 E*^2. For R <= 3 * 2^(K-1), D* = Delta. (A leaf
with one point has D* = 0, so Lemma 1 is used only for |T| >= 2.) []
```

## 4. R > 2^K

For K = 1, X = 0. K = 2 is direct, and K >= 3 uses the true deficit.

```text
K = 2. X = b_1 b_2 - R at most, and b_1 + b_2 = sigma_2(R) + Delta
<= 2 sqrt R + 1 + Delta, so X <= sqrt R (1 + Delta) + (1 + Delta)^2/4. For
Delta = 0 and R >= 2 this is at most CL(R); for Delta >= 1 it is at most
2 sqrt R Delta + Delta^2 <= R + 2 Delta^2. (R = 1: X = 0.)

LEMMA 7 (largest projection). k >= 2, Q a finite set in N^k, |Q| = a,
M = max_c |pi_{-c} Q|. Then M <= 24 sigma_k(a)/k + 2 Delta(Q).
Proof. Let u = a^(1/k), g = a/u; sigma_k(a) >= k g by Loomis-Whitney. If u < 10
then M <= a < 10 g. Let u >= 10. Slice along the direction 1 with
|pi_{-1} Q| = M: a_s <= M, and
  Delta(Q) >= M + sum_s sigma_{k-1}(a_s) - sigma_k(a).
Put p = ceil(g) <= 2g. CUTTING CLAIM: an optimal set of size A > p in N^(k-1) can
be cut into two sets of at most 0.63 A points, increasing U by at most 1.24 A/u.
Let B = (s+1)^i s^(k-1-i) be the largest mixed box size with B <= A. Then
A < B(s+1)/s and s + 1 > A^(1/(k-1)) >= u >= 10. As sigma is monotone, the smallest
projection of the set is at most sigma_{k-1}(A)/(k-1) <= B(s+1)/s^2
<= A (s+1)/s^2 <= 1.24 A/u, using ((s+1)/s)^2 <= 1.24 for s >= 9. Let c be its
direction. Every layer orthogonal to c has at most that many points, at most
0.124 A. So some hyperplane orthogonal to c leaves at most 0.63 A on each side.
Cutting there only affects the projection along c, by at most its size.
Now cut the parts a_s repeatedly, replacing each piece by an optimal set, until
all are <= p. Each round costs at most 1.24 a/u = 1.24 g in total. With
lambda = M/g, at most 1 + log(lambda)/log(1/0.63) <= 1 + 1.51 log2(lambda) rounds
are needed. By (I3) the final parts satisfy p + sum sigma_{k-1} >= sigma_k(a), so
  Delta(Q) >= M - p - 1.24 g (1 + 1.51 log2 lambda)
           >= g (lambda - 3.24 - 1.88 log2 lambda),
which is >= lambda g/2 = M/2 for lambda >= 24. If lambda < 24, M < 24 g. []

LEMMA 8 (one line, true deficit). k' >= 2, A in N^k', |A| = a. For each q,
b_q <= 3 + 8 a^(1/k') + 8 delta_q.
Proof. Merge as in Lemma 2 of all-k-telescoping.md; b' parts remain, any two with
sum > N := P_q, and h = N + sum sigma_{k'-1}(parts) - sigma_k'(a) <= delta_q - |D|.
Assume b' >= 4. Pair up the parts and merge each pair. The new parts are <= 2N,
so (I3) with 2N gives h >= (total gain) - N. All but one part exceed N/2, so at
least (b'-3)/2 pairs have both parts > N/2, and by Lemma 1 there each gains at
least sigma_{k'-1}(x)/(k'-1) >= (N/2)^((k'-2)/(k'-1)) = N/(2w),
w = (N/2)^(1/(k'-1)). So h >= (b'-3) N/(4w) - N.
If b' - 3 >= 8w then h >= (b'-3) N/(8w) >= (b'-3)/8, since w <= N for N >= 1.
If b' - 3 < 8w, then (summing over all pairs of parts) a > b' N/2 = b' w^(k'-1) >= 8 ((b'-3)/8)^k', so
b' <= 3 + 8 a^(1/k'). Add |D|. []

LEMMA 9 (long lines). Let k = K-1 >= 2, R > 2^K, P in N^k with |P| <= R, and T_c the
largest number of points of P on a line in direction c. Then
Lambda := sum_c (T_c - 1) <= 44 (sqrt R + Delta(P)).
Proof. Fix a longest line l_c in each direction. Let H be a set of directions.
Slice P along the first c in H; every other chosen line lies in one slice.
Continue in each slice containing chosen lines of H (they may differ), using each
direction of H once and cutting each piece at most once. l_c is then a line of a piece of dimension k' >= k - |H| + 1, cut along c,
so |l_c| <= 3 + 8 R^(1/k') + 8 delta, and the deltas used are distinct terms of
the decomposition of Delta(P). So
  sum_{c in H} (|l_c| - 1) <= |H| (2 + 8 R^(1/k')) + 8 Delta(P).
k <= 4: use H = {c} for each c: Lambda <= k (2 + 8 R^(1/k)) + 8k Delta(P)
  <= 44 sqrt R + 32 Delta(P).
k >= 5: use two halves H of at most ceil(k/2) directions, so k' >= k/2:
  Lambda <= k (2 + 8 R^(2/k)) + 16 Delta(P) <= 10 k R^(2/k) + 16 Delta(P), and
  k R^(2/k - 1/2) <= k 2^(2 - k/2) < 3.6 since R >= 2^k. []

PROPOSITION 10. Let K >= 3, R > 2^K, E = Delta(S), and y_q >= R/8. Then
L_q <= 2115 R + 4224 (E^2 - sum_s Delta(Q_s)^2).
Proof. Let E_s = Delta(Q_s), k = K-1, and D from Lemma 2 of all-k-telescoping.md:
sum_D sigma_k(a_s)/k <= delta_q, b' P_q < 2R. So
  L_q < R + sum_D (a_s + |boundary Q_s|).
Let s0 have the largest E_s. If s0 is in D its term is at most P_q <= R. The other
a_s sum to at most R. The boundary of Q_s in G[P] lies on the lines of P that
meet Q_s, so |boundary Q_s| <= sum_c |pi_{-c} Q_s| (T_c - 1) <= M(Q_s) Lambda.
By Lemma 7, sum over D minus s0 of M(Q_s) <= 24 (delta_q + e1), where e1 is the sum
of E_s over s != s0. By Lemma 9 and (C), Lambda <= 44 (sqrt R + E). So
  L_q <= 3R + 1056 (sqrt R + E)(delta_q + e1).
delta_q + e1 <= E by (I2). If E < sqrt R, the product is at most 2R. If
E >= sqrt R, it is at most 2E (delta_q + e1). Finally E_s <= E/2 for s != s0, so
  E^2 - sum_s E_s^2 = delta_q E + sum_s E_s (E - E_s) >= delta_q E + e1 E/2,
and 2E (delta_q + e1) <= 4 (E^2 - sum_s E_s^2). []

PROOF OF THEOREM 1. Induction on K. K <= 2 is above. If R <= 2^K use Theorem 6. If
R > 2^K and every y_q < R/8, X <= 64 Delta^2 by Lemma 1(b). Otherwise use
Proposition 10 with 2115 R <= 16920 drop_q, and the theorem for the slices. QED
```

## 5. The slope

```text
Let d be a feasible defect below the maximum and Delta = D_max - d >= 1. If
X <= mu Delta for all such sets then mu*(K, R) <= ceil(mu), as C_max >= 0.
(a) R <= 3 * 2^(K-1). If Delta <= R, X/Delta <= R (24 log2 Delta + 42)/Delta + 12 Delta
    <= 42 R + 12 R, since (24 log2 x + 42)/x <= 42 for integers x >= 1. If
    Delta > R, X/Delta <= R^2/Delta < R.
(b) All R >= 2 (R = 1 has only Delta = 0). If Delta <= R, X/Delta <= C (CL(R) + R) <= 2C CL(R)
    (R >= 2). If Delta > R, X/Delta < R. If Delta >= log2 R then
    CL(R) <= 2 R Delta, so X/Delta <= 3C R for Delta <= R.
(c) R words, pairwise different in both coordinates 1 and 2 (disjoint symbols)
    and constant elsewhere: defect 0, X = R^2 - R. At defect 0 the definition
    gives R^2 - R <= C_max + mu* D_max, with C_max <= R - 1 and
    D_max <= min(K R, f(R)) <= R min(K, log2(R)/2). []
```

## 6. Large deficits: the order R / log2 R

Hand proof; paper2 `06a-uniform-slope.tex` has the same text with details. pc(i)
= number of ones of i, so f(m) = sum\_{i<m} pc(i).

```text
LEMMA 11 (stacking). For x_0 >= x_1 >= ... >= x_N >= 1,
  f(sum x_i) >= sum f(x_i) + sum_i pc(i) x_i >= sum f(x_i) + f(N + 1).
So delta*_q >= f(b_q) - b_q + 1.
Proof. Layer i (index i in binary in extra coordinates) holds the first x_i
points of the binary order. Layer i is matched to the pc(i) layers i' < i that
clear one bit of i, by x_i edges (initial segments are nested). For delta*:
P_q >= x_0, so delta*_q >= sum_{i>=1} (pc(i) - 1) x_i >= f(b) - b + 1. []

LEMMA 12 (sharp degree). p = |P| >= 2, d = ceil(log2 p), a = 2d + 1, z of
degree g in G[P]. Then
  D*(P) >= (g/2) log2(g/a) - 1.21 g - 0.21 a,
  g <= 64 a + 8 D*(P) / log2(2 + D*(P)/a).
Proof. Slice as in Lemma 4; b_i slices at step i, n_i = |A_i|, g <= sum(b_i-1).
A step is a drop if ceil(log2 n) falls: at most d drops, so at most d + 1 runs
of steps inside one scale n = 2^m + r, 1 <= r <= 2^m. In a run, P' >= n_i and
(F2) give delta*_i >= f(r_{i-1}) - f(r_i) - sum_s f(y_{i,s}); the sum over the
run telescopes, and Lemma 11 (parts r_end and the N pieces cut off) gives
>= f(N + 1). A drop has delta*_i >= f(b_i) - b_i + 1 (Lemma 11). So at most a
groups with counts m_G, sum >= g, and D* >= sum (f(m_G + 1) - m_G); use (F3)
and convexity of x log x. For g >= 64 a: D* >= (g/4) log2(g/a), then invert
u log2 u <= v as u <= 2v / log2 v. []

PROPOSITION 13 (heavy paths). All K, S, R >= 2, h(x) = x / log2(2 + x/a):
  X(S) <= R d (128 d + 65) + 8 R sum_{j=0}^{d-1} h(D*(S) / 2^j).
Proof. Slice T along any q with >= 2 slices, T' a largest slice,
y = |T| - |T'|. The boundary of T' in G[P] has <= y points, any other slice
Q_s has <= a_s maxdeg G[P]; Lemma 12 and (C) bound maxdeg by
64 a + 8 h(D*(T)). Follow the largest slice (heavy path) to one point; the
other slices start new paths (roots). Along a path y sums to |root| - 1 and D*
does not grow. Roots of generation j are disjoint, have <= R/2^j points, and
their D* sum to <= D*(S). h is concave (sign of h'' = sign of
2x - (4 + x) ln(2 + x) < 0, x = D/a), so Jensen with weights |root| gives
<= R h(D*(S)/2^j) per generation. []

THEOREM 14. If D* = D*(S) >= 16 a:
  X(S) <= R d (128 d + 65) + 48 R D* / log2(D*/a).
If R <= 3 * 2^(K-1) and Delta >= 1:
  X(S) <= R (24 log2 Delta + 42) + 289 R Delta / d.
Proof. Split the sum of Proposition 13 at 2^j = sqrt(D*/a): 4 D*/log2(D*/a)
plus 2 sqrt(a D*) <= 2 D*/log2(D*/a). Second bound: Delta = D* here. If
Delta <= R/d use Theorem 2. If Delta > R/d and d <= 17, X <= R^2 < d R Delta.
If d >= 18 then R > 2^(d-1) >= d^4, Delta > d^3 >= 16 a,
log2(Delta/a) >= d/3, and R d^2 <= 0.81 R Delta / d. []

COROLLARY 15. For 2 <= R <= 3 * 2^(K-1): every defect D' with
Delta' = Dmax - D' >= d^2 has collision count <= C_max + 334 R Delta' / d.
(48 log2 d + 42 <= 45 d.) Here mu* >= R / log2 R (R >= 4), so the order
R / log2 R holds at all deficits Delta' >= ceil(log2 R)^2.
```

## 7. Small deficits: the order R / log R in the ternary range

Full proof: `paper2/sections/06a-uniform-slope.tex`, paragraph "Small deficits".
By hand, not in Lean.

```text
For n = 2^r + b, 0 <= b <= 2^r: xi(n) = r b - 2 f(b), and
XI(k, n) = xi(n) - max(0, n - 2^k). XI(K, R) = Xi(K, R) = C_max(K, R) for
R <= 3 * 2^(K-1). G(x, y) = f(x+y) - f(x) - f(y) - min(x, y) >= 0.
d = ceil(log2 R), D* = D*(S).

LEMMA 16 (two parts). y <= x, 2^s <= x < 2^(s+1), u = x - 2^s.
  (a) y <= 2^s: G >= min(u, y) if u + y <= 2^s, and
      G >= min(2^(s+1) - x, 2^s - y) if u + y >= 2^s.
  (b) v = max(0, 2^s - y) <= 2^(s-1):
      XI(k-1, x) + XI(k-1, y) + x - y <= XI(k, x+y) + 2 G(x, y) + v.
LEMMA 17 (parts). Slice sizes x0 >= x1 >= ..., t = delta*_q: P_q <= x0 + t,
  sum_{i>=3} x_i <= 2t, G(x0, x1) <= t; if x2 > t then x0 - x1 <= t and
  x0 + x1 is within 2t of a power of two.
LEMMA 18 (slice in its projection). For Q in P and any r >= 0, with
  W_r(P) = sum_v max(0, deg v - r):
  X(Q) + |bd Q in P| <= X(P) + W_r(P) + r|Q| - 2 f(|Q|) + 2 D*(Q).
LEMMA 19 (near powers of two). |P| = 2^r + h:
  X(P) + W_r(P) <= 4200 d (d + D*) (|h| + 6 D*(P)).
THEOREM 20. All K, S, R >= 2:  X(S) <= XI(K, R) + 74000 d (d + D*) D*.
COROLLARY 21. 2 <= R <= 3 * 2^(K-1):  mu*(K, R) <= 1350 R / ceil(log2 R).
```

Idea. Slice along q with y_q >= R/8 (possible unless D* >= 0.29 R). If D* is
small against n, Lemmas 16 and 17 leave three shapes. Two slices in the same
dyadic scale: recurse, and Lemma 16(b) makes the XI terms telescope up to O(d
t). Largest slice within t of a power of two: Q_0 and P are near-cubes, so Lemma
19 bounds them and Lemma 18 gives xi(n) for the second slice. Three slices, the
two largest near 2^(j-1): the same, and the smaller degree j - 1 gives the term
-(n - 2^K). Lemma 19 is proved by the same slicing, where the sum of |h| over
the pieces grows by at most 5t per step. Corollary 21 uses 54 R for d <= 25,
Theorem 20 for d >= 26 and D* < d^2, and Corollary 15 for D* >= d^2.

## 8. Above the ternary range: what is proved

For R > 3 \* 2^(K-1) we have log2 R > K, so the target is X(S) <= C R Delta / K.

**Corollary 22** (paper: Corollary `cor:uniform-slope`(f)). For K >= 2, every S
with K log2 K <= Delta <= R / K or Delta >= K R has X <= 43224 R Delta / K. For
Delta >= K R use X <= R^2. In the middle range, Theorem `thm:logfree-all` gives
X / Delta <= R (11000 log2 Delta + 17000) / Delta + 4224 Delta. The first term
decreases in Delta and is at most 39000 R / K at Delta = K log2 K, because log2
Delta <= 2 log2 K there. The second is at most 4224 R / K.

This leaves two ranges: 1 <= Delta < K log2 K and R / K < Delta < K R. Theorem
25 closes the second. Constants are not optimized.

**Lemma 23** (paper: `lem:u-blocks`). Let A in N^k have a points, k >= 2, and
let 1 <= p <= k - 1. Then b_q <= 2 \* 2^p + 32 \* 4^p a^(1/k) / p + 20 delta_q /
p.

Proof idea. Merge blocks of 2^p slices along a binary tree. If every slice has
at least y points, a block gains at least (p 2^p / 4) y^((k-2)/(k-1)). Let N =
|pi_q(A)|. Blocks of slices of size <= N / 2^p stay within the cap N, so the
gain is at most delta_q. Blocks of larger slices need the cap 2^p N. Comparing
the partition inequality at the caps N and 2^p N cancels sigma_k(a), so no
estimate of sigma_k(a) from above is needed.

**Lemma 24** (paper: `lem:u-long2`). For k >= 4, R >= 2^k and P in N^k with |P|
<= R, the longest lines satisfy sum_c (T_c - 1) <= 600 sqrt(R) + 2560 Delta(P) /
k. This is the proof of Lemma 9 with Lemma 23 and p = max(1, floor(k / 32)).

**Theorem 25** (paper: `thm:u-above`). For R > 3 \* 2^(K-1), X(S) <= 10^4
R^(3/2) + 170000 R Delta / K.

Proof idea. Cut recursively along coordinates with y_q >= |Q| / 8, so pieces at
depth j have at most (7/8)^j R points. Stop at depth K/2, when |Q| <= 3 \*
2^(d-1), or when every coordinate has a dominant slice. Until depth K/2 the
dimension is at least K/2, so Lemma 24 gives the factor 1/K. After that,
(7/8)^(K/2) <= 5.6 / K pays for it, with the bound 21300 R of Paper 2. No heavy
paths are needed.

**Corollary 26** (paper: Corollary `cor:uniform-slope`(g)). For K >= 2 and R >
3 \* 2^(K-1), every S with Delta >= K log2 K has X <= 207000 R Delta / K.

**Remark 27 (a sharp form of the box bound; not used above).** For all k, a >=
1, sigma_k(a) <= (3/2) k a^((k-1)/k). An earlier attempt at Lemma 23 estimated
sigma_k(a) by k (a^(1/k) + 1)^(k-1), which loses a factor exponential in k when
a^(1/k) < k. Lemma 23 avoids any upper estimate, but this one has no such loss.

```text
Let ratio(a) = sigma_k(a) / (k a^((k-1)/k)). k = 1 is trivial; let k >= 2.
a <= 2^k: sigma_k(a) <= ka - E(a) and E(a) >= (a/2) log2 a - 0.2076 a.
  With z = log2(a)/k in [0,1],
  ratio <= 2^z (1 - z/2) + 0.4152/k <= 1.062 + 0.208 < 1.5.
a >= 2^k: take consecutive closed boxes I <= a <= I', where
  I = (s+1)^i s^(k-i), 0 <= i < k, s >= 2, and I' = I (s+1)/s.
  At a closed box, with t = i/k,
  ratio = (1 - t/(s+1)) (1+1/s)^t <= (1 - t/(s+1)) (1 + t/s)
        = 1 + t(1-t)/(s(s+1)) <= 1 + 1/(4s(s+1)).
  sigma_k is nondecreasing, so ratio(a) <= ratio(I') (I'/a)^((k-1)/k).
  s >= 3: ratio(a) <= (49/48)(4/3) < 1.5.
  s = 2:  put a = (1+v) I, 0 <= v <= 1/2.
    v >= 1/24: ratio(a) <= (25/24) max(1, 1.5/(1+v)) <= 1.5.
    v <  1/24: sigma_k(a) = sigma_k(I) + sigma_{k-1}(vI) <= sigma_k(I) + kvI,
      so ratio(a) <= 25/24 + v I^(1/k) <= 25/24 + 3/24 < 1.5.
```

One window remains: **1 <= Delta < K log2 K.** It needs a comparison with
C_max(K, R) itself. Nothing run so far bears on it. Products T x [v]^a of
optimal shapes with one point added cannot show a gap: by Theorem `thm:cmax`,
v^a X(T) <= tau_K(R), and tau_K(R + 1) >= tau_K(R) - (K - 1).

## Numerical checks

`uniform_slope` found no failures on every subset of 3x3x2, 2x2x2x2, 4x4, 5x3
and 4x2x2 and about 19,000 random sets with K <= 20. This tests sections 0-3.

Section 4 has its own modes, also without failures:

- `sec4 K n seed`: 12,439 random sets with 3 <= K <= 8 and R > 2^K (long boxes,
  thinned boxes, two boxes, spikes in several directions). Lemma 7 was checked
  on the sets and their projections, 14,799 times with a >= 10^k (k = 2, 3),
  Lemma 9 for k = 2, ..., 7, and Proposition 10 on 48,519 slices.
- Section 6 (U9-U12 in every `box` and `rand` run, and `stack 40`): the run and
  drop inequalities in the proof of Lemma 12, both bounds of Lemma 12, the
  heavy-slice step of Proposition 13, and both bounds of Theorem 14. No failures
  on every subset of 3x3x2, 2x2x2x2, 4x4, 5x3, 4x2x2 and 20,000 random sets with
  K <= 20; `stack 40` checks Lemma 11 on 215,307 partitions. With all constants
  set to 1, X / (R d + R D\* / log2(2 + D\*/d)) was at most 0.85.
- Section 7 (U14-U16 in every `box` and `rand` run, `stable N`, `small`): Lemma
  16 for all y <= x <= 2000, Lemma 17 on 540,634 partitions, Lemmas 18 and 19
  and Theorem 20 on the sets above, and Theorem 20 on 115,900 sets from a local
  search for large (X - XI)/D\* at small D\* (K = 4, 6, 8, 9; R <= 400). No
  failures. With the stated constants, Lemma 19 and Theorem 20 with D\* >= 1
  cannot realistically fail at these sizes. The informative parts are Lemmas
  16-18, the case D\* = 0, and the ratios with constants 1. (X + W_r) / (d(|h| +
  6 D\*)) was at most 2. X - XI <= D\*(d + D\*) held in every case, with
  equality for some sets. The largest (X - XI) d / (D\* R) in that search fell
  from 2.4 at d = 3 to 0.07 at d = 9.
- U13 checks X <= R(11000 log2 Delta + 17000) + 4224 Delta^2 (paper: Theorem
  `thm:logfree-all`) on the same sets. The stated constants make this trivial at
  these sizes; with constants 1 the ratio X / (R(log2 Delta + 1) + Delta^2) was
  at most 1.
- `arith 200000` also checks Remark 27 for k <= 12 and a <= 200,000: no
  failures, largest ratio 1.1547 at k = 2, a = 3.
- Window 1 <= Delta < K log2 K above the ternary range: `window K 200 400 K`
  (local search from cube-order boxes) gave max (X - X0) K / (R Delta) of 1.15,
  1.18, 1.05 for K = 3, 4, 5, where X0 is the largest X found at Delta = 0. For
  K = 6 it reached no set in the window. Exact C*max from `cmax_exact table` (K
  = 3, R <= 85; K = 4, R <= 64; K = 5, R <= 51): C_max K / R <= 1.27. So at
  these sizes C_max(K, R) is itself of order R / K. In the ternary range the
  same table gives max C_max / R = 0.45 (K = 4) and 0.48 (K = 5), so C_max K / R
  grows with K there. Optimal sets above the ternary range are a closed box I
  plus a shell x <= I / s with sigma_K(I + x) = sigma_K(I) + sigma*(K-1)(x), and
  the shell can carry C_max(K - 1, x). This suggests C_max(K, R) of order R for
  large K. Then the window needs a genuine stability theorem, X - C_max <= C R
  Delta / K, the analogue of Theorem 20 for the box-plus-shell structure.
- `cut 2000000`: the cutting claim in Lemma 7, up to dimension 6, for sizes up
  to 2,000,000, and the bound of Lemma 7 for slice sizes M, ..., M, rest.

- Section 8: `blocks 200000 200000 1` checks Lemma 23 on 1,594,653 pairs of a
  list of slice sizes and a value p, k <= 16 (equal sizes, singletons with one
  large slice, sizes just above N / 2^p, geometric, random) and the gain of a
  block on 928,754. No failures; the gain was at least twice the bound, and with
  constants 1 the ratio of b to the count bound was at most 1.24.
  `sec4 K 1000 7` for K = 5, ..., 8 checks Lemma 24 on 25,144 projections, all
  with p = 1; with constants 1 the ratio was at most 2.09. Theorem 25 was not
  tested.

These tests are weak because the constants are generous: the left side of
Proposition 10 was at most 10^-4 of the right. With both constants replaced by 1
the largest ratio was 0.277. So they would expose a wrong exponent or a missing
term, not a small slip in a constant.

## What this settles and what it does not

- **Dimension-uniform R log R.** Theorem 1 is the K-uniform O(R log R + Delta^2)
  estimate asked for in the first problem of
  `paper2/sections/07-open-problems.tex`. The constant there (4/3 for 2X) is
  still only a conjecture; C = 16920 was not optimized.
- **Slope.** For R <= 3 \* 2^(K-1) the upper bound mu\* = O(R) holds with a
  constant independent of K. For larger R it is proved with an extra log R,
  which is needed only for deficits below log2 R.
- **Logarithm.** Removed for all R in Paper 2 (see the note at the top).
- **Still open.** The sharper candidate O(R / min(K, log2 R)). By Corollary 3(c)
  it would be best possible up to a constant factor. For R <= 3 \* 2^(K-1) it is
  proved (sections 6 and 7). For larger R it is proved for Delta >= K log2 K
  (section 8); smaller deficits remain.
- **C_max.** C_max(K, R) < R for all K and R (`collisionMax_top_lt`), and at
  most the face of the largest closed box <= R. For R <= 3 \* 2^(K-1), 2R/3 is
  better.
- **Lean.** Formalized: Lemma 1's dominated cases, Theorem 6, the ternary-range
  theorem (Theorem 2), Corollary 3(a), the range in (S2), the C_max bound above,
  (I1), (I2), (I4), the `K = 2` and `R <= 2^K` base branches of Theorem 1,
  Loomis--Whitney for arrangements, Lemma 1 (gain) for the true `sigma`,
  ordinary-deficit compression, Lemma 2 (true-deficit merging), Lemma 7
  (including the cutting claim), Lemma 8 (true-deficit slice count), Lemma 9
  (long lines), Proposition 10 (large slice boundary), the `R > 2^K` induction
  assembly of Theorem 1 (`KUniformSection4Assembly.lean`), `thm:logfree-all`,
  and the final `mu*(K,R) <= 21300 R` bound (`KUniformSection4LogFreeAll.lean`).
