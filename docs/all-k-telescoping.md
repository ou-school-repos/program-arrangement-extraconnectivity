# The telescoping theorem for every K, by merging slices

Math is fenced as text so the formatter cannot change signs. Numerical checks:
`src/merge_lemma.cpp` (not used in the proof).

```text
THEOREM T(K). For every K >= 1 there is a constant C_K such that every finite
S in A(n, K), any n, |S| = R >= 1, satisfies

    2 X(S) <= 2 CL(R) + C_K Delta(S)^2,     CL(R) = R ceil(log2 R).

The proof below is by hand and uses no scan. C_K is explicit in principle but
very large (see "What this does not give").

SUPERSEDED: k-uniform-slope.md proves the same bound with one explicit constant
for all K. Lemmas 1-2 and Proposition R below are still used or of interest.

NOTATION. As in k4-averaged-inequality.md, for general K. For a coordinate q:
Q_s the slices, a_s = |Q_s| >= 1, b_q their number, P_q = |pi_{-q} S|,
U = sum_c P_c, E = Delta(S) = U - sigma_K(R) >= 0,
delta_q = P_q + sum_s sigma_{K-1}(a_s) - sigma_K(R),
L_q = sum_s |boundary of Q_s in G[P]|, P = pi_{-q} S,
drop_q = CL(R) - sum_s CL(a_s), d = ceil(log2 R).
q is LIGHT if every a_s <= 2^(d-1), HEAVY otherwise.

KNOWN INPUTS.
(I1) Optimal sets are nested: there are sets I_1 ⊂ I_2 ⊂ ... in N^k, |I_a| = a,
     with sum_c |pi_{-c} I_a| = sigma_k(a), sigma_k the minimum over all a-point
     sets (Lev-Rudnev; cube order). For a <= 2^k, I_a lies in {0,1}^k.
(I2) E = delta_q + sum_s Delta(Q_s) (`sigma_deficit_decomposition`). With (I3),
     0 <= delta_q <= E.
(I3) If a_1 + ... + a_b = R and all a_s <= P then
     P + sum_s sigma_{K-1}(a_s) >= sigma_K(R).
     Proof: stack I_{a_1}, ..., I_{a_b} as slices. Projecting along the
     stacking direction gives I_{max a_s}, of size <= P. []
(I4) X(S) = sum_s X(Q_s) + L_q (`cross_collisions_slice_recurrence`, any K).
     The Lean statement slices along the last coordinate; permuting coordinates
     is an automorphism of A(n, K) preserving X, U and sigma_K, so any q may be
     used. Its boundary-in-pool count is at most the Hamming-graph L_q here,
     and only that upper bound is used.
(I5) If q is light, drop_q >= R: CL(a_s) <= a_s (d-1).
(I6) Theorem H(K): sum_c delta_c >= E - g, g = (K-1)(sigma_K - K R^((K-1)/K)).
     Proved for K >= 3 in k3-case-a-lemma.md. For K = 2, sigma_1 = 1 gives
     delta_c = P_c + b_c - sigma_2 = E for both c, so it holds trivially.
```

## 1. The merging lemma

```text
LEMMA 1 (gain). For 1 <= a' <= a:
    sigma_k(a) + sigma_k(a') - sigma_k(a + a') >= sigma_k(a')/k > 0.
Proof. I_{a'} ⊂ I_a. Pick the direction c with |pi_{-c} I_{a'}| largest, so at
least sigma_k(a')/k. Put a copy of I_{a'} next to I_a, translated along c to be
disjoint. The union has a + a' points; its projection along c is pi_{-c} I_a
alone, and every other projection has at most the sum of the two sizes. []

LEMMA 2 (merging). Fix q. There is a set D of slices such that
  (a) sum_{s in D} sigma_{K-1}(a_s) <= (K-1) delta_q, and |D| <= delta_q;
  (b) b' = b_q - |D| satisfies b' P_q < 2R.
In particular delta_q = 0 gives D empty and b_q P_q < 2R.
Proof. Start with the parts a_s, each represented by its own slice. While two
parts have sum <= P_q, replace them by their sum, keep the representative of the
larger one, and put the representative of the smaller one in D. All parts stay
<= P_q, so by (I3) P_q + sum sigma_{K-1}(parts) never drops below sigma_K(R);
hence the total decrease is at most delta_q. By Lemma 1 a merge whose smaller
part is x decreases the sum by at least sigma_{K-1}(x)/(K-1), and by at least 1
since it is a positive integer. A representative's slice is no larger than its
part, and sigma_{K-1} is monotone, so (a) follows.
At the end b' parts remain. If b' = 1 then R <= P_q, so P_q = R and b' P_q = R.
If b' >= 2, any two parts sum to more than P_q; adding over all pairs,
(b'-1) R > P_q b'(b'-1)/2. []

LEMMA 3 (pool bound with defect). Let beta = max_{c != q} b_c. Then
    L_q < R                                  if delta_q = 0,
    L_q < R + beta (E + (K-2) delta_q)       always.
Proof. For s not in D use |boundary Q_s| <= P_q - a_s; the sum is
b' P_q - R + sum_D a_s < R + sum_D a_s. For s in D, Q_s together with its
boundary lies on the lines of P that meet Q_s. In direction c there are
|pi_{-c} Q_s| of them, each with at most b_c points of P. So
a_s + |boundary Q_s| <= beta U(Q_s), U(Q_s) = sigma_{K-1}(a_s) + Delta(Q_s).
Summing over D: sum_D U(Q_s) <= (K-1) delta_q + (E - delta_q). []

LEMMA 4 (line lengths). For every c, b_c < 2R/P_c + delta_c. (Lemma 2.)
```

## 2. Rigid sets: every K, every R

```text
PROPOSITION R. Let R >= 2 and suppose delta_q = 0 for every q with b_q >= 2.
Then some q with b_q >= 2 has L_q <= drop_q.

Proof. Some q has b_q >= 2, since R <= prod_c b_c. If some such q is light, Lemma 3 and (I5) give L_q < R <= drop_q. So
suppose every q with b_q >= 2 is heavy, with largest slice
a_0 > 2^(d-1) >= R/2.
Step 1: b_q = 2. Otherwise two slices other than a_0 have sum <= R - a_0 < a_0
<= P_q; merging them gives delta_q >= 1 by Lemma 1 and (I3).
Step 2: so every b_c <= 2, and S lies in a copy of {0,1}^K. Let f(m) be the
maximum number of edges of an m-point set in a hypercube. By Harper,
  f(x + y) >= f(x) + f(y) + min(x, y),
  f(2^m + r) = m 2^(m-1) + f(r) + r   for 0 <= r <= 2^m.
For a <= 2^k, sigma_k(a) = k a - f(a): a set in {0,1}^k with e edges has
projection sum k a - e, which gives "<=", and I_a ⊂ {0,1}^k gives ">=".
Step 3: write m = d-1, R = 2^m + r, a_0 = 2^m + x, a_1 = r - x, x >= 1 and
a_1 >= 1. Since a_1 <= a_0 <= P_q <= prod_{c != q} b_c <= 2^(K-1) and R <= 2^K,
  0 = delta_q >= a_0 + (K-1) R - f(a_0) - f(a_1) - K R + f(R)
              = f(R) - f(a_0) - f(a_1) - a_1.
But f(R) = m 2^(m-1) + f(r) + r and
f(a_0) + f(a_1) + a_1 = m 2^(m-1) + f(x) + x + f(a_1) + a_1
                      = m 2^(m-1) + r + f(x) + f(a_1),
so the right side is f(r) - f(x) - f(a_1) >= min(x, a_1) >= 1. Contradiction. []
```

```text
COROLLARY (maximum defect). If Delta(S) = 0 then X(S) <= CL(R). So
C_max(K, R) <= R ceil(log2 R) for all K, R >= 1.
Proof. By (I2) and (I3), Delta(S) = 0 gives delta_q = 0 for every q and
Delta(Q_s) = 0 for every slice. Induct on K with Proposition R and (I4). []
```

For R ≤ 3·2^(K-1) the bound C_max ≤ 2R/3 is already known (Lean,
`three_mul_cross_collisions_le`), so the corollary is new only above that range.
There it improves on 2K(K-1)R exactly when ceil(log2 R) < 2K(K-1).

## 3. The step for large R

```text
Let K >= 2, u = R^(1/K), sigma = sigma_K(R), A = K 2^(K-1). Rounding up to a
cube and Loomis-Whitney give
    K u^(K-1) <= sigma <= K (u+1)^(K-1) <= A u^(K-1).
Put B_q = delta_q E. By (I2),
    Delta(S)^2 - sum_s Delta(Q_s)^2 >= E^2 - (E - delta_q)^2
                                     = delta_q (2E - delta_q) >= B_q.

PROPOSITION L. There are R_0(K) and c_K = K^2 + 7K such that for R >= R_0(K)
some q with b_q >= 2 or with L_q = 0 has L_q <= drop_q + c_K B_q.

HEAVY CASE: some q is heavy. Then P_q >= a_0 > R/2, so for u >= 4A
delta_q >= R/2 - A R/u >= R/4, and B_q >= delta_q^2 >= R^2/16. Trivially
L_q <= b_q P_q <= R^2 <= 16 B_q, and 16 <= c_K. (If b_q = 1 then L_q = 0 =
drop_q.)

LIGHT CASE: every q is light (so every b_q >= 2). Let kappa = 2R / min_c P_c,
delta_max = max_c delta_c, and J = {q : delta_q >= 1}. By Lemmas 3 and 4, and
E + (K-2) delta_q <= (K-1) E,

  sum_q L_q <= K R + (kappa + delta_max) |J| (K-1) E.

The delta_max part is <= K (K-1) delta_max E <= K(K-1) sum_q B_q. For
T = kappa |J| (K-1) E <= K (K-1) kappa E there are two cases.

(i) E >= sigma. Then U <= 2E. Let l = R/P_c with P_c minimal. Loomis-Whitney,
prod P >= R^(K-1), gives prod_{c' != c} P_{c'} >= R^(K-2) l >= l^(K-1) since
l <= R, so by AM-GM U >= (K-1) l. Hence kappa = 2l <= 4E/(K-1) and T <= 4 K E^2.
Also g <= (K-1) K ((u+1)^(K-1) - u^(K-1)) <= (K-1) K 2^(K-1) u^(K-2) <= sigma/2
(binomial theorem, u >= 1)
<= E/2 for u >= (K-1) 2^K, so (I6) gives sum_c delta_c >= E/2 and
sum_q B_q >= E^2/2. So T <= 8K sum_q B_q. With drop_q >= R,
  sum_q L_q <= sum_q (drop_q + (K(K-1) + 8K) B_q).

(ii) E < sigma. Then U < 2 sigma <= 2A u^(K-1). Loomis-Whitney and AM-GM on the
other K-1 projections give, with A' = 2A/(K-1),
  min P >= R^(K-1) / (U/(K-1))^(K-1) >= u^(K-1) / A'^(K-1),
so kappa <= 2 A'^(K-1) u and T <= K(K-1) A u^(K-1) * 2 A'^(K-1) u = C' R, where
C' = 2 K (K-1) A A'^(K-1) depends only on K.
Every slice has a_s <= P_q <= U <= 2A u^(K-1), and d >= K log2 u, so
  drop_q >= R (d - ceil(log2 max a_s)) >= R (log2 u - log2(4A)).
For log2 u >= log2(4A) + 1 + C'/K this gives sum_q drop_q >= K R + C' R, so
  sum_q L_q <= sum_q (drop_q + K(K-1) B_q).

In both cases some q satisfies the claim, as K(K-1) + 8K = K^2 + 7K. []
```

## 4. Small R, and assembly

```text
PROPOSITION S. For 2 <= R < R_0 some q has L_q <= drop_q + R_0^2 B_q.
Proof. If delta_q = 0 for every q with b_q >= 2, use Proposition R. Otherwise
take q with b_q >= 2 and delta_q >= 1. Then E >= delta_q >= 1, so B_q >= 1,
while L_q <= b_q P_q <= R^2 and drop_q >= 0. []

PROOF OF T(K). Induction on K. For K = 1, X = 0. For K >= 2 and R >= 2 take q
from Proposition L or S and c = max(c_K, R_0(K)^2). By (I4) and T(K-1) for the
slices (sets in A(n-1, K-1)),
  2 X(S) <= sum_s (2 CL(a_s) + C_{K-1} Delta(Q_s)^2) + 2 drop_q
            + 2c (Delta(S)^2 - sum_s Delta(Q_s)^2)
         <= 2 CL(R) + C_K Delta(S)^2,   C_K = max(C_{K-1}, 2c).
For R = 1 both sides are 0. QED
```

## What this changes

- **K = 3.** T(3) needs no scan. The scan for case B with a_0 <= 5418 is now
  needed only for the constant 60 in `k3-telescoping-assembly.md`.
- **K = 4.** T(4) holds. Obstructions 2 and 3 in `k4-averaged-inequality.md` are
  bypassed: Lemma 2 replaces the lower bound on the sum of sigma_3(a_s) by
  integer merges, and the quadratic defect term is charged to sum B_q.
- **Rigid sets.** Proposition R replaces Routes 13-14 (Theorem PB, Lemma F and
  its 24-row table) for delta = 0, and holds for every K and R.

## What this does not give

- **A usable constant.** C_K is at least R_0(K)^2, and R_0(K) from case (ii) is
  exponential in C', which is already in the millions at K = 4. In the sets
  tested by `merge_lemma` (K <= 6), the largest min_q (L_q - drop_q)/(delta_q E)
  was 0.5, so the true constant is probably small. That is numerical only.
- **Uniformity in K.** (Now done differently in `k-uniform-slope.md`.) C_K grows
  with K here, so this file does not solve the
  dimension-uniform slope problem in `paper2/sections/07-open-problems.tex`,
  which asks for constants independent of K. Paper 2 already has mu\* =
  Theta_K(R) for fixed K. What is uniform in K: Lemmas 1-4 and Proposition R.
  The losses are the kappa term in the light case, the heavy case at small R,
  and the factor K(K-1).
- **Lean.** Only (I1), (I2) and (I4) have Lean counterparts. Lemmas 1-4 and the
  propositions are hand proofs.

## Numerical checks

`merge_lemma` tests Lemma 1 for k <= 5 and a + a' <= 3000, and Lemmas 2-4 and
Proposition R on every subset of the boxes 3x3x2, 2x2x2x2, 4x2x2, 5x2x2 and 4x4
plus about 82,600 random sets with K = 2..6. No failures.
