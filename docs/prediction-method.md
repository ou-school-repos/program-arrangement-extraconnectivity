# Prediction Method: Hamming Ball Construction

## Overview

For large R, the exhaustive search becomes impractical (~72 sec for R=9, ~69
minutes for R=10). The **predictor** (`predict.cpp`) bypasses the search
entirely by constructing an explicit candidate vertex set directly.

## The Topological Phase Transition (Embedding Condition)

A critical constraint in the Arrangement Graph $A(n,k)$ is that each permutation
of $k$ elements must contain unique symbols from the set {1, ..., n}.

To form a $d$-dimensional hypercube (size $R=2^d$), we start with a base vertex
and flip $d$ distinct positions. Each flip must introduce a **fresh symbol** to
avoid internal collisions. Therefore, the Hamming ball construction is available
in $A(n,k)$ when:

$$
n-k \ge \lceil\log_2 R\rceil
\quad\text{and}\quad
k \ge \lceil\log_2 R\rceil.
$$

If this alphabet constraint is violated, the perfect hypercube cannot exist, and
the graph enters a different connectivity regime.

## Key Insight: A000788 and the Hamming Ball

The conditional minimum-boundary formula has the form:

```text
(Rk − E(R)) · (n−k) − C(R)
```

where:

- **E(R) = A000788(R)** = cumulative popcount =
  $\sum_{x=0}^{R-1} \text{popcount}(x)$
- **C(R)** = the symbol collision constant.

### The Analytical Formula for C(R)

If the coefficient $E(R)$ is governed by the $1$s in binary representation, the
constant $C(R)$ is governed by the $0$s. Let $L(x)$ be the bit-length of $x$
(e.g., $L(5) = \lceil \log_2(5+1) \rceil = 3$). The exact constant for $R$
vertices is:

$$ C(R) = (R - 1) + \sum\_{x=1}^{R-1} L(x) - \text{A000788}(R) $$

This matches all searched values for $R=2..9$ exactly.

## Why the Hamming Ball?

The lexicographic Hamming Ball is a constructive candidate. Harper's theorem
does not by itself transfer to the arrangement graph, and the boundary theorem
remains conditional on the explicit restricted lower-bound hypothesis. No
uniqueness claim is made here.

Example for R=8 (perfect 3-cube, d=3):

```text
v₀ = ABCDEFGH  (binary 000)
v₁ = IBCDEFGH  (binary 001 — position 0 flipped)
v₂ = AJCDEFGH  (binary 010 — position 1 flipped)
v₃ = IJCDEFGH  (binary 011 — positions 0,1 flipped)
v₄ = ABKDEFGH  (binary 100 — position 2 flipped)
v₅ = IBKDEFGH  (binary 101 — positions 0,2 flipped)
v₆ = AJKDEFGH  (binary 110 — positions 1,2 flipped)
v₇ = IJKDEFGH  (binary 111 — positions 0,1,2 flipped)
```

## Complexity Analysis

### Predictor: O(R⁴)

1. **Build Hamming ball**: $O(R \log R)$
2. **Anonymous coefficient**: $O(R \cdot R \cdot R) = O(R^3)$
3. **Named neighbors**: $O(R \cdot R \cdot 2R \cdot R) = O(R^4)$, with an extra
   $\log R$ for sorting vertices of capacity $K=\Theta(R)$

Total: **$O(R^4 \log R)$** — verified to run in microseconds for $R \le 32$.

### Exhaustive search: Ω(R^(R-2))

The search is bounded by Cayley's formula for labeled trees.

- R=9: ~8 min
- R=10: ~7 hours
- R=12: ~4 years
- R=15: ~3 million years

This gap explains the predictor's computational advantage; it does not prove
global optimality in the arrangement graph without the explicit restricted
lower-bound hypothesis.
