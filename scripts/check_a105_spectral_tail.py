#!/usr/bin/env python3
"""Thresholds for a spectral edge-expansion lower bound in A(10,5).

For a 25-regular graph on N=10P5=30240 vertices, if the second-largest
adjacency eigenvalue is lambda, the expander-mixing bound gives
|∂S| >= (25-lambda) r (1-r/N) / 25 for |S|=r. This script reports where
that real-valued lower bound reaches 298. Chen, Ghorbani, and Wong give the
complete A(n,5) spectrum in Table 5 of EJC 20(4) (2013), #P22. At n=10 the
nontrivial eigenvalues are obtained by substituting n=10 in the eigenvalue
expressions of Table 5; their maximum is 4n-20=20. The expressions below are
transcribed from Table 5 and evaluated at n=10; the script checks that the
trivial eigenvalue is the degree 25 and that the largest nontrivial one
equals LAMBDA, plus the threshold arithmetic.
"""

from math import ceil

N = 30240
DEGREE = 25
TARGET = 298
LAMBDA = 20  # Table 5: max nontrivial eigenvalue at n=10


def lower_bound(r: int, lam: float = LAMBDA) -> float:
    return (DEGREE - lam) * r * (1 - r / N) / DEGREE


def main() -> None:
    # Solve (d-lambda) r(1-r/N)/d >= target. The smaller root is the
    # relevant threshold on 0 <= r <= N/2.
    a = 1 / N
    b = -1
    c = TARGET * DEGREE / (DEGREE - LAMBDA)
    disc = b * b - 4 * a * c
    threshold = ceil((-b - disc**0.5) / (2 * a))
    print(f"N={N} degree={DEGREE} lambda={LAMBDA} target={TARGET}")
    # Eigenvalue expressions a*n + b transcribed from Table 5 of Chen,
    # Ghorbani, and Wong, EJC 20(4) (2013), #P22.
    table5_forms = [
        (0, -5),
        (1, -13),
        (1, -12),
        (1, -11),
        (1, -10),
        (1, -9),
        (1, -8),
        (1, -7),
        (1, -6),
        (1, -5),
        (2, -19),
        (2, -17),
        (2, -15),
        (2, -14),
        (2, -12),
        (2, -11),
        (2, -10),
        (3, -23),
        (3, -20),
        (3, -18),
        (3, -15),
        (4, -25),
        (4, -20),
        (5, -25),
    ]
    all_eigenvalues = [a * 10 + b for a, b in table5_forms]
    assert max(all_eigenvalues) == DEGREE
    table_eigenvalues = sorted(set(v for v in all_eigenvalues if v != DEGREE))
    assert max(table_eigenvalues) == LAMBDA == 4 * 10 - 20
    print(f"Table 5 substituted nontrivial eigenvalues: {table_eigenvalues}")
    print("max nontrivial eigenvalue: 20 = 4*10 - 20")
    print(f"first integer tail threshold: r={threshold}")
    for r in (26, 300, 500, 1000, threshold - 1, threshold, 15120):
        print(f"r={r}: spectral boundary lower bound={lower_bound(r):.6f}")


if __name__ == "__main__":
    main()
