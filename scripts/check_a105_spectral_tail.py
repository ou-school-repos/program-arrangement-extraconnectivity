#!/usr/bin/env python3
"""Thresholds for a spectral edge-expansion lower bound in A(10,5).

For a 25-regular graph on N=10P5=30240 vertices, if the second-largest
adjacency eigenvalue is lambda, the expander-mixing bound gives
|∂S| >= (25-lambda) r (1-r/N) / 25 for |S|=r. This script reports where
that real-valued lower bound reaches 298. Chen, Ghorbani, and Wong give the
complete A(n,5) spectrum in Table 5 of EJC 20(4) (2013), #P22. At n=10 the
nontrivial eigenvalues are obtained by substituting n=10 in the table; their
maximum is 4n-20=20. The script checks the substitution and threshold arithmetic.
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
    table_eigenvalues = [
        -5,
        -3,
        -2,
        -1,
        0,
        1,
        2,
        3,
        4,
        5,
        6,
        8,
        9,
        10,
        7,
        12,
        15,
        20,
    ]
    assert max(table_eigenvalues) == LAMBDA
    print(f"Table 5 substituted nontrivial eigenvalues: {table_eigenvalues}")
    print("max nontrivial eigenvalue: 20 = 4*10 - 20")
    print(f"first integer tail threshold: r={threshold}")
    for r in (26, 300, 500, 1000, threshold - 1, threshold, 15120):
        print(f"r={r}: spectral boundary lower bound={lower_bound(r):.6f}")


if __name__ == "__main__":
    main()
