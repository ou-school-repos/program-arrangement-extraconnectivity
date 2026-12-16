#!/usr/bin/env python3
"""Thresholds for a spectral edge-expansion lower bound in A(10,5).

For a 25-regular graph on N=10P5=30240 vertices, if the second-largest
adjacency eigenvalue is at most lambda, the expander-mixing bound gives
|∂S| >= (25-lambda) r (1-r/N) / 25 for |S|=r. This script reports where
that real-valued lower bound reaches 298. It is arithmetic only: it does not
certify the eigenvalue bound or the graph boundary profile.
"""
from math import ceil

N = 30240
DEGREE = 25
TARGET = 298
LAMBDA = 20  # numerical value reported by sparse eigensolver; not certified here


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
    print(f"first integer tail threshold: r={threshold}")
    for r in (26, 300, 500, 1000, threshold - 1, threshold, 15120):
        print(f"r={r}: spectral boundary lower bound={lower_bound(r):.6f}")


if __name__ == "__main__":
    main()
