#!/usr/bin/env python3
"""Exact edge-isoperimetric profile of A(n,2) against a row-filling order.

A(n,2) is the n x n grid without its diagonal; two cells are adjacent when they
share a row or a column. A set with row counts r and column counts c has
2(n-2)R + 2R - sum(r^2) - sum(c^2) boundary edges. The exact maximum of induced
edges is found by dynamic programming over column counts, one row at a time.
The order compared with it fills row after row, taking the fullest columns
first.
"""

import sys
from itertools import combinations

import numpy as np


def exact_induced(n: int) -> list[int]:
    """Largest number of induced edges for every size R."""
    shape = (n,) * n
    best = np.full(shape, -1, dtype=np.int32)
    best[(0,) * n] = 0
    for row in range(n):
        others = [col for col in range(n) if col != row]
        new = best.copy()
        for size in range(1, n):
            gain = size * (size - 1) // 2
            for cols in combinations(others, size):
                src = tuple(
                    slice(0, n - 1) if c in cols else slice(None) for c in range(n)
                )
                dst = tuple(slice(1, n) if c in cols else slice(None) for c in range(n))
                old = best[src]
                np.maximum(new[dst], np.where(old >= 0, old + gain, -1), out=new[dst])
        best = new
    counts = np.indices(shape, dtype=np.int8)
    total = sum(counts[c].astype(np.int32) for c in range(n))
    column_edges = sum(
        counts[c].astype(np.int32) * (counts[c] - 1) // 2 for c in range(n)
    )
    value = np.where(best >= 0, best + column_edges, -1)
    out = np.full(n * (n - 1) + 1, -1, dtype=np.int32)
    np.maximum.at(out, total.ravel(), value.ravel())
    return out.tolist()


def row_fill_induced(n: int) -> list[int]:
    columns = [0] * n
    edges, out = 0, [0]
    for row in range(n):
        order = sorted((c for c in range(n) if c != row), key=lambda c: -columns[c])
        for filled, col in enumerate(order):
            edges += filled + columns[col]
            columns[col] += 1
            out.append(edges)
    return out


def main() -> int:
    failures = 0
    for n in range(3, 8):
        exact = exact_induced(n)
        greedy = row_fill_induced(n)
        worse = [
            (r, exact[r], greedy[r]) for r in range(len(exact)) if exact[r] != greedy[r]
        ]
        failures += len(worse)
        boundary = [2 * (n - 2) * r - 2 * e for r, e in enumerate(exact)]
        # Small-set bound Theta(c) >= m c for c <= 2m, m = n - 2.
        low = [c for c in range(2 * (n - 2) + 1) if boundary[c] < (n - 2) * c]
        failures += len(low)
        print(f"n={n} sizes below the m*c bound: {low}")
        print(f"n={n} Theta={boundary[1:]}")
        print(f"n={n} sizes where row filling is not optimal (R, max, order): {worse}")
    return int(failures > 0)


if __name__ == "__main__":
    sys.exit(main())
