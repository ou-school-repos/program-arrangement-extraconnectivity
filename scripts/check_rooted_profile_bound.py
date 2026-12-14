#!/usr/bin/env python3
"""Analytic partial-star boundary bound and the (21,1^5) bottleneck.

For A(n,k), m=n-k, let Q contain a vertex u with d neighbours in Q, and let
A = Q cap N(u).  The external neighbours of A outside N[u] are

    W(A) = union_{v in A} W(v),   |W(v)| = (k-1)m,

and pairwise intersections have size 1 exactly when two neighbours of u lie
in different coordinate directions and use different symbols.  No triple
intersections occur.  Hence, with d_p direction counts and d^a symbol counts,

    |W(A)| = d(k-1)m - C(d,2) + sum_p C(d_p,2) + sum_a C(d^a,2).

Minimising over 0-1 k x m patterns with d ones gives B_min(d).  Since Q can
absorb at most a-1-d external points,

    |dQ| >= (km-d) + max(0, B_min(d) - (a-1-d)).

This script evaluates the bound for A(9,4) (k=4, m=5) and the slice bottleneck
(21,1,1,1,1,1) of A(10,5), P=21.
"""

from __future__ import annotations

from itertools import combinations
from math import comb


def b_min(k: int, m: int, d: int) -> tuple[int, tuple[int, ...], tuple[int, ...]]:
    cells = [(p, a) for p in range(k) for a in range(m)]
    best = 10**9
    best_rows = best_cols = None
    choose = (
        combinations(cells, d) if d <= k * m // 2 else combinations(cells, k * m - d)
    )
    for chosen in choose:
        if d <= k * m // 2:
            rows = [0] * k
            cols = [0] * m
            for p, a in chosen:
                rows[p] += 1
                cols[a] += 1
        else:
            rows = [m] * k
            cols = [k] * m
            for p, a in chosen:
                rows[p] -= 1
                cols[a] -= 1
        val = d * (k - 1) * m - comb(d, 2)
        val += sum(comb(r, 2) for r in rows) + sum(comb(c, 2) for c in cols)
        if val < best:
            best = val
            best_rows, best_cols = tuple(rows), tuple(cols)
    return best, best_rows, best_cols


def main():
    k, m = 4, 5  # A(9,4) slice graph
    degree = k * m
    depth = [0] * (degree + 1)
    for d in range(degree + 1):
        depth[d] = b_min(k, m, d)[0]
    print("B_min(d) for A(9,4), d=0..20:")
    print(depth)

    # Slice bottleneck (21,1,1,1,1,1), P=21 in A(10,5):
    # constant (m+1)P-R = 6*21-26 = 100; each singleton absorbs at most
    # min(16,d), so contributes at least 20-min(16,d); five singletons.
    print("\nBottleneck (21,1^5), P=21, using partial-star bound for the 21-slice:")
    best = (10**9, None)
    for d in range(degree + 1):
        h_lb = (degree - d) + max(0, depth[d] - (21 - 1 - d))
        # Proved slice-recursion lower bound for A(9,4) at R=21 is 144.
        h_lb = max(h_lb, 144)
        singleton = 5 * (20 - min(16, d))
        total = 100 + h_lb + singleton
        if total < best[0]:
            best = (total, d)
        print(f"d={d:2d} h_lb={h_lb:3d} singletons={singleton:3d} total={total:3d}")
    print("minimum total bound:", best)

    # Exact top cases proved by local counting for A(9,4):
    # d=20: boundary 180; d=19: boundary 187.
    for d, exact in ((20, 180), (19, 187)):
        total = 100 + exact + 5 * (20 - min(16, d))
        print(f"exact d={d}: boundary={exact} total={total}")


if __name__ == "__main__":
    main()
