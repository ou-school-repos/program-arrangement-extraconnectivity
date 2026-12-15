#!/usr/bin/env python3
"""Exact check of the A(8,3) rooted layered bound on Q = {u} + d-subset of N(u).

Asserts rooted83(d+1, d, inside) <= exact min |dQ| for every d = 0..15
(the bound must never exceed a real set).  Exhaustive: C(15,d) <= 6435 sets.
"""

from itertools import combinations

from combined_slice_residue import rooted83
from check_concentrated_identity import nbrs


def main():
    n, k = 8, 3
    u = tuple(range(k))
    nu = list(nbrs(u, n))
    bad = 0
    for d in range(16):
        best = 10**9
        for A in combinations(nu, d):
            Q = {u, *A}
            nb = {w for v in Q for w in nbrs(v, n)} - Q
            best = min(best, len(nb))
        lb = rooted83(d + 1, d, True)
        ok = lb is not None and lb <= best
        bad += not ok
        print(f"d={d:2d} exact={best:3d} rooted83={lb} {'ok' if ok else 'VIOLATION'}")
    raise SystemExit(1 if bad else 0)


if __name__ == "__main__":
    main()
