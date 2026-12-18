#!/usr/bin/env python3
"""Max common neighbours of two distinct vertices of A(n,k).

Usage: python3 scripts/check_common_neighbors.py [n k]   (default 10 4)
Also reports the max when both roots avoid symbol 0 (the s0 case).
By symmetry fix u = (0..k-1) up to the orbit of v; we enumerate all v.
"""

import sys
from itertools import permutations

n, k = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) == 3 else (10, 4)


def nbrs(w):
    used = set(w)
    out = set()
    for p in range(k):
        for a in range(n):
            if a not in used:
                out.add(w[:p] + (a,) + w[p + 1 :])
    return out


def best(avoid0, nbr_avoid0=False):
    syms = range(1, n) if avoid0 else range(n)
    # u canonical under symbol relabelling fixing 0 when avoid0
    u = tuple(range(1, k + 1)) if avoid0 else tuple(range(k))
    Nu = nbrs(u)
    m = 0
    for v in permutations(syms, k):
        if v != u:
            C = Nu & nbrs(v)
            if nbr_avoid0:
                C = {w for w in C if 0 not in w}
            m = max(m, len(C))
    return m


print("max common nbrs, any roots:", best(False))
print("max common nbrs, both avoid s0:", best(True))
print("max common nbrs avoiding s0, roots avoid s0:", best(True, True))
