#!/usr/bin/env python3
"""Exact min |dQ| in A(9,4) over Q = {u} + A, A a d-subset of N(u).

Sets with t=0 (Q inside the closed ball N[u]); compares with the layered
bound (rooted_layered_lower, inside root) used by singleton_star_bound.py.
Usage: exact_ball_subset_boundary.py [dmin=8] [dmax=20]
"""

import itertools
import sys

from check_rooted_profile_bound import b_min, rooted_layered_lower


def nb(v, n):
    s = set(v)
    return [
        v[:p] + (y,) + v[p + 1 :] for p in range(len(v)) for y in range(n) if y not in s
    ]


def main():
    dmin = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    dmax = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    n = 9
    u = (0, 1, 2, 3)
    nu = nb(u, n)
    idx = {}
    for v in [u, *nu]:
        idx.setdefault(v, len(idx))
    for v in nu:
        for w in nb(v, n):
            idx.setdefault(w, len(idx))
    mask = {v: sum(1 << idx[w] for w in nb(v, n)) for v in [u, *nu]}
    k, m = 4, 5
    depth = [b_min(k, m, d)[0] for d in range(21)]
    for d in range(dmin, dmax + 1):
        best = 10**9
        for A in itertools.combinations(nu, d):
            q = 1 << idx[u]
            nbm = mask[u]
            for v in A:
                q |= 1 << idx[v]
                nbm |= mask[v]
            best = min(best, (nbm & ~q).bit_count())
        lay = rooted_layered_lower(k, m, depth, d + 1, d, True)[0]
        print(f"d={d} a={d + 1} exact={best} layered={lay}", flush=True)


if __name__ == "__main__":
    main()
