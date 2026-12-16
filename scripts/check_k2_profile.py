#!/usr/bin/env python3
"""Brute-force check of the closed form for the boundary profile of A(n,2).

For n >= 2R the Lean theorem `boundary_profile_two` says
  Phi_{n,2}(R) = 2R(n-2) - (n-1)(2R - s) - (floor(s^2/4) - R),
with s the least integer such that 4R <= s^2.  This enumerates all R-subsets of
A(n,2) and compares the exact minimum external boundary with that formula.

Usage: check_k2_profile.py [NMAX] [RMAX]
"""

import itertools
import sys


def formula(n: int, r: int) -> int:
    s = next(t for t in range(4 * r + 2) if 4 * r <= t * t)
    return r * 2 * (n - 2) - ((n - 1) * (2 * r - s) + (s * s // 4 - r))


def exact(n: int, r: int) -> int:
    verts = [(x, y) for x in range(n) for y in range(n) if x != y]
    nbrs = {
        v: {w for w in verts if w != v and (w[0] == v[0]) != (w[1] == v[1])}
        for v in verts
    }
    best = None
    for sub in itertools.combinations(verts, r):
        ss = set(sub)
        b = len(set().union(*(nbrs[v] for v in sub)) - ss)
        if best is None or b < best:
            best = b
    return best


def main() -> None:
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    rmax = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    bad = 0
    for r in range(2, rmax + 1):
        for n in range(2 * r, nmax + 1):
            e, f = exact(n, r), formula(n, r)
            flag = "" if e == f else "  MISMATCH"
            bad += e != f
            print(f"n={n} R={r} exact={e} formula={f}{flag}")
    print("mismatches:", bad)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
