#!/usr/bin/env python3
"""Degree-augmented slice bound for A(10,5), R=26 (all slice partitions).

Slice along one coordinate: sizes a_1>=...>=a_s, P = |union of projections|,
x = P - a_1 extra projected words (outside the big slice Q_1).  Exact formula
|N| = 6P - 26 + sum_i |dQ_i \\ P|.  Let E = max over all vertices v of A(9,4) of
|N(v) cap Q_1| (inside or outside Q_1).  Then

  * |dQ_1 \\ P| >= max(L(a_1), g(a_1,E)) - x, where g is the better of the
    inside-root and outside-root layered bounds (check_rooted_profile_bound.py),
    since g applies at a vertex attaining E, and |P \\ Q_1| = x;
  * for i>=2, each x in Q_i has at most min(16, E + x) compatible P-neighbours
    (4 of its 20 neighbours use symbol i; deg_P <= deg_Q1 + x), so
    |dQ_i \\ P| >= max(0, L(a_i) - min(a_i*min(16, E+x), P - a_i)),
    the second cap because dQ_i cap P lies in P minus Q_i,
    with L = proved slice-recursion lower bound on Phi_{9,4}.

bound(partition) = min over E in [0,min(20,a_1)] and x in [0, 26-a_1].
Prints partitions whose bound is still < 298 (the genuine residue).
Usage: degree_augmented_dp.py [target=298]
"""

import sys

from check_rooted_profile_bound import b_min, rooted_layered_lower
from slice_induction_bound import make_bounds, partitions, slice_lower_bound

R = 26
K, M = 4, 5


def main():
    target = int(sys.argv[1]) if len(sys.argv) > 1 else 298
    L = make_bounds(5, 4, R)[4]  # proved lower bounds on Phi_{9,4}
    depth = [b_min(K, M, d)[0] for d in range(K * M + 1)]

    gcache = {}

    def g(a, E):
        if (a, E) in gcache:
            return gcache[(a, E)]
        best = 0
        cands = []
        for inside in (True, False):
            try:
                if inside and E > a - 1:
                    continue
                if not inside and E > a:
                    continue
                cands.append(rooted_layered_lower(K, M, depth, a, E, inside)[0])
            except ValueError:
                pass
        if len(cands) == 2 or (cands and E == 0):
            best = min(cands)
        elif cands:
            best = min(cands) if E <= a - 1 else cands[0]
        gcache[(a, E)] = best
        return best

    rows = []
    for part in partitions(R, R, 10):
        a1 = part[0]
        small = part[1:]
        best = None
        terms = [L[a] for a in part]
        for x in range(0, R - a1 + 1):
            P = a1 + x
            cap_old = slice_lower_bound(5, 5, R, part, terms, P)
            if cap_old is None:
                continue
            newP = None
            for E in range(0, min(20, a1) + 1):
                base = max(L[a1], g(a1, E))
                cap = min(16, E + x)
                tot = 6 * P - R + base - x
                for a in small:
                    tot += max(0, L[a] - min(a * cap, P - a))
                if newP is None or tot < newP[0]:
                    newP = (tot, E)
            val = max(cap_old, newP[0])
            if best is None or val < best[0]:
                best = (val, newP[1], x, cap_old)
        if best is None:
            continue
        oldmin = min(
            slice_lower_bound(5, 5, R, part, terms, a1 + xx) or 10**9
            for xx in range(0, R - a1 + 1)
        )
        rows.append((best[0], part, best[1], best[2], oldmin))
    rows.sort()
    bad = [r for r in rows if r[0] < target]
    print(
        f"{len(rows)} partitions of {R} into <=10 parts; {len(bad)} with bound < {target}"
    )
    print(
        f"plain recursion (same L): {sum(1 for r in rows if r[4] < target)} partitions < {target}"
    )
    for tot, part, E, x, _ in bad[:25]:
        print(f"  bound {tot:4d}  part {part}  (E={E}, x={x})")
    print("lowest overall:", rows[0][:2])


if __name__ == "__main__":
    main()
