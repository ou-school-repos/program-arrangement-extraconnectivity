#!/usr/bin/env python3
"""Rooted layered boundary bounds for A(9,4) and the (21,1^5) bottleneck.

For A(n,k), m=n-k, let u be a root.  Write d for the number of neighbours of u
in Q, A = Q cap N(u), and t = 20-d for the remaining points of a 21-set Q in
A(9,4).  Split those points by graph distance from u:

    O2 = Q cap L2,     |O2| = t2,
    O3 = Q cap H,      |O3| = t3,   H = layers >= 3,   t2+t3 = t.

Three disjoint parts of dQ lie in L1, L2 and H:

* L1: the 20-d missing neighbours of u.
* L2: W(A) = external neighbours of A outside N[u], with |W(A)| >= B_min(d).
  Only the t2 points of O2 can absorb W(A), so the L2 part is at least
  max(0, B_min(d)-t2).
* H: this contains both the L3-shadow of O2 and the outward H-boundary of O3.

Every L2 vertex has at least 10 neighbours in L3 and two L2 vertices share at
most one L3-neighbour (verified by check_rooted_layer_structure.py).  Hence

    |N(O2) cap L3| >= 10*t2 - C(t2,2),

and after removing at most t3 occupied points,

    shadow(O2) >= max(0, 10*t2 - C(t2,2) - t3).

For O3, the local degree/codegree inequalities in docs/rooted-profile-analysis.md
give the following lower bounds h(s) on its outward boundary in H:

    s:       0   1   2   3   4   5   6   7   8   9  10
    h(s):    0  10  20  27  30  31  33  35  36  36  37

Thus

    |dQ| >= (20-d) + max(0, B_min(d)-t2)
                     + max(shadow(O2), h(t3)).

The script also evaluates the partial-star bound used earlier and the exact
top cases d=19,20.  No set search is performed: all quantities are analytic
local bounds or the minima of the stated degree/codegree inequalities.
"""

from __future__ import annotations

from itertools import combinations
from math import comb


def b_min(k: int, m: int, d: int) -> tuple[int, tuple[int, ...], tuple[int, ...]]:
    """Minimise |W(A)| over 0-1 k x m patterns with d ones."""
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


# Lower bounds on |partial_H O3| for O3 subset H = layers >= 3, |O3| = s <= 10.
# These are the minima of the degree/codegree LP from the note, using:
#   - a swap vertex has H-degree 10, all in L4; the six H-neighbourhoods of
#     swaps are pairwise disjoint and swaps are mutually nonadjacent;
#   - every non-swap vertex of H has H-degree >= 17;
#   - any two vertices of H have at most 4 common neighbours in H.
O3_H_BOUND = (0, 10, 20, 27, 30, 31, 33, 35, 36, 36, 37)


def rooted_layered_lower(k: int, m: int, depth: list[int], a: int, d: int) -> tuple[int, tuple[int, int]]:
    """Minimise the layered bound over t2+t3 = a-1-d.

    Returns (bound, (worst_t2, worst_t3)) for A(n,k) with root degree d in a
    set of size a.  Here a=21 and k=4,m=5 for the bottleneck.
    """
    degree = k * m
    t = a - 1 - d
    if t < 0 or t >= len(O3_H_BOUND):
        raise ValueError("layered table only covers 0 <= t <= 10")
    best = 10**9
    best_split = (0, 0)
    for t2 in range(t + 1):
        t3 = t - t2
        l1 = degree - d
        l2 = max(0, depth[d] - t2)
        shadow = max(0, 10 * t2 - comb(t2, 2) - t3)
        e3 = max(shadow, O3_H_BOUND[t3])
        total = l1 + l2 + e3
        if total < best:
            best = total
            best_split = (t2, t3)
    return best, best_split


def main():
    k, m = 4, 5  # A(9,4) slice graph
    degree = k * m
    depth = [b_min(k, m, d)[0] for d in range(degree + 1)]
    print("B_min(d) for A(9,4), d=0..20:")
    print(depth)

    print("\n(21,1^5), P=21 bottleneck in A(10,5):")
    print("target for |dQ| is min(178, 98+5d) for d=10..18")
    print("d  target  layered_lb  worst(t2,t3)  total_using_100+lb+singletons")
    ok = True
    for d in range(10, 19):
        lb, split = rooted_layered_lower(k, m, depth, 21, d)
        target = min(178, 98 + 5 * d)
        singleton = 5 * (degree - min(16, d))
        total = 100 + lb + singleton
        flag = "OK" if lb >= target and total >= 298 else "SHORT"
        if flag != "OK":
            ok = False
        print(f"{d:2d} {target:6d} {lb:10d} {str(split):>12} {total:8d}  {flag}")

    print("\nd <= 9: proved slice-recursion value L_{9,4}(21)=144")
    for d in range(10):
        singleton = 5 * (degree - min(16, d))
        total = 100 + 144 + singleton
        if total < 298:
            ok = False
        print(f"d={d:2d} total={total:3d}")

    print("\nTop rooted cases (exact local values):")
    for d, exact in ((20, 180), (19, 187)):
        total = 100 + exact + 5 * (degree - min(16, d))
        print(f"d={d:2d} |dQ|={exact:3d} total={total:3d}")
        if total < 298:
            ok = False

    print("\n(21,1^5), P=21 concentrated one-root case:",
          "PROVED" if ok else "NOT CLOSED")

    # The older partial-star bound (all remaining points allowed to absorb W(A)).
    print("\nFor comparison, the older partial-star bound (t2=t not split):")
    best_old = (10**9, None)
    for d in range(degree + 1):
        h_old = max(144, (degree - d) + max(0, depth[d] - (21 - 1 - d)))
        total = 100 + h_old + 5 * (degree - min(16, d))
        if total < best_old[0]:
            best_old = (total, d)
    print("minimum total:", best_old)


if __name__ == "__main__":
    main()
