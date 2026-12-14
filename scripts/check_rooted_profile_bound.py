#!/usr/bin/env python3
"""Rooted layered boundary bounds for A(9,4) and the (21,1^5) bottleneck.

For A(n,k), m=n-k, let u be a root.  Write d for the number of neighbours of u
in Q, A = Q cap N(u), and t for the remaining points of a 21-set Q in A(9,4)
outside N[u].  Split those points by graph distance from u:

    O2 = Q cap L2,     |O2| = t2,
    O3 = Q cap H,      |O3| = t3,   H = layers >= 3,   t2+t3 = t.

If the root is in Q (root_in_Q=True):
    boundary in L1: 20-d missing neighbours of u,
    points to place: t = 20-d.
If the root is outside Q (root_in_Q=False), let e=|N(w) cap Q|:
    the only guaranteed boundary point in L<=1 is w itself, provided e>0
    (if e=0 then w is not adjacent to Q, so L1 = 0),
    points to place: t = 21-e.

The L2 and H terms are unchanged:
* L2: W(A) = external neighbours of A outside N[u], |W(A)| >= B_min(d); only
  the t2 points of O2 can absorb W(A), so L2 boundary >= max(0, B_min(d)-t2).
* The L3-shadow of O2 is at least 10*t2 - C(t2,2), and after removing at most
  t3 occupied points gives max(0, 10*t2 - C(t2,2) - t3).
* The outward H-boundary of O3 is at least h(t3) from the degree/codegree LP.
Thus

    |dQ| >= L1 + max(0, B_min(d)-t2)
                   + max(shadow(t2,t3), h(t3)).

For the concentrated (21,1^5), P=21 case there is also an exact identity:
    |N(S)| = 200 + |dQ| - 4*d,
so the target is |dQ| >= 98+4d, sharper than the old distinct-root target
min(178, 98+5d).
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


# Lower bounds on |partial_H O3| for O3 subset H = layers >= 3, |O3| = s.
# Minima of the degree/codegree LP from the note (s=0..26 covers all
# A(10,5), R=26 slice sizes and outside-root placements).  The exact table is checked by
# scripts/check_o3_degree_codegree_lp.py using the solver dual bound.
O3_H_BOUND = (
    0,
    10,
    20,
    27,
    30,
    31,
    33,
    35,
    36,
    36,
    37,
    37,
    37,
    37,
    37,
    37,
    37,
    36,
    36,
    36,
    35,
    35,
    34,
    34,
    33,
    33,
    32,
)


def rooted_layered_lower(
    k: int,
    m: int,
    depth: list[int],
    a: int,
    d: int,
    root_in_Q: bool = True,
) -> tuple[int, tuple[int, int]]:
    """Minimise the layered bound over t2+t3.

    d is deg_Q(root) if root_in_Q, otherwise d=|N(root) cap Q|.
    Returns (bound, (worst_t2, worst_t3)).
    """
    degree = k * m
    if root_in_Q:
        l1 = degree - d
        t = a - 1 - d
    else:
        l1 = 1 if d > 0 else 0
        t = a - d
    if t < 0 or t >= len(O3_H_BOUND):
        raise ValueError(f"layered table does not cover t={t}")
    best = 10**9
    best_split = (0, 0)
    for t2 in range(t + 1):
        t3 = t - t2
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

    # Concentrated (21,1^5), P=21: exact identity |N|=200+|dQ|-4d.
    print("\nConcentrated (21,1^5), P=21 (exact identity |N|=200+|dQ|-4d):")
    print("target for |dQ| is 98+4d")
    print("d  target  lower_bound  slack  total=200+lb-4d")
    ok_conc = True
    for d in range(degree + 1):
        lb_layered, split = rooted_layered_lower(k, m, depth, 21, d, root_in_Q=True)
        if d <= 11:
            lb = max(144, lb_layered)  # proved slice-recursion value for A(9,4), R=21
        elif d == 19:
            lb = max(187, lb_layered)  # exact local value
        elif d == 20:
            lb = max(180, lb_layered)  # exact local value
        else:
            lb = lb_layered
        target = 98 + 4 * d
        total = 200 + lb - 4 * d
        flag = "OK" if lb >= target and total >= 298 else "SHORT"
        if flag != "OK":
            ok_conc = False
        print(f"{d:2d} {target:6d} {lb:10d} {lb - target:6d} {total:12d}  {flag}")
    print("concentrated case:", "PROVED" if ok_conc else "NOT CLOSED")

    # Distinct attachment points / old per-singleton target min(178,98+5d).
    print("\nDistinct attachment points (old per-singleton target min(178,98+5d)):")
    print("d  target  layered_lb  worst(t2,t3)  total_using_100+lb+singletons")
    ok_distinct = True
    for d in range(10, 19):
        lb, split = rooted_layered_lower(k, m, depth, 21, d, root_in_Q=True)
        target = min(178, 98 + 5 * d)
        singleton = 5 * (degree - min(16, d))
        total = 100 + lb + singleton
        flag = "OK" if lb >= target and total >= 298 else "SHORT"
        if flag != "OK":
            ok_distinct = False
        print(f"{d:2d} {target:6d} {lb:10d} {str(split):>12} {total:8d}  {flag}")
    for d in range(0, 10):
        total = 100 + 144 + 5 * (degree - min(16, d))
        if total < 298:
            ok_distinct = False
    for d, exact in ((20, 180), (19, 187)):
        total = 100 + exact + 5 * (degree - min(16, d))
        if total < 298:
            ok_distinct = False
    print(
        "distinct attachment points (P=21), via max-degree reduction:",
        "PROVED" if ok_distinct else "NOT CLOSED",
    )

    # Root outside Q: P>21 check with x extra projections, x=1..5.
    # General max-degree reduction: let E be the largest degree into Q over
    # all attachment points (inside or outside Q).  Each singleton residual is
    # at least f(E)=20-min(16,E), so the residual sum is >= 5*f(E).
    # If the maximum is attained inside Q, this is the P=21 case plus 5x.
    # Otherwise apply the outside-root layered bound at that w.  Each extra
    # projected word adds +6 to the transversal term and costs at most -1 from
    # |dQ|, a net +5, so x=1 is the worst case.
    print(
        "\nRoot outside Q (P>21 check): "
        "100 + 5x + max(144, layered_outside) + 5*(20-min(16,e))"
    )
    print("e  layered_outside  used_lb  residual  total(x=1)  status")
    ok_outside = True
    for e in range(degree + 1):
        lb, split = rooted_layered_lower(k, m, depth, 21, e, root_in_Q=False)
        used = max(144, lb)
        residual = 5 * (degree - min(16, e))
        total = 100 + 5 * 1 + used + residual
        flag = "OK" if total >= 298 else "SHORT"
        if flag != "OK":
            ok_outside = False
        print(f"{e:2d} {lb:14d} {used:8d} {residual:9d} {total:11d}  {flag}")
    # Check every x=1..5 (the net gain is +5 per extra projection).
    for x in range(1, 6):
        for e in range(degree + 1):
            lb, _ = rooted_layered_lower(k, m, depth, 21, e, root_in_Q=False)
            used = max(144, lb)
            residual = 5 * (degree - min(16, e))
            if 100 + 5 * x + used + residual < 298:
                ok_outside = False
    print("outside-root check:", "PASSES" if ok_outside else "FAILS")

    # Special case: an outside projection w containing the big slice's fixed
    # symbol s1 is not a vertex of A(9,4), so the layered bound does not apply.
    # Q-words avoid s1, so every Q-neighbour of w must change s1's coordinate:
    # e <= 5, w is not in dQ, and each singleton contributes at least 15.
    # For x=1 extra projection the total is at least 106 + 144 + 75 = 325.
    s1_total_x1 = (100 + 6) + 144 + 5 * (degree - min(16, 5))
    print(
        "outside projection containing s1: e<=5, w not in dQ, "
        f"total(x=1) >= {s1_total_x1}"
    )
    if s1_total_x1 < 298:
        ok_outside = False
    for x in range(1, 6):
        if 100 + 5 * x + 144 + 5 * (degree - min(16, 5)) < 298:
            ok_outside = False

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
