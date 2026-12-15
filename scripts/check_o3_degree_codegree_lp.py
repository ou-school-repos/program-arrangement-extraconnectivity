#!/usr/bin/env python3
"""Degree/codegree LP lower bound for the outward H-boundary of O3.

For O3 subset H = graph-distance layers >= 3 around u in A(9,4), |O3| = s <= 10,
we only use the verified local facts:
  * l swaps in O3 (0 <= l <= 6), each has H-degree 10, swaps are independent and
    their H-neighbourhoods are pairwise disjoint;
  * every non-swap in H has H-degree >= 17;
  * any two vertices of H have at most 4 common neighbours in H, while two
    swaps have no common H-neighbour.

Let h=s-l non-swaps.  For each swap let a_i be its number of neighbours in O3
(only non-swap neighbours are possible), and for each non-swap let c_j in {0,1}
indicate whether it has a swap neighbour (at most one, by disjointness) and d_j
be its number of non-swap neighbours in O3.  Boundary vertices in H adjacent to
a swap are distinct (disjoint swap H-neighbourhoods); write B_L for their
number, and B_H for boundary vertices adjacent only to non-swaps.

The LP constraints are the degree balances and the common-neighbour (wedge)
bound 4*(l*h + C(h,2)), since pairs of swaps have zero common neighbours.
It minimises |B_L|+|B_H|.  The resulting table h(s) is used in
scripts/check_rooted_profile_bound.py.
"""

from math import ceil, comb

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp


def solve_for_lh(
    num_swaps: int,
    h: int,
    low_degree: int = 10,
    high_degree: int = 17,
):
    """Minimise H-boundary from two degree classes and a codegree cap.

    The low vertices have degree ``low_degree``, pairwise disjoint
    neighbourhoods, and are not adjacent to one another. The high vertices
    have degree at least ``high_degree``. Every pair has at most four common
    H-neighbours, except low-low pairs, whose codegree is zero.
    """
    amax = min(low_degree, h)
    nX = amax + 1  # low vertices by a = # high neighbours
    nY = 2 * h  # high vertices by (c in {0,1}, d in 0..h-1)
    nL = h + 1  # boundary vertices in low neighbourhoods, by # high neighbours b
    nM = h  # boundary vertices only high, by degree b=1..h
    N = nX + nY + nL + nM + 1  # last variable: number of high-high edges

    def X(a):
        return a

    def Y(c, d):
        return nX + c * h + d

    def Lb(b):
        return nX + nY + b

    def Mb(b):
        return nX + nY + nL + (b - 1)

    def HH():
        return N - 1

    c_obj = np.zeros(N)
    c_obj[nX + nY : nX + nY + nL + nM] = 1.0
    rows = []
    lo = []
    hi = []

    def add(coef, lval, hval):
        row = np.zeros(N)
        for i, v in coef.items():
            row[i] += v
        rows.append(row)
        lo.append(lval)
        hi.append(hval)

    # Number of low and high vertices.
    add({X(a): 1 for a in range(nX)}, num_swaps, num_swaps)
    add({Y(c, d): 1 for c in range(2) for d in range(h)} if h else {}, h, h)

    # Number p of low-high edges: sum a X[a] = sum c Y[c,d].
    co = {X(a): a for a in range(1, nX)}
    if h:
        for d in range(h):
            co[Y(1, d)] = co.get(Y(1, d), 0) - 1
    add(co, 0, 0)

    # Number of high vertices with a low neighbour is p <= h.
    if h:
        add({Y(1, d): 1 for d in range(h)}, 0, h)

    # High-high degree sum equals twice the number of high-high edges.
    co = {Y(c, d): d for c in range(2) for d in range(h)}
    co[HH()] = -2
    add(co, 0, 0)

    # Boundary vertices adjacent to a low vertex: |B_L|=low_degree*l-p.
    co = {Lb(b): 1 for b in range(nL)}
    for a in range(1, nX):
        co[X(a)] = a
    add(co, low_degree * num_swaps, low_degree * num_swaps)

    # High external incidences = high_degree*h - sum (c+d) Y[c,d].
    co = {}
    for b in range(1, nL):
        co[Lb(b)] = b
    for b in range(1, nM + 1):
        co[Mb(b)] = b
    for c in range(2):
        for d in range(h):
            co[Y(c, d)] = co.get(Y(c, d), 0) + (c + d)
    # Each high vertex has at least high_degree H-neighbours. Keep this as a
    # lower-bound inequality; forcing equality would need a separate argument
    # that preserves the internal-edge bookkeeping.
    add(co, high_degree * h, np.inf)

    # Wedge / common-neighbour budget:
    #   sum_v C(deg_O(v), 2) <= 4 (l*h + C(h,2)).
    co = {}
    for a in range(nX):
        co[X(a)] = comb(a, 2)
    for c in range(2):
        for d in range(h):
            co[Y(c, d)] = comb(c + d, 2)
    for b in range(nL):
        co[Lb(b)] = comb(1 + b, 2)
    for b in range(1, nM + 1):
        co[Mb(b)] = comb(b, 2)
    add(co, -np.inf, 4 * (num_swaps * h + comb(h, 2)))

    lb = np.zeros(N)
    ub = np.full(N, np.inf)
    for a in range(nX):
        ub[X(a)] = num_swaps
    if h:
        for c in range(2):
            for d in range(h):
                ub[Y(c, d)] = h
    # HH is the number of edges induced by the h non-swap vertices in O3.
    # The unconditional simple cap is C(h, 2); a fixed cap such as 100 would
    # exclude possible configurations once h is large and could invalidate a
    # lower-bound relaxation.
    ub[HH()] = comb(h, 2)

    res = milp(
        c_obj,
        integrality=np.ones(N),
        bounds=Bounds(lb, ub),
        constraints=LinearConstraint(np.array(rows), np.array(lo), np.array(hi)),
        options={"time_limit": 5},
    )
    return res


def solve_table(max_s: int, max_low: int, low_degree: int, high_degree: int):
    bounds = {}
    for s in range(max_s + 1):
        best = None
        for num_swaps in range(min(max_low, s) + 1):
            h = s - num_swaps
            res = solve_for_lh(num_swaps, h, low_degree, high_degree)
            if res.status != 0:
                raise RuntimeError(
                    f"LP not solved to optimality at s={s}, swaps={num_swaps}: "
                    f"{res.message}"
                )
            if res.mip_dual_bound is None:
                raise RuntimeError(f"no dual bound at s={s}, swaps={num_swaps}")
            # The dual bound is a rigorous lower bound; ceil gives an integer
            # lower bound.
            val = ceil(res.mip_dual_bound - 1e-7)
            best = val if best is None else min(best, val)
        bounds[s] = best
    return [bounds[s] for s in range(max_s + 1)]


def main():
    bounds = solve_table(26, 6, 10, 17)
    print("A(9,4) O3 H-boundary LP lower bounds h(0..26):")
    print(bounds)
    expected = [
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
    ]
    assert bounds == expected
    print("matches the table used in check_rooted_profile_bound.py.")

    # A(8,3) has three exceptional swap vertices in H. Direct BFS verifies
    # their H-degree is 5, their H-neighbourhoods are disjoint, and all other
    # H-vertices have degree at least 12. The same degree/codegree LP then
    # gives an outward-boundary table for the next rooted lift.
    bounds83 = solve_table(26, 3, 5, 12)
    print("A(8,3) O3 H-boundary LP lower bounds h83(0..26):")
    print(bounds83)
    expected83 = [
        0,
        5,
        10,
        12,
        13,
        14,
        13,
        14,
        14,
        14,
        14,
        14,
        13,
        13,
        12,
        12,
        11,
        11,
        10,
        10,
        9,
        8,
        8,
        7,
        6,
        6,
        5,
    ]
    assert bounds83 == expected83


if __name__ == "__main__":
    main()
