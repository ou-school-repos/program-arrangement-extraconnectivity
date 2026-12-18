#!/usr/bin/env python3
"""Combined sound slice bounds and the surviving A(10,5), R=26 residue.

This combines three proved lower-bound mechanisms:

1. The rooted degree-augmented slice bounds already checked in
   ``a94_degree_augmented.py`` (including the A(8,3) rooted-layer table).
2. A global-maximum-degree slice bound.  For a fixed largest slice Q_1 of size
   a_1 and P = a_1 + x, take e to be the maximum number of neighbours in Q_1
   over all len-(k-1) injective tuples.  A smaller slice of size b absorbs at
   most b * min(c,e) + x boundary points, where c = max((k-1)(m-1),m): the
   boundary word must avoid the small slice's label while lying in Q_1, and
   exceptional tuples containing Q_1's fixed label have degree at most m+1.
   The largest slice contributes at least G(e), the minimum of the valid
   inside-root, outside-root and exceptional cases.  The exact incidence
   allocation is then minimised over e.  The same formula applies at A(9,4)
   using the A(8,3) rooted-layer table.
3. For partitions with r small slices, a symbol-count budget for the x extra
   projection words.  Each word avoiding the big slice's label can be absorbed
   by at most min(r,5) small-slice boundaries, while one containing that label
   can be absorbed by at most min(r,6).  This gives a total extra-absorption
   budget M0*x + (M1-M0)*f_1, where f_1 is the incidence of the big slice's
   label.  A small dynamic program minimises the resulting residual exactly.

Everything here evaluates proved recurrences/LP tables; the only finite local
checks are the existing A(8,3)/A(9,4) structure and LP certificate scripts.
"""

from functools import lru_cache
from math import comb

from a94_degree_augmented import H83_BOUND, lifted_profiles
from check_rooted_profile_bound import b_min, rooted_layered_lower
from slice_induction_bound import (
    degree_augmented_slice_lower_bound,
    partitions,
    slice_lower_bound,
    verts,
)

M = 5


@lru_cache(maxsize=None)
def rooted83(a, d, inside):
    """Rooted layered lower bound in A(8,3) from verified local constants."""
    if d < 0 or d > 15:
        return None
    l1 = 15 - d if inside else (1 if d > 0 else 0)
    t = a - 1 - d if inside else a - d
    if t < 0 or t >= len(H83_BOUND):
        return None
    depth = [b_min(3, 5, x)[0] for x in range(16)]
    best = 10**9
    for t2 in range(t + 1):
        t3 = t - t2
        shadow = max(0, 5 * t2 - comb(t2, 2) - t3)
        best = min(
            best,
            l1 + max(0, depth[d] - t2) + max(shadow, H83_BOUND[t3]),
        )
    return best


def root_bound_83(base, a, e):
    """G(e) for a slice in A(9,4), with an A(8,3) slice graph.

    An outside tuple containing the big slice's fixed label has at most 6
    neighbours in the big slice (m+1=6), so for e<=6 the unconditional bound
    base must remain an admissible case.
    """
    cands = []
    if e <= a - 1:
        g = rooted83(a, e, True)
        if g is not None:
            cands.append(max(base, g))
    if e <= a:
        g = rooted83(a, e, False)
        if g is not None:
            cands.append(max(base, g))
        elif e <= M + 1:
            cands.append(base)
    if e <= M + 1:
        cands.append(base)
    return min(cands) if cands else None


def unified_slice_bound(m, k, R, part, terms, P, root_bound):
    """Max-degree slice bound with exact incidence allocation."""
    n = m + k
    a = part[0]
    x = P - a
    if x < 0 or x > R - a:
        return None
    c = max((k - 1) * (m - 1), m)
    max_degree = max((k - 1) * m, m + 1)
    best = 10**9
    for e in range(max_degree + 1):
        G = root_bound(a, e)
        if G is None:
            continue
        phi = [G, *terms[1:]]
        cap = [x] + [b * min(c, e) + x for b in part[1:]]
        active = 0
        freecap = 0
        for b, val, cp in zip(part, phi, cap):
            cc = val - P + b
            floor = max(0, val - cp)
            bi = max(floor, cc)
            u = min(P - b, max(0, bi - cc))
            active += bi
            freecap += u
        quota = (k - 1) * P
        if quota > n * P - R:
            continue
        active_quota = max(0, quota - (n - len(part)) * P)
        res = (m + 1) * P - R + active + max(0, active_quota - freecap)
        if res < best:
            best = res
    return None if best == 10**9 else best


@lru_cache(maxsize=None)
def g83_inside(a, d):
    return rooted83(a, d, True)


def build_profiles(Rmax):
    old_L, new83, new94_a = lifted_profiles(Rmax)
    new94 = [None] * (Rmax + 1)
    Rmax_eff = min(Rmax, 26)
    for R in range(1, Rmax_eff + 1):
        if R > verts(9, 4):
            continue
        best = 10**9
        maxV = verts(8, 3)
        for part in partitions(R, min(R, maxV), 9):
            terms = [new83[a] for a in part]
            if any(v is None for v in terms):
                continue
            for P in range(part[0], R + 1):
                # Per-partition maximum of the two sound bounds.
                u = unified_slice_bound(
                    M,
                    4,
                    R,
                    part,
                    terms,
                    P,
                    lambda a, e, terms=terms: root_bound_83(terms[0], a, e),
                )
                old_best = 10**9
                for d in range(0, min(15, part[0] - 1) + 1):
                    g = g83_inside(part[0], d)
                    rb = {(part[0], d): max(terms[0], g if g is not None else 0)}
                    v = degree_augmented_slice_lower_bound(
                        5, 4, R, part, terms, P, rb, d
                    )
                    if v is not None:
                        old_best = min(old_best, v)
                val = max(u if u is not None else -1, old_best)
                if val < best:
                    best = val
        new94[R] = best
    return old_L, new83, new94


def extra_budget_bound(part, P, terms, root_bound):
    """Aggregate extra-projection-word budget for r>=6 small slices."""
    R = 26
    n = 10
    k = 5
    s = len(part)
    a0 = part[0]
    x = P - a0
    if x < 0 or x > R - a0:
        return None
    r = s - 1
    # Every extra projection word lies in at least one small slice. It cannot
    # absorb that source slice's boundary, so subtract one from the raw count
    # of small-slice labels it could avoid.
    M0 = max(0, min(r, 5) - 1)
    M1 = max(0, min(r, 6) - 1)
    delta = M1 - M0
    quota = (k - 1) * P
    qact = max(0, quota - (n - s) * P)
    best = 10**9
    for e in range(21):
        G = root_bound(a0, e)
        if G is None:
            continue
        qcap = [b * min(16, e) for b in part]
        for f0 in range(x + 1):
            bigres = max(0, G - min(x - f0, x))
            extra_total = M0 * x + delta * f0
            dp = {(0, 0): 0}
            for i in range(1, s):
                b = part[i]
                val = terms[i]
                qc = qcap[i]
                opts = []
                for fi in range(P - b + 1):
                    slack = P - fi - b
                    r0 = max(0, val - min(slack, qc))
                    need = max(0, min(val, slack) - qc)
                    useful = min(x, need)
                    opts.append((fi, r0, useful))
                nxt = {}
                for (fs, us), r0sum in dp.items():
                    for fi, r0, use in opts:
                        key = (fs + fi, us + use)
                        v = r0sum + r0
                        if v < nxt.get(key, 10**9):
                            nxt[key] = v
                dp = nxt
            for (fs, us), r0sum in dp.items():
                total_f = f0 + fs
                if total_f < qact or total_f > quota:
                    continue
                val = (M + 1) * P - R + bigres + r0sum - min(extra_total, us)
                if val < best:
                    best = val
    return None if best == 10**9 else best


def main():
    Rmax = 26
    old_L, new83, new94 = build_profiles(Rmax)
    old_L94 = old_L[4]
    print("A(8,3) combined degree bound:", new83[1:27])
    print("A(9,4) combined degree bound:", new94[1:27])
    print("A(9,4) old recursion:       ", old_L94[1:27])

    depth9 = tuple(b_min(4, 5, d)[0] for d in range(21))

    @lru_cache(maxsize=None)
    def lay9(a, e, inside):
        try:
            return rooted_layered_lower(4, 5, depth9, a, e, root_in_Q=inside)[0]
        except ValueError:
            return None

    @lru_cache(maxsize=None)
    def root_bound_94(a, e):
        cands = []
        if e <= a - 1:
            g = lay9(a, e, True)
            if g is not None:
                cands.append(max(new94[a], g))
        if e <= a:
            g = lay9(a, e, False)
            if g is not None:
                cands.append(max(new94[a], g))
            elif e <= M + 1:
                cands.append(new94[a])
        if e <= M + 1:
            cands.append(new94[a])
        return min(cands) if cands else None

    @lru_cache(maxsize=None)
    def root_inside_94(a, d):
        g = lay9(a, d, True)
        return max(new94[a], g if g is not None else 0)

    plain_pairs = 0
    ordinary = []
    all_pairs = 0
    for part in partitions(26, min(26, verts(9, 4)), 10):
        terms = [new94[a] for a in part]
        if any(v is None for v in terms):
            continue
        old_terms = [old_L94[a] for a in part]
        for P in range(part[0], 27):
            all_pairs += 1
            pl = slice_lower_bound(5, 5, 26, part, old_terms, P)
            if pl is not None and pl < 298:
                plain_pairs += 1
            ub = unified_slice_bound(
                5,
                5,
                26,
                part,
                terms,
                P,
                lambda a, e, terms=terms: root_bound_94(a, e),
            )
            old_best = 10**9
            for d in range(0, min(20, part[0] - 1) + 1):
                rb = {(part[0], d): root_inside_94(part[0], d)}
                v = degree_augmented_slice_lower_bound(5, 5, 26, part, terms, P, rb, d)
                if v is not None:
                    old_best = min(old_best, v)
            val = max(ub if ub is not None else -1, old_best)
            if val < 298:
                ordinary.append((val, part, P))
    print(
        "Plain recursion survivors:",
        plain_pairs,
        "of",
        all_pairs,
        "(partition,P) pairs",
    )
    print(
        "A(10,5), R=26 ordinary combined survivors:",
        len(ordinary),
        "pairs across",
        len({x[1] for x in ordinary}),
        "partitions",
    )

    final = []
    for val, part, P in ordinary:
        terms = [new94[a] for a in part]
        agg = extra_budget_bound(
            part, P, terms, lambda a, e, terms=terms: root_bound_94(a, e)
        )
        best = max(val, agg if agg is not None else -1)
        if best < 298:
            final.append((best, part, P))
    final.sort()
    print(
        "After extra-word symbol budget:",
        len(final),
        "pairs across",
        len({x[1] for x in final}),
        "partitions",
    )
    for row in final:
        print(row)


if __name__ == "__main__":
    main()
