#!/usr/bin/env python3
"""Degree-augmented slice bound one level down: A(9,4) from A(8,3) slices.

For a partition of R into A(8,3)-slices with largest slice Q1 (size a1) of
maximum internal degree delta, |dQ1| >= max(L83[a1], g83(a1, delta)) with the
rooted layered bound g83 (A(8,3) constants from check_layer_constants.py and
the degree/codegree LP: L1 = 15-d, B_min(3,5,d), shadow
5*t2 - C(t2,2) - t3, and the nontrivial h83(t3) table). Absorption
by the other slices uses degree_augmented_slice_lower_bound.  Prints the
improved A(9,4) profile and, fed forward, the A(10,5) R=26 plain-slice bound.
Usage: a94_degree_augmented.py [Rmax=26]
"""

import sys
from functools import lru_cache
from math import comb

from check_rooted_profile_bound import b_min, rooted_layered_lower
from slice_induction_bound import (
    degree_augmented_slice_lower_bound,
    make_bounds,
    partitions,
    slice_lower_bound,
    verts,
)

# Dual-bound table from check_o3_degree_codegree_lp.py, using the verified
# A(8,3) H-structure in check_layer_constants.py 8 3.
H83_BOUND = (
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
)


def lifted_profiles(Rmax: int):
    """Return (old L list, new A(8,3), new A(9,4)) proved profiles."""
    m = 5
    L = make_bounds(m, 5, Rmax)

    def lift(prev, k, c3, h_bound=None):
        """Degree-augmented profile of A(m+k,k) from slices in A(m+k-1,k-1)."""
        sd = (k - 1) * m  # slice-graph degree
        depth = [b_min(k - 1, m, d)[0] for d in range(sd + 1)]

        @lru_cache(maxsize=None)
        def g(a, d):
            t = a - 1 - d
            if t < 0:
                return None
            best = 10**9
            for t2 in range(t + 1):
                t3 = t - t2
                shadow = max(0, c3 * t2 - comb(t2, 2) - t3) if c3 else 0
                outward = h_bound[t3] if h_bound is not None else 0
                best = min(
                    best,
                    (sd - d) + max(0, depth[d] - t2) + max(shadow, outward),
                )
            return best

        def root_bound(a, d):
            v = g(a, d)
            return prev[a] if v is None else max(prev[a], v)

        out = [None] * (Rmax + 1)
        n = m + k
        maxV = verts(n - 1, k - 1)
        for R in range(1, Rmax + 1):
            if R > verts(n, k):
                continue
            best = 10**9
            for part in partitions(R, min(R, maxV), n):
                terms = [prev[a] for a in part]
                if any(v is None for v in terms):
                    continue
                for P in range(part[0], R + 1):
                    plain = slice_lower_bound(m, k, R, part, terms, P)
                    if plain is None:
                        continue
                    aug = min(
                        (
                            v
                            for d in range(0, min(sd, part[0] - 1) + 1)
                            if (
                                v := degree_augmented_slice_lower_bound(
                                    m, k, R, part, terms, P, root_bound, d
                                )
                            )
                            is not None
                        ),
                        default=plain,
                    )
                    best = min(best, max(plain, aug))
            out[R] = best
        return out

    new83 = lift(L[2], 3, 0)
    new94 = lift(new83, 4, 5, H83_BOUND)
    return L, new83, new94


def main():
    Rmax = int(sys.argv[1]) if len(sys.argv) > 1 else 26
    L, new83, new94 = lifted_profiles(Rmax)
    print("old A(8,3):", L[3][1 : Rmax + 1])
    print("new A(8,3):", new83[1 : Rmax + 1])
    print("old A(9,4):", L[4][1 : Rmax + 1])
    print("new A(9,4):", new94[1 : Rmax + 1])

    # Feed forward to A(10,5), R=26 (same pipeline as slice_induction_bound).
    if Rmax < 26:
        return
    m5, k5, R5, n5 = 5, 5, 26, 10
    depth9 = tuple(b_min(4, m5, d)[0] for d in range(21))

    @lru_cache(maxsize=None)
    def root94(a, d):
        lay, _ = rooted_layered_lower(4, m5, depth9, a, d, root_in_Q=True)
        return max(new94[a], lay)

    plain_n = aug_n = 0
    parts = set()
    for part in partitions(R5, min(R5, verts(9, 4)), n5):
        terms = [new94[a] for a in part]
        for P in range(part[0], R5 + 1):
            pl = slice_lower_bound(m5, k5, R5, part, terms, P)
            if pl is None:
                continue
            if pl < 298:
                plain_n += 1
            if part == (21, 1, 1, 1, 1, 1) and P == 21:
                continue
            best = min(
                (
                    v
                    for d in range(min(20, part[0] - 1) + 1)
                    if (
                        v := degree_augmented_slice_lower_bound(
                            m5, k5, R5, part, terms, P, root94, d
                        )
                    )
                    is not None
                ),
                default=pl,
            )
            if max(pl, best) < 298:
                aug_n += 1
                parts.add(part)
    print(f"A(10,5) R=26 with new A(9,4): plain {plain_n} pairs below 298;")
    print(f"degree-augmented {aug_n} pairs, {len(parts)} partitions:")
    print(sorted(parts, key=lambda p: (-p[0], p)))


if __name__ == "__main__":
    main()
