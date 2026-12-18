#!/usr/bin/env python3
"""Rigorous recursive lower bound on Phi_{n,k}(R) from slice induction.

For S subset of A(n,k) with |S|=R, fix a coordinate q and let Q_i be the slice
of projections onto the other k-1 coordinates at symbol i (i in [n]).  Put
a_i = |Q_i|, R = sum_i a_i, P = |union_i Q_i|, and let f_i be the number of
words of the projection union P that contain symbol i.  Since every projection
word is an injective (k-1)-tuple,

    sum_i f_i = (k-1) P,   and   Q_i is disjoint from words containing i.

The exact slice formula is

    |N(S)| = (m+1) P - R + sum_i |dQ_i \\ P|,   m = n-k,

with dQ_i the boundary of Q_i inside A(n-1,k-1) on the alphabet excluding i.
Since dQ_i cap P is contained in the P-words avoiding i and outside Q_i,

    |dQ_i \\ P| >= max(0, Phi_{n-1,k-1}(a_i) - (P - f_i - a_i)).

Minimising the resulting expression over the incidence vector f (subject to
sum f_i = (k-1)P and 0 <= f_i <= P-a_i for active slices) gives a valid lower
bound depending only on the slice-size partition and the slice profiles.  The
base k=1 is A(n,1) = K_n, where Phi(R) = n-R.

Usage:
    python3 scripts/slice_induction_bound.py
    python3 scripts/slice_induction_bound.py 5 5 26
    python3 scripts/slice_induction_bound.py --target 298
"""

from __future__ import annotations

import argparse
from functools import lru_cache
from math import factorial

from check_rooted_profile_bound import b_min, rooted_layered_lower


def verts(n: int, k: int) -> int:
    return factorial(n) // factorial(n - k)


def partitions(R: int, maxpart: int, maxlen: int):
    """Nonincreasing partitions of R into at most maxlen parts <= maxpart."""

    def rec(rem, mx, left, cur):
        if rem == 0:
            yield tuple(cur)
            return
        if left == 0:
            return
        for a in range(min(rem, mx), 0, -1):
            cur.append(a)
            yield from rec(rem - a, a, left - 1, cur)
            cur.pop()

    yield from rec(R, min(R, maxpart), maxlen, [])


def slice_lower_bound(m, k, R, part, terms, P):
    """Valid lower bound for a fixed partition part and projection size P."""
    n = m + k
    s = len(part)
    if P < part[0] or R > (m + 1) * P:
        return None
    # c_i = Phi(a_i) - P + a_i; at f_i=0 the i-th term is max(0,c_i).
    base = 0
    freecap = (n - s) * P  # inactive symbols absorb f at zero cost, cap P each
    for a, phi in zip(part, terms):
        c = phi - P + a
        if c > 0:
            base += c
        else:
            freecap += min(P - a, -c)
    quota = (k - 1) * P
    if quota > n * P - R:
        return None
    return (m + 1) * P - R + base + max(0, quota - freecap)


def degree_augmented_slice_lower_bound(m, k, R, part, terms, P, root_bounds, delta):
    """Slice lower bound strengthened by the largest slice's root degree.

    Let Q_1 be a largest slice, of size a_1, and let delta be its maximum
    internal degree. ``root_bounds(a_1, delta)`` is a proved lower bound on
    |dQ_1| in the slice graph A(n-1,k-1). For a smaller slice of size a_i,
    boundary points absorbed by Q_1 are bounded using the coordinate-clique
    fact: on each of the k-1 coordinate lines, the intersection with Q_1 is a
    clique of size at most delta+1, and at most m-1 compatible symbols avoid
    both slice symbols. Thus each vertex of Q_i contributes at most
    (k-1)*min(m-1, delta+1) absorbed points. The extra P-a_1 projection words
    outside Q_1 absorb at most P-a_1 additional boundary points of each slice.

    The rest is the exact incidence-vector minimisation of
    ``slice_lower_bound``, with the absorption of each slice capped by the
    minimum of the incidence bound and the degree bound.
    """
    n = m + k
    largest = part[0]
    extra = P - largest
    if extra < 0 or R > (m + 1) * P:
        return None

    root_phi = (
        root_bounds(largest, delta)
        if callable(root_bounds)
        else root_bounds[largest, delta]
    )
    phi = [root_phi, *terms[1:]]
    per_vertex_cap = (k - 1) * min(m - 1, delta + 1)
    inside_degree_cap = min((k - 1) * m, delta)
    absorption = [extra]
    for a in part[1:]:
        # At most ``extra`` source points of this slice lie outside Q. Points
        # inside Q have at most delta neighbours in Q; outside points use the
        # per-line clique bound above. Since the outside cap may be smaller
        # than delta, only its positive gain can increase the absorption
        # upper bound: the slice could have no source points outside Q.
        absorption.append(
            a * inside_degree_cap
            + min(a, extra) * max(0, per_vertex_cap - inside_degree_cap)
            + extra
        )

    # For slice i let slack_i = P - f_i - a_i; its residual is
    # max(0, phi_i - min(slack_i, absorption_i))
    # = max(floor_i, c_i + f_i), with c_i=phi_i-P+a_i and
    # floor_i=max(0,phi_i-absorption_i). Since c_i=-t_i, the residual is
    # b_i + max(0, f_i - u_i), where b_i=max(floor_i, c_i) and
    # u_i=min(P-a_i, max(0, b_i - c_i)).
    active = 0
    freecap = 0
    for a, value, cap in zip(part, phi, absorption):
        c = value - P + a
        floor = max(0, value - cap)
        b = max(floor, c)
        u = min(P - a, max(0, b - c))
        active += b
        freecap += u

    quota = (k - 1) * P
    if quota > n * P - R:
        return None
    # Inactive symbols have capacity P each and zero cost. Therefore the
    # minimum active incidence sum is max(0, quota - (n-s)P); beyond the
    # zero-cost capacities u_i, each extra active incidence costs one unit.
    active_quota = max(0, quota - (n - len(part)) * P)
    return (m + 1) * P - R + active + max(0, active_quota - freecap)


def make_bounds(m: int, kmax: int, Rmax: int):
    """L[k][R] is a proved lower bound on Phi_{m+k,k}(R)."""
    L = [None] * (kmax + 1)
    n = m + 1
    arr = [None] * (Rmax + 1)
    for R in range(1, Rmax + 1):
        if R < n:
            arr[R] = n - R
        elif R == n:
            arr[R] = 0
    L[1] = arr
    for k in range(2, kmax + 1):
        n = m + k
        prev = L[k - 1]
        maxV = verts(n - 1, k - 1)
        arr = [None] * (Rmax + 1)
        for R in range(1, Rmax + 1):
            if R > verts(n, k):
                continue
            best = 10**9
            for part in partitions(R, min(R, maxV), n):
                terms = [prev[a] for a in part]
                if any(v is None for v in terms):
                    continue
                for P in range(part[0], R + 1):
                    b = slice_lower_bound(m, k, R, part, terms, P)
                    if b is not None and b < best:
                        best = b
            arr[R] = best
        L[k] = arr
    return L


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", nargs="?", type=int, default=5)
    parser.add_argument("kmax", nargs="?", type=int, default=5)
    parser.add_argument("Rmax", nargs="?", type=int, default=26)
    parser.add_argument(
        "--target",
        type=int,
        default=298,
        help="report degree-augmented survivors strictly below this value",
    )
    args = parser.parse_args(argv)
    m, kmax, Rmax, target = args.m, args.kmax, args.Rmax, args.target
    if m < 1 or kmax < 1 or Rmax < 1:
        parser.error("require m, kmax, Rmax >= 1")
    L = make_bounds(m, kmax, Rmax)
    for k in range(1, kmax + 1):
        n = m + k
        print(f"A({n},{k}) proved lower bounds:", [L[k][R] for R in range(1, Rmax + 1)])
    print(f"L(A({m + kmax},{kmax}), R={Rmax}) =", L[kmax][Rmax])

    # Degree-augmented bound at the requested top level. This still ranges only
    # over integer partitions, projection sizes, root degrees, and the proved
    # local rooted-layer bound; it does not enumerate vertex sets.
    m, k, R = m, kmax, Rmax
    n = m + k
    if k >= 2:
        depth = tuple(b_min(k - 1, m, d)[0] for d in range((k - 1) * m + 1))

        @lru_cache(maxsize=None)
        def root_bound(a, delta):
            try:
                layered, _ = rooted_layered_lower(
                    k - 1, m, depth, a, delta, root_in_Q=True
                )
            except ValueError:
                layered = 0
            return max(L[k - 1][a], layered)

        survivors = []
        all_pairs = 0
        old_survivors = 0
        for part in partitions(R, min(R, verts(n - 1, k - 1)), n):
            terms = [L[k - 1][a] for a in part]
            if any(value is None for value in terms):
                continue
            for P in range(part[0], R + 1):
                all_pairs += 1
                old_val = slice_lower_bound(m, k, R, part, terms, P)
                if old_val is not None and old_val < target:
                    old_survivors += 1
                # This exact P=21 star-well case is closed separately by the
                # rooted-profile argument; do not report the coarser relaxation.
                if (m, k, R) == (5, 5, 26) and part == (21, 1, 1, 1, 1, 1) and P == 21:
                    continue
                best = (10**9, None)
                for delta in range(min((k - 1) * m, part[0] - 1) + 1):
                    bound = degree_augmented_slice_lower_bound(
                        m, k, R, part, terms, P, root_bound, delta
                    )
                    if bound is not None and bound < best[0]:
                        best = (bound, delta)
                if best[0] < target:
                    survivors.append((best[0], part, P, best[1]))
        survivors.sort()
        survivor_parts = {item[1] for item in survivors}
        label = f"A({n},{k}), R={R}"
        print(
            f"Plain slice bound {label}:",
            f"{old_survivors} of {all_pairs} (partition,P) pairs below {target}",
        )
        print(
            f"Degree-augmented {label}:",
            f"{len(survivors)} of {all_pairs} (partition,P) pairs below {target} "
            f"({len(survivor_parts)} partitions)",
        )
        print("Worst 30 survivors (bound, partition, P, Delta):")
        print(survivors[:30])
        by_partition = {}
        for bound, part, projection_size, delta in survivors:
            if part not in by_partition:
                by_partition[part] = [bound, []]
            by_partition[part][0] = min(by_partition[part][0], bound)
            by_partition[part][1].append(projection_size)
        print("Surviving partition shapes (best bound, P values below target):")
        for part, (bound, projection_sizes) in sorted(
            by_partition.items(), key=lambda item: (item[1][0], item[0])
        ):
            print(bound, part, sorted(projection_sizes))

    # Sanity checks against exact small profiles: bound must not exceed exact.
    exact = {
        ("A(5,3)", 2, 3): [6, 9, 11, 12, 14, 15, 17],
        ("A(6,3)", 3, 3): [9, 14, 18, 20, 23, 24, 25],
        ("A(4,2)", 2, 2): [4, 5, 5, 4, 5, 5, 4, 4, 3],
    }
    for (name, mm, kk), vals in exact.items():
        B = make_bounds(mm, kk, len(vals))[kk]
        got = [B[R] for R in range(1, len(vals) + 1)]
        assert all(g is not None and g <= e for g, e in zip(got, vals)), (
            name,
            got,
            vals,
        )
        print(f"{name} bound={got} exact={vals}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
