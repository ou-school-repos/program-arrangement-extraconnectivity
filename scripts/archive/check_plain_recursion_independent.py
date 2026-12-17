#!/usr/bin/env python3
"""Separate re-implementation of the plain slice recursion formula.

This mirrors the same bound formula and recurrence as
slice_induction_bound (bound() re-writes slice_lower_bound(), and
level()/parts() mirror make_bounds()/partitions()); it is not an independent
derivation.  It recomputes L_{9,4}(1..26), comparing against
slice_induction_bound.make_bounds, and checks the hard-coded pair/partition
counts at A(10,5), R=26 (482 pairs / 95 partitions).
"""

from math import factorial

from slice_induction_bound import make_bounds


def verts(n, k):
    return factorial(n) // factorial(n - k)


def parts(R, mx, ln):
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

    yield from rec(R, min(R, mx), ln, [])


def bound(m, k, R, part, terms, P):
    n = m + k
    s = len(part)
    if P < part[0] or R > (m + 1) * P:
        return None
    base, free = 0, (n - s) * P
    for a, phi in zip(part, terms):
        c = phi - P + a
        if c > 0:
            base += c
        else:
            free += min(P - a, -c)
    quota = (k - 1) * P
    if quota > n * P - R:
        return None
    return (m + 1) * P - R + base + max(0, quota - free)


def level(m, k, prev, Rmax):
    n = m + k
    out = [None] * (Rmax + 1)
    for R in range(1, Rmax + 1):
        best = 10**9
        for part in parts(R, verts(n - 1, k - 1), n):
            t = [prev[a] for a in part]
            for P in range(part[0], R + 1):
                b = bound(m, k, R, part, t, P)
                if b is not None:
                    best = min(best, b)
        out[R] = best
    return out


def main():
    m, Rmax = 5, 26
    L = [None] + [(6 - R) if R < 6 else 0 for R in range(1, Rmax + 1)]
    for k in (2, 3, 4):
        L = level(m, k, L, Rmax)
    ref = make_bounds(5, 5, Rmax)[4]
    assert L[1:] == ref[1 : Rmax + 1], (L, ref)
    bad = [
        (part, P)
        for part in parts(26, 26, 10)
        for P in range(part[0], 27)
        if (b := bound(5, 5, 26, part, [L[a] for a in part], P)) is not None and b < 298
    ]
    print("L_{9,4}:", L[1:])
    print("pairs <298:", len(bad), "partitions:", len({p for p, _ in bad}))
    assert len(bad) == 482 and len({p for p, _ in bad}) == 95


if __name__ == "__main__":
    main()
