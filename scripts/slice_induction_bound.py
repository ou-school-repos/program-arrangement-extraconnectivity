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
"""

from __future__ import annotations

from math import factorial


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


def main():
    m, kmax, Rmax = 5, 5, 26
    L = make_bounds(m, kmax, Rmax)
    for k in range(1, kmax + 1):
        n = m + k
        print(f"A({n},{k}) proved lower bounds:", [L[k][R] for R in range(1, Rmax + 1)])
    print("L(A(10,5), R=26) =", L[5][26])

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


if __name__ == "__main__":
    main()
