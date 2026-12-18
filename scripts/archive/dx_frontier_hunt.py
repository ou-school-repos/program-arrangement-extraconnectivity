#!/usr/bin/env python3
"""Empirical (D, X) frontier for A(n,k), |S|=R: max collision excess per defect.

Uses the exact identity |N(S)| = U*(n-k+1) - R*k ... rearranged as
    |N(S)| = R*k*(n-k) - (n-k+1)*D(S) - X(S)        (here n=10,k=5,R=26: 650-6D-X)
with D = R*k - U.  For each target defect Dt the annealer maximises X while
staying near Dt, and the best (D, X) found for every D is tabulated against
the target inequality X <= (R*k*(n-k) - (n-k+1)*Dmax - Phi_ub) + (n-k+1)*delta,
i.e. boundary >= Phi_ub.  Heuristic: it can refute a conjectured bound but
never certify one.
"""

import argparse
import math
import random


def boundary(S, n, k):
    """External vertex boundary of S."""
    Ss = set(S)
    nb = set()
    for v in S:
        used = set(v)
        for i in range(k):
            for y in range(n):
                if y not in used:
                    w = v[:i] + (y,) + v[i + 1 :]
                    if w not in Ss:
                        nb.add(w)
    return len(nb)


def defect(S, k):
    """D = R*k - number of distinct coordinate roots."""
    return len(S) * k - sum(len({v[:q] + v[q + 1 :] for v in S}) for q in range(k))


def neighbors(v, n):
    """One-coordinate substitution neighbours."""
    used = set(v)
    return [
        v[:p] + (y,) + v[p + 1 :]
        for p in range(len(v))
        for y in range(n)
        if y not in used
    ]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--n", type=int, default=10)
    ap.add_argument("--k", type=int, default=5)
    ap.add_argument("--size", type=int, default=26)
    ap.add_argument("--dmax", type=int, default=57)
    ap.add_argument("--dmin", type=int, default=44)
    ap.add_argument("--steps", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--phi", type=int, default=298, help="best known boundary")
    a = ap.parse_args()
    n, k, R = a.n, a.k, a.size
    rng = random.Random(a.seed)
    m1 = n - k + 1
    total = R * k * (n - k)
    best = {}  # D -> (min boundary, set)
    # start: binary slice-like greedy set (grown connected by random walk)
    for Dt in range(a.dmax, a.dmin - 1, -1):
        S = {tuple(range(k))}
        while len(S) < R:
            v = rng.choice(sorted(S))
            S.add(rng.choice(neighbors(v, n)))
        cur = boundary(S, n, k) + m1 * abs(defect(S, k) - Dt)
        T = 3.0
        for step in range(a.steps):
            T = max(0.15, 3.0 * (1 - step / a.steps))
            out = rng.choice(sorted(S))
            anchor = rng.choice(sorted(S - {out})) if len(S) > 1 else out
            new = rng.choice(neighbors(anchor, n))
            if new in S:
                continue
            S2 = (S - {out}) | {new}
            D2 = defect(S2, k)
            b2 = boundary(S2, n, k)
            c2 = b2 + m1 * abs(D2 - Dt)
            if c2 <= cur or rng.random() < math.exp((cur - c2) / T):
                S, cur = S2, c2
                if D2 not in best or b2 < best[D2][0]:
                    best[D2] = (b2, sorted(S))
    print(f"A({n},{k}) R={R}  boundary = {total} - {m1}*D - X ; need boundary>={a.phi}")
    print(" D   best|N|   X=total-m1*D-|N|   X-bound=total-m1*D-phi  verdict")
    for D in sorted(best, reverse=True):
        b = best[D][0]
        X = total - m1 * D - b
        bound = total - m1 * D - a.phi
        v = "VIOLATES (boundary<phi)" if b < a.phi else "ok"
        print(f"{D:3d} {b:7d} {X:12d} {bound:14d}   {v}")


if __name__ == "__main__":
    main()
