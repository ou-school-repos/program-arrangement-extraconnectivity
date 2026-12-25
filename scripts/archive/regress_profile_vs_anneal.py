#!/usr/bin/env python3
"""Exploratory annealing check against combined profiles (archived).

Anneals low-boundary R-sets in A(8,3) and A(9,4) and reports whether the
annealed boundary falls below the combined profiles of
combined_slice_residue.build_profiles, along with the gap
(annealed min - claimed bound).  This is a heuristic search, not a proved
soundness gate, and is not wired into the regression suite.  A violation
reports a potential counterexample to the bound.
Usage: regress_profile_vs_anneal.py [restarts=6] [steps=20000] [seed=1]
"""

import math
import random
import sys
from itertools import permutations

from combined_slice_residue import build_profiles


def graph(n, k):
    V = list(permutations(range(n), k))
    idx = {v: i for i, v in enumerate(V)}
    adj = []
    for v in V:
        s = set(v)
        adj.append(
            [
                idx[v[:p] + (y,) + v[p + 1 :]]
                for p in range(k)
                for y in range(n)
                if y not in s
            ]
        )
    return adj


def boundary(adj, S):
    ss = set(S)
    return len({w for v in S for w in adj[v]} - ss)


def anneal(adj, R, restarts, steps, rng):
    best = 10**9
    nv = len(adj)
    for _ in range(restarts):
        S = [rng.randrange(nv)]
        ss = set(S)
        while len(S) < R:
            w = rng.choice(adj[rng.choice(S)])
            if w not in ss:
                S.append(w)
                ss.add(w)
        cur = boundary(adj, S)
        for it in range(steps):
            T = 2.5 * (1 - it / steps) + 0.05
            i = rng.randrange(R)
            nw = rng.choice(adj[rng.choice(S)])
            if nw in ss:
                continue
            old = S[i]
            S[i] = nw
            c = boundary(adj, S)
            if c <= cur or rng.random() < math.exp((cur - c) / T):
                ss.discard(old)
                ss.add(nw)
                cur = c
                best = min(best, cur)
            else:
                S[i] = old
        best = min(best, cur)
    return best


def main():
    restarts = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    _, p83, p94 = build_profiles(26)
    bad = 0
    for name, (n, k), prof in (("A(8,3)", (8, 3), p83), ("A(9,4)", (9, 4), p94)):
        adj = graph(n, k)
        for R in range(2, 27):
            found = anneal(adj, R, restarts, steps, rng)
            ok = found >= prof[R]
            bad += not ok
            print(
                f"{name} R={R:2d} claimed>={prof[R]:3d} annealed={found:3d} "
                f"gap={found - prof[R]:3d} {'ok' if ok else 'VIOLATION'}",
                flush=True,
            )
    print("VIOLATIONS:", bad)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
