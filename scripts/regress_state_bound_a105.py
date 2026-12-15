#!/usr/bin/env python3
"""Per-state soundness gate at A(10,5), R=26.

Anneals low-boundary 26-sets (and checks every visited set with |N|<=CAP).
For each set and each coordinate, computes the slice state (partition, P) and
asserts |N(S)| >= the combined state bound of combined_slice_residue.
The separately proved (21,1^5),P=21 state is skipped (the DP excludes it).
Usage: regress_state_bound_a105.py [restarts=4] [steps=20000] [seed=1] [cap=330] [ball]
"""

import math
import random
import sys
from collections import Counter
from functools import lru_cache
from itertools import permutations

from check_rooted_profile_bound import b_min, rooted_layered_lower
from combined_slice_residue import (
    M,
    build_profiles,
    extra_budget_bound,
    unified_slice_bound,
)
from slice_induction_bound import degree_augmented_slice_lower_bound, slice_lower_bound

R, N, K = 26, 10, 5


def make_state_bound():
    old_L, _, new94 = build_profiles(R)
    depth9 = tuple(b_min(4, 5, d)[0] for d in range(21))

    @lru_cache(maxsize=None)
    def lay9(a, e, inside):
        try:
            return rooted_layered_lower(4, 5, depth9, a, e, root_in_Q=inside)[0]
        except ValueError:
            return None

    @lru_cache(maxsize=None)
    def rb94(a, e):
        c = []
        if e <= a - 1 and (g := lay9(a, e, True)) is not None:
            c.append(max(new94[a], g))
        if e <= a:
            g = lay9(a, e, False)
            if g is not None:
                c.append(max(new94[a], g))
            elif e <= M + 1:
                c.append(new94[a])
        if e <= M + 1:
            c.append(new94[a])
        return min(c) if c else None

    @lru_cache(maxsize=None)
    def state_bound(part, P):
        terms = [new94[a] for a in part]
        ub = unified_slice_bound(5, 5, R, part, terms, P, lambda a, e: rb94(a, e))
        old = 10**9
        for d in range(0, min(20, part[0] - 1) + 1):
            g = lay9(part[0], d, True)
            rb = {(part[0], d): max(new94[part[0]], g if g is not None else 0)}
            v = degree_augmented_slice_lower_bound(5, 5, R, part, terms, P, rb, d)
            if v is not None:
                old = min(old, v)
        val = max(ub if ub is not None else -1, old if old < 10**9 else -1)
        if val < 298:
            ag = extra_budget_bound(part, P, terms, lambda a, e: rb94(a, e))
            val = max(val, ag if ag is not None else -1)
        pl = slice_lower_bound(5, 5, R, part, [old_L[4][a] for a in part], P)
        return max(val, pl if pl is not None else -1)

    return state_bound


def graph():
    V = list(permutations(range(N), K))
    idx = {v: i for i, v in enumerate(V)}
    adj = [
        [
            idx[v[:p] + (y,) + v[p + 1 :]]
            for p in range(K)
            for y in range(N)
            if y not in set(v)
        ]
        for v in V
    ]
    return V, adj


def nbd(adj, S):
    """External vertex boundary |N(S)| (not including S itself)."""
    ss = set(S)
    return len({w for v in S for w in adj[v]} - ss)


def states(V, S):
    out = []
    for p in range(K):
        groups = {}
        for v in S:
            groups.setdefault(V[v][p], set()).add(V[v][:p] + V[v][p + 1 :])
        part = tuple(sorted((len(g) for g in groups.values()), reverse=True))
        P = len(set().union(*groups.values()))
        out.append((part, P))
    return out


def main():
    a = sys.argv[1:]
    restarts = int(a[0]) if a else 4
    steps = int(a[1]) if len(a) > 1 else 20000
    rng = random.Random(int(a[2]) if len(a) > 2 else 1)
    cap = int(a[3]) if len(a) > 3 else 330
    sb = make_state_bound()
    V, adj = graph()
    nv = len(V)
    idx = {v: i for i, v in enumerate(V)}
    seen, viol, minN = Counter(), [], 10**9
    tight = {}

    def check(S, n):
        for part, P in states(V, S):
            if part == (21, 1, 1, 1, 1, 1) and P == 21:
                continue
            b = sb(part, P)
            seen[(part, P)] += 1
            tight[(part, P)] = min(tight.get((part, P), 10**9), n - b)
            if n < b:
                viol.append((n, b, part, P))

    for _ in range(restarts):
        # Start from the closed neighbourhood of a vertex (|N| = 300): near
        # the optimum, where an unsound state bound would be violated.
        if len(sys.argv) > 5 and sys.argv[5] == "ball":
            # Binary Hamming ball (boundary 298) under a random relabelling.
            sym = rng.sample(range(N), N)
            S = [
                idx[tuple(sym[K + p] if (i >> p) & 1 else sym[p] for p in range(K))]
                for i in range(R)
            ]
        else:
            c0 = rng.randrange(nv)
            S = [c0, *adj[c0]]
        ss = set(S)
        cur = nbd(adj, S)
        minN = min(minN, cur)
        check(S, cur)
        for it in range(steps):
            T = 1.5 * (1 - it / steps) + 0.5
            i = rng.randrange(R)
            nw = rng.choice(adj[rng.choice(S)])
            if nw in ss:
                continue
            old = S[i]
            S[i] = nw
            c = nbd(adj, S)
            if c <= cur or rng.random() < math.exp((cur - c) / T):
                ss.discard(old)
                ss.add(nw)
                cur = c
                minN = min(minN, cur)
                if cur <= cap:
                    check(S, cur)
            else:
                S[i] = old
        print(f"restart done, final |N|={cur}, min so far {minN}", flush=True)
    print("distinct states checked:", len(seen), "visits:", sum(seen.values()))
    worst = sorted(tight.items(), key=lambda kv: kv[1])[:8]
    print("tightest (N - bound):", worst)
    print("min |N| seen:", minN, "VIOLATIONS:", len(viol))
    for v in viol[:10]:
        print("VIOLATION", v)
    sys.exit(1 if viol else 0)


if __name__ == "__main__":
    main()
