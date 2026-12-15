#!/usr/bin/env python3
"""Annealing check of the A(8,3) rooted bound beyond the closed ball.

For root u of Q-degree exactly d and |Q|=a, anneal the free points (outside
N[u]) and the choice of the d neighbours; assert rooted83(a,d,True) <= found.
Usage: check_rooted83_anneal.py [trials=20] [steps=3000] [seed=1]
"""

import math
import random
import sys

from check_concentrated_identity import nbrs
from combined_slice_residue import rooted83

N, K = 8, 3


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    u = tuple(range(K))
    nu = list(nbrs(u, N))
    nus = set(nu)
    nb = {}

    def nb_of(v):
        if v not in nb:
            nb[v] = list(nbrs(v, N))
        return nb[v]

    def bd(Q):
        return len({w for v in Q for w in nb_of(v)} - Q)

    bad = 0
    for a in range(8, 27, 3):
        for d in range(5, min(15, a - 1) + 1):
            t = a - 1 - d
            lb = rooted83(a, d, True)
            if lb is None:
                continue
            best = 10**9
            for _ in range(trials):
                A = set(rng.sample(nu, d))
                F = set()
                while len(F) < t:
                    base = rng.choice([u, *A, *F])
                    w = rng.choice(nb_of(base))
                    if w != u and w not in nus and w not in F:
                        F.add(w)
                cur = bd({u} | A | F)
                for it in range(steps):
                    T = 2.0 * (1 - it / steps) + 0.05
                    if rng.random() < 0.5 and F:
                        old = rng.choice(list(F))
                        new = rng.choice(nb_of(rng.choice([u, *A, *F])))
                        if new == u or new in nus or new in F:
                            continue
                        F2, A2 = (F - {old}) | {new}, A
                    else:
                        old = rng.choice(list(A))
                        new = rng.choice(nu)
                        if new in A:
                            continue
                        F2, A2 = F, (A - {old}) | {new}
                    c = bd({u} | A2 | F2)
                    if c <= cur or rng.random() < math.exp((cur - c) / T):
                        A, F, cur = A2, F2, c
                        best = min(best, cur)
                best = min(best, cur)
            ok = lb <= best
            bad += not ok
            print(
                f"a={a:2d} d={d:2d} bound={lb:3d} annealed={best:3d} "
                f"{'ok' if ok else 'VIOLATION'}",
                flush=True,
            )
    raise SystemExit(1 if bad else 0)


if __name__ == "__main__":
    main()
