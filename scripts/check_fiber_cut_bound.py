#!/usr/bin/env python3
"""Check lead 1 for the kappa_g bridge: every fiber over a root of C lies in
C u boundary(C), so (m+1)*U_p(C) <= |C| + |bd C| for each coordinate p, and
summing over p with the exact multiplicities gives the score identity
   |bd| + X + (m+1)*D = R*k*m   (ext = |bd| + X = sum of boundary multiplicities),
equivalently ext + (m+1)*D = R*k*m.
In fact the fiber count is an EXACT equality per coordinate,
(m+1)U_p = |C| + #{w in bd : p in mult(w)}, so lead 1 is the score identity
itself and adds nothing new. Reports equality failures; exits 1 if any.
Usage: check_fiber_cut_bound.py [K=3] [N=7] [TRIALS=300] [SEED=1]
"""

import itertools
import random
import sys


def main():
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    T = int(sys.argv[3]) if len(sys.argv) > 3 else 300
    random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    if not (1 <= K <= N and N >= 2):
        sys.exit(
            f"usage: {sys.argv[0]} [K=3] [N=7] [TRIALS=300] [SEED=1]  "
            "(need 1<=K<=N, N>=2)"
        )
    m = N - K
    allv = list(itertools.permutations(range(N), K))
    bad_fiber = 0
    for _ in range(T):
        R = random.randint(1, min(60, len(allv) // 2))
        C = set(random.sample(allv, R))
        mult = {}
        for v in C:
            for p in range(K):
                for y in range(N):
                    if y in v:
                        continue
                    w = v[:p] + (y,) + v[p + 1 :]
                    if w not in C:
                        mult.setdefault(w, set()).add(p)
        U = [len({v[:p] + v[p + 1 :] for v in C}) for p in range(K)]
        for p in range(K):
            # a root fiber has m+1 vertices, each in C or adjacent to C via p: EXACT
            if (m + 1) * U[p] != R + sum(1 for sset in mult.values() if p in sset):
                bad_fiber += 1

    print(f"K={K} N={N} trials={T}: fiber-equality failures={bad_fiber}")
    return 1 if bad_fiber else 0


if __name__ == "__main__":
    sys.exit(main())
