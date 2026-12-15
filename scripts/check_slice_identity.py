#!/usr/bin/env python3
"""Exact check of |N(S)| = (m+1)P - R + sum_i |dQ_i \\ P| on random sets.

S in A(n,k), sliced by coordinate p; Q_i = projection words with symbol i
(words in A(n-1,k-1) over the alphabet minus i), P = union of the Q_i.
Usage: check_slice_identity.py [n=10] [k=5] [trials=300] [seed=1]
"""

import random
import sys
from itertools import permutations


def nbrs(v, n):
    s = set(v)
    return [
        v[:p] + (y,) + v[p + 1 :] for p in range(len(v)) for y in range(n) if y not in s
    ]


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    trials = int(sys.argv[3]) if len(sys.argv) > 3 else 300
    rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    m = n - k
    bad = 0
    for _ in range(trials):
        R = rng.randint(2, 30)
        v0 = tuple(rng.sample(range(n), k))
        S = {v0}
        while len(S) < R:
            S.add(rng.choice(nbrs(rng.choice(list(S)), n)))
        N = {w for v in S for w in nbrs(v, n)} - S
        p = k - 1
        Q = {}
        for v in S:
            Q.setdefault(v[p], set()).add(v[:p])
        P = set().union(*Q.values())
        total = 0
        for i, q in Q.items():
            # neighbours in A(n-1,k-1) on alphabet without symbol i
            bd = set()
            for w in q:
                for x in nbrs(w, n):
                    if i not in x and x not in q:
                        bd.add(x)
            total += len(bd - P)
        rhs = (m + 1) * len(P) - R + total
        bad += len(N) != rhs
    print(f"A({n},{k}) failures {bad} of {trials}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
