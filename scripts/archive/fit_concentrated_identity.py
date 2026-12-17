"""Sample boundary increments for concentrated (a, 1^r) splits in A(10,5).

Builds random S = Q x {9} + {u x i : i in I}, where Q is an a-subset of
A(9,4) (symbols 0..8) containing u=(0,1,2,3) with prescribed degree
d = |N_Q(u)|, and I is an r-subset of symbols 4..8 (so r<=5).  For each
sampled degree d it collects the distinct values of
boundary(S, 10) - boundary(Q, 9) and prints them grouped by d.  It does not
fit any coefficients.
Usage: fit_concentrated_identity.py a r trials [seed]
"""

import random
import sys
from itertools import permutations

from check_concentrated_identity import boundary, nbrs


def main():
    a, r, trials = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 0)
    u = (0, 1, 2, 3)
    words = list(permutations(range(9), 4))
    un = list(nbrs(u, 9))
    rows = set()
    for _ in range(trials):
        d = rng.randint(0, min(20, a - 1))
        Q = {u} | set(rng.sample(un, d))
        pool = [w for w in words if w not in Q and w not in un]
        while len(Q) < a:
            v = rng.choice(list(Q))
            c = [w for w in nbrs(v, 9) if w not in Q and w not in un and w != u]
            Q.add(rng.choice(c) if c and rng.random() < 0.7 else rng.choice(pool))
        syms = rng.sample(range(4, 9), r)
        S = {q + (9,) for q in Q} | {u + (i,) for i in syms}
        rows.add((d, boundary(S, 10) - boundary(Q, 9)))
    by = {}
    for d, v in rows:
        by.setdefault(d, set()).add(v)
    print(sorted((d, sorted(v)) for d, v in by.items()))


if __name__ == "__main__":
    main()
