"""Check |N(S)| = 200 + |dQ| - 4*deg_Q(u) for the concentrated (21,1^5) split.

S in A(10,5): last coordinate = slice symbol.  Big slice: Q x {9}, Q a 21-set of
A(9,4) over symbols 0..8 containing u=(0,1,2,3).  Five singletons: u x {4..8}.
deg_Q(u) = number of Q-neighbours of u.  Random Q with prescribed degree d.
Usage: check_concentrated_identity.py trials [seed]
"""

import random
import sys
from itertools import permutations


def nbrs(v, n):
    for p in range(len(v)):
        for y in range(n):
            if y not in v:
                yield v[:p] + (y,) + v[p + 1 :]


def boundary(S, n):
    S = set(S)
    return len({w for v in S for w in nbrs(v, n)} - S)


def main():
    trials = int(sys.argv[1])
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    u = (0, 1, 2, 3)
    words = [w for w in permutations(range(9), 4)]
    un = list(nbrs(u, 9))
    bad = 0
    for _ in range(trials):
        d = rng.randint(0, 20)
        Q = {u} | set(rng.sample(un, d))
        local = rng.random() < 0.5
        pool = [w for w in words if w not in Q and w not in un]
        if local:  # cluster the rest near existing points to make boundaries small
            while len(Q) < 21:
                v = rng.choice(list(Q))
                c = [w for w in nbrs(v, 9) if w not in Q and w not in un and w != u]
                if c:
                    Q.add(rng.choice(c))
                else:
                    Q.add(rng.choice(pool))
        else:
            Q |= set(rng.sample(pool, 21 - len(Q)))
        dq = sum(1 for w in un if w in Q)
        S = {q + (9,) for q in Q} | {u + (i,) for i in range(4, 9)}
        lhs = boundary(S, 10)
        rhs = 200 + boundary(Q, 9) - 4 * dq
        if lhs != rhs:
            bad += 1
            if bad <= 3:
                print("MISMATCH d=", dq, "|N(S)|=", lhs, "formula=", rhs)
    print(f"{trials} sets, {bad} mismatches")
    raise SystemExit(1 if bad else 0)


if __name__ == "__main__":
    main()
