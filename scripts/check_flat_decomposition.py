"""Independent check of the 2-flat decomposition of D and X in A(n,k).

Definitions (m=n-k): a line = fix all coords but one; it has m+1 vertices.
D = sum over lines L meeting S of (t_L - 1);  X = sum over external w of (mu_w - 1),
mu_w = number of lines through w meeting S;  |N| = R*k*m - (m+1)D - X.
A 2-flat fixes all coords but {p,q}: a board over the m+2 free symbols, rows =
value at p, columns = value at q, diagonal removed.  With b=|S∩F|, rho/c =
occupied rows/cols, delta = diagonal cells in occupied-row x occupied-col:
   (k-1) D = sum_F (2b - rho - c)
   sum_F (rho*c - b - delta) = sum_w C(mu_w, 2),  so  X = that - sum_w C(mu_w-1, 2).
Usage: check_flat_decomposition.py n k trials [seed]
"""

import random
import sys
from collections import defaultdict
from itertools import combinations, permutations
from math import comb


def check(S, n, k):
    S = set(S)
    m = n - k
    R = len(S)
    # lines
    lines = defaultdict(int)
    for v in S:
        for p in range(k):
            lines[(p, v[:p] + v[p + 1 :])] += 1
    D = sum(t - 1 for t in lines.values())
    mul = defaultdict(set)  # external w -> set of lines through w meeting S
    for v in S:
        for p in range(k):
            for y in range(n):
                if y not in v:
                    w = v[:p] + (y,) + v[p + 1 :]
                    if w not in S:
                        mul[w].add((p, v[:p] + v[p + 1 :]))
    mu = {w: len(ls) for w, ls in mul.items()}
    X = sum(x - 1 for x in mu.values())
    N = len(mu)
    assert N == R * k * m - (m + 1) * D - X, "boundary identity"
    corr = sum(comb(x - 1, 2) for x in mu.values())
    # flats
    flats = defaultdict(list)
    for v in S:
        for p, q in combinations(range(k), 2):
            key = (p, q, tuple(v[i] for i in range(k) if i not in (p, q)))
            flats[key].append((v[p], v[q]))
    sd = sx = 0
    for (p, q, fixed), cells in flats.items():
        rows = {a for a, _ in cells}
        cols = {b for _, b in cells}
        delta = len(rows & cols)
        b = len(cells)
        sd += 2 * b - len(rows) - len(cols)
        sx += len(rows) * len(cols) - b - delta
    assert sd == (k - 1) * D, ("D", sd, (k - 1) * D)
    assert sx - corr == X, ("X", sx, corr, X)
    return N, D, X


def main():
    n, k, trials = map(int, sys.argv[1:4])
    if not 0 < k < n:
        sys.exit("need 0 < k < n (with k = n no vertex has a neighbour)")
    rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 0)
    V = list(permutations(range(n), k))
    for _ in range(trials):
        R = rng.randint(1, min(len(V), 3 * n))
        # clustered sets give nontrivial flats
        S = {rng.choice(V)}
        while len(S) < R:
            v = rng.choice(list(S))
            p = rng.randrange(k)
            y = rng.randrange(n)
            if y not in v:
                S.add(v[:p] + (y,) + v[p + 1 :])
        check(S, n, k)
    print(f"A({n},{k}): {trials} random clustered sets pass")


if __name__ == "__main__":
    main()
