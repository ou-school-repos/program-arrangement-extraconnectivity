#!/usr/bin/env python3
"""Check small-slack boundary values behind the cube-closure plateau claim
kappa_{2^k-2} = kappa_{2^k-1} (not the large-slack theorem; kappa is not computed).

For k=2 (exhaustive): minimum vertex boundary Phi(R) over all R-subsets of A(n,2) for
R = 2^k-1 and 2^k, against the formulas  |bd Q_k| = k*2^(k-1)*(m-1)  and
|bd HB_{2^k-1}| = |bd Q_k| + 1  (m = n-k).  For k=3,4 only the formula arithmetic is
checked (exhaustive search is too large): score identity with E and X(HB).
The Lean plateau theorem kappa_{2^K-2} = kappa_{2^K-1} is separate: it needs
large slack m >= (2^K K)^4 and is not verified here (kappa is never computed).
Usage: check_cube_plateau.py [N=7]
"""

import itertools
import sys


def E(r):
    return sum(bin(j).count("1") for j in range(r))


def boundary(S, k, n):
    Sset = set(S)
    out = set()
    for v in Sset:
        for p in range(k):
            for y in range(n):
                if y in v:
                    continue
                w = v[:p] + (y,) + v[p + 1 :]
                if w not in Sset:
                    out.add(w)
    return len(out)


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    k, m = 2, n - 2
    verts = list(itertools.permutations(range(n), k))
    q = k * 2 ** (k - 1) * (m - 1)
    expected = {3: q + 1, 4: q}  # |bd HB_3| claim, |bd Q_2| formula
    for R in (3, 4):
        best = min(boundary(S, k, n) for S in itertools.combinations(verts, R))
        print(f"k=2 n={n} R={R}: Phi={best} expected={expected[R]}")
        assert best == expected[R], (R, best, expected[R])
    print(f"formula |bd Q_2| = {q}; |bd HB_3| claim = {q + 1}")
    for kk in (3, 4):
        R = 2**kk
        mm = 5
        qb = kk * 2 ** (kk - 1) * (mm - 1)
        # HB_{R-1}: D = E(R-1), X claimed = kk-1; score identity gives boundary
        hb = (R - 1) * kk * mm - (mm + 1) * E(R - 1) - (kk - 1)
        print(f"k={kk}: |bd Q_k|={qb}  |bd HB_(2^k-1)| (X=k-1) = {hb}  diff={hb - qb}")


if __name__ == "__main__":
    main()
