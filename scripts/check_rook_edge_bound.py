"""Exhaustive check of the rook-graph bound used for the edge profile at R = 2m+3.

Cells of a grid with rows/columns of size at most m; two cells are adjacent iff
they share a row or a column.  The claim: c = m+2 cells have at most C(m,2)+3
adjacent pairs, and c = m+1 cells at most C(m,2)+1 (m >= 3).
"""

import itertools
import sys
from math import comb


def worst(m, c, rows, cols):
    cells = [(i, j) for i in range(rows) for j in range(cols)]
    best = 0
    for sub in itertools.combinations(cells, c):
        rc = {}
        cc = {}
        for i, j in sub:
            rc[i] = rc.get(i, 0) + 1
            cc[j] = cc.get(j, 0) + 1
        if max(rc.values()) > m or max(cc.values()) > m:
            continue
        e = sum(comb(v, 2) for v in rc.values()) + sum(comb(v, 2) for v in cc.values())
        best = max(best, e)
    return best


def main():
    ok = True
    for m, rows, cols in [(3, 4, 5), (4, 5, 6)]:
        for c, bound in [(m + 2, comb(m, 2) + 3), (m + 1, comb(m, 2) + 1)]:
            w = worst(m, c, rows, cols)
            print(f"m={m} c={c}: max pairs {w}, claimed bound {bound}")
            ok &= w <= bound
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
