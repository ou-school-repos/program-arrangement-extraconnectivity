#!/usr/bin/env python3
"""Exact min boundary of an R-set in A(n,2) for ALL n, R, vs candidate formulas.

Candidates:
  paste  - the two-piece closed form (cases R <= n^2/4 and R > n^2/4).
  opt    - min over pool sizes (a,b) with a*b - max(0,a+b-n) >= R of
           (n-1)(a+b) - R - (a*b - max(0,a+b-n)),  a,b <= n.
Brute force enumerates every subset of the n(n-1) vertices (n <= 5), or all
R-subsets for n = 6 with R <= RMAX6.

Usage: check_k2_all_n.py [RMAX6]
"""

import itertools
import sys
from functools import lru_cache


def G(t: int) -> int:
    return t * t // 4


def sstar(r: int) -> int:
    return next(t for t in range(4 * r + 2) if 4 * r <= t * t)


def paste(n: int, r: int) -> int:
    if r <= G(n):
        s = sstar(r)
        return (n - 1) * s - r - G(s)
    s = sstar(r + 1 - n)
    return (n - 1) * (s + 1) - r - G(s)


@lru_cache(maxsize=None)
def opt_table(n: int) -> tuple[int | None, ...]:
    """All opt(n, r) for r=1..n(n-1) in O(n^2) total.

    For a pool pair (a,b) with grid capacity g and base
    H=(n-1)(a+b)-g, the cost at volume r<=g is H-r. Taking a suffix minimum
    of H over capacities g>=r gives min(H)-r simultaneously for every r.
    """
    maxr = n * (n - 1)
    by_grid: list[int | None] = [None] * (maxr + 1)
    for a in range(1, n + 1):
        for b in range(a, n + 1):
            grid = a * b - max(0, a + b - n)
            if grid < 1:
                continue
            h = (n - 1) * (a + b) - grid
            if by_grid[grid] is None or h < by_grid[grid]:
                by_grid[grid] = h
    out: list[int | None] = [None] * (maxr + 1)
    best_h = None
    for r in range(maxr, 0, -1):
        h = by_grid[r]
        if h is not None and (best_h is None or h < best_h):
            best_h = h
        if best_h is not None:
            out[r] = best_h - r
    return tuple(out)


def opt(n: int, r: int) -> int:
    value = opt_table(n)[r]
    assert value is not None
    return value


def nbr_masks(n):
    verts = [(x, y) for x in range(n) for y in range(n) if x != y]
    idx = {v: i for i, v in enumerate(verts)}
    nb = [0] * len(verts)
    for v in verts:
        for w in verts:
            if w != v and (w[0] == v[0]) != (w[1] == v[1]):
                nb[idx[v]] |= 1 << idx[w]
    return nb


def exact_all(n):
    """best[r] over all subsets (n<=5)."""
    nb = nbr_masks(n)
    m = len(nb)
    best = {}
    for mask in range(1, 1 << m):
        cover = 0
        mm = mask
        while mm:
            low = mm & -mm
            cover |= nb[low.bit_length() - 1]
            mm ^= low
        r = bin(mask).count("1")
        b = bin(cover & ~mask).count("1")
        if r not in best or b < best[r]:
            best[r] = b
    return best


def exact_r(n, r):
    nb = nbr_masks(n)
    best = None
    for sub in itertools.combinations(range(len(nb)), r):
        mask = 0
        cover = 0
        for i in sub:
            mask |= 1 << i
            cover |= nb[i]
        b = bin(cover & ~mask).count("1")
        if best is None or b < best:
            best = b
    return best


def main():
    rmax6 = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    bp = bo = tot = 0
    for n in range(2, 6):
        ex = exact_all(n)
        for r in range(1, n * (n - 1) + 1):
            tot += 1
            p, o, e = paste(n, r), opt(n, r), ex[r]
            bp += p != e
            bo += o != e
            if p != e or o != e:
                print(f"n={n} R={r} exact={e} paste={p} opt={o}")
    for r in range(1, rmax6 + 1):
        tot += 1
        e, p, o = exact_r(6, r), paste(6, r), opt(6, r)
        bp += p != e
        bo += o != e
        if p != e or o != e:
            print(f"n=6 R={r} exact={e} paste={p} opt={o}")
    cross = [
        (n, r)
        for n in range(2, 80)
        for r in range(1, n * (n - 1) + 1)
        if paste(n, r) != opt_table(n)[r]
    ]
    print(f"paste vs opt disagreements for n<80, all R: {len(cross)}")
    bp += len(cross)
    print(f"cases={tot} paste_mismatch={bp} opt_mismatch={bo}")
    sys.exit(1 if (bp or bo) else 0)


if __name__ == "__main__":
    main()
