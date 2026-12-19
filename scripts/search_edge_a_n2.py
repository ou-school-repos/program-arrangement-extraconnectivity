#!/usr/bin/env python3
"""Look for sets in A(n,2) with more induced edges than row filling.

A set is a set of off-diagonal cells; its induced edges are the pairs sharing a
row or a column. Local search moves one cell at a time, from random starts.
A hit is a proven counterexample; no hit proves nothing.
"""

import random
import time
from math import comb


def row_fill(n):
    """Induced edges of the row-filling order, for every size 0..n(n-1)."""
    cols, out = [0] * n, [0]
    for row in range(n):
        order = sorted((c for c in range(n) if c != row), key=lambda c: -cols[c])
        for filled, col in enumerate(order):
            out.append(out[-1] + filled + cols[col])
            cols[col] += 1
    return out


def climb(n, size, rng):
    """Best induced-edge count found by one randomized hill climb."""
    cells = [(i, j) for i in range(n) for j in range(n) if i != j]
    chosen = set(rng.sample(cells, size))
    r = [sum(i == x for i, _ in chosen) for x in range(n)]
    c = [sum(j == x for _, j in chosen) for x in range(n)]
    while True:
        i, j = min(chosen, key=lambda p: (r[p[0]] + c[p[1]], rng.random()))
        lost = r[i] + c[j] - 2
        r[i] -= 1
        c[j] -= 1
        free = [p for p in cells if p not in chosen]
        row, col = max(free, key=lambda p: (r[p[0]] + c[p[1]], rng.random()))
        if r[row] + c[col] <= lost:
            r[i] += 1
            c[j] += 1
            return sum(comb(x, 2) for x in r + c), sorted(chosen)
        chosen.remove((i, j))
        chosen.add((row, col))
        r[row] += 1
        c[col] += 1


def blocks(n):
    """Rectangles: rows 0..a-1, columns from start, overlap removed by diagonal."""
    for a in range(1, n + 1):
        for start in range(0, n):
            rows, cols, size = [0] * n, [0] * n, 0
            for j in [(start + t) % n for t in range(n)]:
                for i in range(a):
                    if i != j:
                        # cells are added one at a time, so every prefix counts
                        yield size + 1, sum_pairs(rows, cols) + rows[i] + cols[j]
                        rows[i] += 1
                        cols[j] += 1
                        size += 1


def sum_pairs(rows, cols):
    return sum(comb(x, 2) for x in rows + cols)


def check_blocks(limit):
    for n in range(6, limit + 1):
        target = row_fill(n)
        hits = [
            (s, v - target[s])
            for s, v in blocks(n)
            if s <= n * (n - 1) // 2 and v > target[s]
        ]
        if hits:
            print(f"blocks beat row filling first at n={n}: {hits[:4]}", flush=True)
            return
    print(f"no block prefix beats row filling for n<={limit}")


def main():
    check_blocks(40)
    rng, start = random.Random(1), time.time()
    for n in range(6, 15):
        target, hits = row_fill(n), {}
        sizes = range(2, n * (n - 1) // 2 + 1)
        for size in sizes:
            for _ in range(60):
                value, cells = climb(n, size, rng)
                if value > target[size]:
                    hits[size] = (value - target[size], cells)
                    break
        print(
            f"n={n}: sizes beating row filling: "
            f"{[(s, g) for s, (g, _) in hits.items()]}",
            flush=True,
        )
        if hits:
            size = min(hits)
            print(f"  smallest witness R={size}: {hits[size][1]}", flush=True)
        if time.time() - start > 45:
            break


if __name__ == "__main__":
    main()
