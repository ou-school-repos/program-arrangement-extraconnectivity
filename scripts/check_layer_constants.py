#!/usr/bin/env python3
"""BFS layer constants of A(n,k) from a root, for porting the rooted bound.

Prints layer sizes, the min/max number of L3 neighbours of an L2 vertex, the
max number of L3 neighbours two L2 vertices share, and the max common
neighbours of two vertices (adjacent / non-adjacent).
Usage: check_layer_constants.py n k
"""

import sys
from collections import Counter
from itertools import permutations

from check_concentrated_identity import nbrs


def main():
    n, k = int(sys.argv[1]), int(sys.argv[2])
    u = tuple(range(k))
    dist = {u: 0}
    frontier = [u]
    while frontier:
        nxt = []
        for v in frontier:
            for w in nbrs(v, n):
                if w not in dist:
                    dist[w] = dist[v] + 1
                    nxt.append(w)
        frontier = nxt
    print("layers", sorted(Counter(dist.values()).items()))
    l2 = [v for v, d in dist.items() if d == 2]
    up = {v: {w for w in nbrs(v, n) if dist[w] == 3} for v in l2}
    print("L3 nbrs of L2:", sorted(Counter(len(s) for s in up.values()).items()))
    share = Counter()
    for i, v in enumerate(l2):
        for w in l2[i + 1 :]:
            share[len(up[v] & up[w])] += 1
    print("L3 shared by L2 pairs:", sorted(share.items()))
    H = {v for v, d in dist.items() if d >= 3}
    h_nbrs = {v: set(nbrs(v, n)) & H for v in H}
    swaps = set()
    for p in range(k):
        for q in range(p + 1, k):
            v = list(u)
            v[p], v[q] = v[q], v[p]
            swaps.add(tuple(v))
    assert swaps <= H
    high = H - swaps
    print("H size", len(H), "swap count", len(swaps))
    print("H-degree histogram", sorted(Counter(map(len, h_nbrs.values())).items()))
    print("swap H-degrees", sorted(len(h_nbrs[v]) for v in swaps))
    high_degrees = [len(h_nbrs[v]) for v in high]
    print(
        "minimum non-swap H-degree",
        min(high_degrees) if high_degrees else "no non-swaps",
    )
    swap_overlaps = [
        len(h_nbrs[a] & h_nbrs[b])
        for i, a in enumerate(sorted(swaps))
        for b in sorted(swaps)[i + 1 :]
    ]
    assert not any(swap_overlaps)
    print("swap H-neighbourhood overlaps", swap_overlaps)
    h_codegree = Counter()
    for i, v in enumerate(sorted(H)):
        for w in sorted(H)[i + 1 :]:
            h_codegree[len(h_nbrs[v] & h_nbrs[w])] += 1
    print("H codegree histogram", sorted(h_codegree.items()))
    assert max(h_codegree, default=0) <= 4

    if (n, k) == (8, 3):
        assert len(H) == 230
        assert sorted(len(h_nbrs[v]) for v in swaps) == [5, 5, 5]
        assert min(map(len, (h_nbrs[v] for v in high))) == 12
        assert all(sum(v in h_nbrs[w] for w in swaps) <= 1 for v in high)
    nu = set(nbrs(u, n))
    c = Counter()
    for v in set(permutations(range(n), k)) - {u}:
        c[(len(nu & set(nbrs(v, n))), v in nu)] += 1
    print("common nbrs with root (count, adjacent):", sorted(c.items()))


if __name__ == "__main__":
    main()
