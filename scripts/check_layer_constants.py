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
    nu = set(nbrs(u, n))
    c = Counter()
    for v in set(permutations(range(n), k)) - {u}:
        c[(len(nu & set(nbrs(v, n))), v in nu)] += 1
    print("common nbrs with root (count, adjacent):", sorted(c.items()))


if __name__ == "__main__":
    main()
