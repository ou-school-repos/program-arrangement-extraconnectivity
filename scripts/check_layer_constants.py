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
from math import factorial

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
    layer_sizes = Counter(dist.values())
    print("layers", sorted(layer_sizes.items()))
    assert len(dist) == factorial(n) // factorial(n - k)
    expected_layers = {
        (9, 4): Counter({0: 1, 1: 20, 2: 180, 3: 846, 4: 1748, 5: 226, 6: 3}),
        (8, 3): Counter({0: 1, 1: 15, 2: 90, 3: 213, 4: 17}),
    }
    if (n, k) in expected_layers:
        assert layer_sizes == expected_layers[(n, k)]
    l2 = [v for v, d in dist.items() if d == 2]
    up = {v: {w for w in nbrs(v, n) if dist[w] == 3} for v in l2}
    l3_degrees = Counter(len(s) for s in up.values())
    print("L3 nbrs of L2:", sorted(l3_degrees.items()))
    share = Counter()
    for i, v in enumerate(l2):
        for w in l2[i + 1 :]:
            share[len(up[v] & up[w])] += 1
    print("L3 shared by L2 pairs:", sorted(share.items()))
    if (n, k) == (9, 4):
        assert min(l3_degrees) >= 10 and max(l3_degrees) <= 11
        assert max(share) <= 1
    elif (n, k) == (8, 3):
        assert min(l3_degrees) >= 5 and max(l3_degrees) <= 6
        assert max(share) <= 1
    H = {v for v, d in dist.items() if d >= 3}
    h_nbrs = {v: set(nbrs(v, n)) & H for v in H}
    swaps = set()
    for p in range(k):
        for q in range(p + 1, k):
            v = list(u)
            v[p], v[q] = v[q], v[p]
            swaps.add(tuple(v))
    assert swaps <= H
    assert all(b not in h_nbrs[a] for a in swaps for b in swaps if a != b)
    high = H - swaps
    print("H size", len(H), "swap count", len(swaps))
    h_degree_histogram = Counter(map(len, h_nbrs.values()))
    print("H-degree histogram", sorted(h_degree_histogram.items()))
    swap_degrees = sorted(len(h_nbrs[v]) for v in swaps)
    print("swap H-degrees", swap_degrees)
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
    assert all(sum(v in h_nbrs[w] for w in swaps) <= 1 for v in H)
    print("swap H-neighbourhood overlaps", swap_overlaps)
    h_codegree = Counter()
    for i, v in enumerate(sorted(H)):
        for w in sorted(H)[i + 1 :]:
            h_codegree[len(h_nbrs[v] & h_nbrs[w])] += 1
    print("H codegree histogram", sorted(h_codegree.items()))
    assert max(h_codegree, default=0) <= 4

    if (n, k) == (9, 4):
        assert len(H) == 2823 and len(swaps) == 6
        assert swap_degrees == [10] * 6
        assert all(sum(v in h_nbrs[w] for w in swaps) <= 1 for v in H)
        assert min(high_degrees) == 17
        assert h_degree_histogram == Counter(
            {10: 6, 17: 240, 18: 480, 19: 120, 20: 1977}
        )
    elif (n, k) == (8, 3):
        assert len(H) == 230
        assert len(swaps) == 3
        assert swap_degrees == [5, 5, 5]
        assert all(b not in h_nbrs[a] for a in swaps for b in swaps if a != b)
        assert min(map(len, (h_nbrs[v] for v in high))) == 12
        assert all(sum(v in h_nbrs[w] for w in swaps) <= 1 for v in high)
    nu = set(nbrs(u, n))
    c = Counter()
    for v in set(permutations(range(n), k)) - {u}:
        c[(len(nu & set(nbrs(v, n))), v in nu)] += 1
    print("common nbrs with root (count, adjacent):", sorted(c.items()))


if __name__ == "__main__":
    main()
