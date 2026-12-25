"""Layers of A(n,k) around u by GRAPH distance.  For each distance-2 vertex x,
count neighbours at graph distance 3 (claim in notes: exactly (k-2)*m).
Also report the Hamming-distance profile of graph-distance-3 vertices (swaps have
Hamming distance 2 but graph distance 3).  Usage: check_layer_neighbours.py [n k]
"""

import sys
from collections import Counter, deque


def nbrs(v, n):
    for p in range(len(v)):
        for y in range(n):
            if y not in v:
                yield v[:p] + (y,) + v[p + 1 :]


def main():
    n, k = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (9, 4)
    m = n - k
    u = tuple(range(k))
    dist = {u: 0}
    dq = deque([u])
    while dq:
        v = dq.popleft()
        if dist[v] >= 3:
            continue
        for w in nbrs(v, n):
            if w not in dist:
                dist[w] = dist[v] + 1
                dq.append(w)

    def ham(a, b):
        return sum(x != y for x, y in zip(a, b))

    c3 = Counter()
    for x, d in dist.items():
        if d == 2:
            c3[sum(1 for w in nbrs(x, n) if dist.get(w) == 3)] += 1
    print(f"A({n},{k}): layer sizes", Counter(dist.values()))
    print(
        "distance-2 vertices by # neighbours at graph distance 3:",
        dict(c3),
        " (claim: all =",
        (k - 2) * m,
        ")",
    )
    print(
        "graph-distance-3 vertices by Hamming distance:",
        dict(Counter(ham(w, u) for w, d in dist.items() if d == 3)),
    )


if __name__ == "__main__":
    main()
