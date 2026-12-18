#!/usr/bin/env python3
"""Verify the graph-distance local facts used in the rooted layered bound.

Cell: A(9,4), root u=(0,1,2,3).  Layers are GRAPH-distance layers L_i around
u.  The script checks:
  * layer sizes and Hamming-distance breakdown (the six pure swaps are in L3,
    at Hamming distance 2 but not graph distance 2);
  * every L2 vertex has 10 or 11 neighbours in L3 (minimum 10);
  * two L2 vertices share at most one L3-neighbour;
  * L3 -> L2 degrees: 1,2,3 for non-swaps and 10 for the six swaps;
  * the swaps are mutually nonadjacent, have H-degree 10 (all in L4), and
    their H-neighbourhoods are pairwise disjoint;
  * H = layers >= 3 has degrees 10 for swaps and >= 17 for non-swaps;
  * any two vertices of H have at most 4 common neighbours in H.
"""

from collections import Counter, deque
from itertools import permutations


def main():
    n, k = 9, 4
    u = tuple(range(k))
    verts = list(permutations(range(n), k))
    idx = {v: i for i, v in enumerate(verts)}
    V = len(verts)
    adjmask = [0] * V
    adjlist = [[] for _ in range(V)]
    for i, v in enumerate(verts):
        used = set(v)
        m = 0
        lst = []
        for p in range(k):
            for y in range(n):
                if y not in used:
                    w = v[:p] + (y,) + v[p + 1 :]
                    j = idx[w]
                    m |= 1 << j
                    lst.append(j)
        adjmask[i] = m
        adjlist[i] = lst

    ui = idx[u]
    dist = [-1] * V
    dist[ui] = 0
    dq = deque([ui])
    while dq:
        x = dq.popleft()
        for y in adjlist[x]:
            if dist[y] < 0:
                dist[y] = dist[x] + 1
                dq.append(y)

    layers = Counter(dist)
    print("graph-distance layer sizes:", dict(sorted(layers.items())))

    def ham_to_u(v):
        return sum(v[p] != u[p] for p in range(k))

    print(
        "layer x Hamming distance:",
        dict(
            sorted(Counter((dist[i], ham_to_u(v)) for i, v in enumerate(verts)).items())
        ),
    )

    L2 = [i for i in range(V) if dist[i] == 2]
    L3 = [i for i in range(V) if dist[i] == 3]
    H = [i for i in range(V) if dist[i] >= 3]
    L3mask = sum(1 << i for i in L3)
    Hmask = sum(1 << i for i in H)

    deg23 = Counter((adjmask[i] & L3mask).bit_count() for i in L2)
    assert min(deg23) == 10 and max(deg23) == 11
    print("L2 -> L3 degree distribution:", dict(sorted(deg23.items())))

    L3sets = [(adjmask[i] & L3mask) for i in L2]
    max_ov = 0
    ov_hist = Counter()
    for i in range(len(L3sets)):
        for j in range(i + 1, len(L3sets)):
            ov = (L3sets[i] & L3sets[j]).bit_count()
            ov_hist[ov] += 1
            max_ov = max(max_ov, ov)
    assert max_ov == 1
    print(
        "pairwise L2 L3-neighbourhood intersection max:",
        max_ov,
        "hist:",
        dict(sorted(ov_hist.items())),
    )

    L2mask = sum(1 << i for i in L2)
    swaps = [i for i in L3 if ham_to_u(verts[i]) == 2]
    assert len(swaps) == 6
    deg32 = Counter((adjmask[i] & L2mask).bit_count() for i in L3)
    assert deg32 == Counter({1: 120, 2: 480, 3: 240, 10: 6})
    print("L3 -> L2 degree distribution:", dict(sorted(deg32.items())))
    for s in swaps:
        assert (adjmask[s] & L2mask).bit_count() == 10
        assert (adjmask[s] & L3mask).bit_count() == 0
        assert (adjmask[s] & Hmask).bit_count() == 10
    assert all(not ((adjmask[a] >> b) & 1) for a in swaps for b in swaps if a != b)
    swap_hsets = [adjmask[s] & Hmask for s in swaps]
    for i in range(len(swaps)):
        for j in range(i + 1, len(swaps)):
            assert (swap_hsets[i] & swap_hsets[j]) == 0
    print(
        "swaps: count 6, H-degree 10, pairwise nonadjacent, H-neighbourhoods disjoint"
    )

    Hdegrees = Counter((adjmask[i] & Hmask).bit_count() for i in H)
    assert Hdegrees[10] == 6 and min(d for d in Hdegrees if d != 10) >= 17
    print("H-degrees:", dict(sorted(Hdegrees.items())))

    Hm = [(adjmask[i] & Hmask) for i in H]
    max_common = 0
    common_hist = Counter()
    for i in range(len(H)):
        mi = Hm[i]
        for j in range(i + 1, len(H)):
            c = (mi & Hm[j]).bit_count()
            common_hist[c] += 1
            if c > max_common:
                max_common = c
    assert max_common == 4
    print(
        "pair common H-neighbours max:",
        max_common,
        "hist:",
        dict(sorted(common_hist.items())),
    )
    print("all rooted layer-structure assertions passed.")


if __name__ == "__main__":
    main()
