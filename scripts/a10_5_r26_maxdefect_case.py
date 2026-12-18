"""A(10,5), R=26: boundary of every maximum-defect (D=57) 26-set.

By symbol rigidity + the box corollary, a maximum-defect 26-set in A(10,5) lies
in an all-sides-2 box in 5 coordinates (3*2^3=24<26 rules out the 3-sided
shape), and injectivity forces the 5 symbol pairs to be disjoint. So every such
set is S_T = {x in {0,1}^5} \\ T embedded as x -> (2q + x_q)_q, where T is a
6-subset of Q_5 with e(T)=7 edges (e(S)=80-5*6+e(T)=57).

This script enumerates all such T (no symmetry reduction beyond pinning
nothing), builds S_T in A(10,5), computes its exact external vertex boundary,
and reports the distribution. It does NOT assume shellability.
"""

import itertools
from collections import Counter

N, K, R = 10, 5, 26


def edges_in(T):
    """Hypercube edges inside the vertex set T (bitmask ints)."""
    s = set(T)
    return sum(1 for x in T for b in range(K) if x ^ (1 << b) in s and x < x ^ (1 << b))


def embed(x):
    """Binary word -> arrangement vertex with disjoint symbol pairs."""
    return tuple(2 * q + ((x >> q) & 1) for q in range(K))


def boundary(S):
    """External vertex boundary of S in A(N,K)."""
    Sset = set(S)
    nb = set()
    for v in S:
        used = set(v)
        for i in range(K):
            for y in range(N):
                if y not in used:
                    w = v[:i] + (y,) + v[i + 1 :]
                    if w not in Sset:
                        nb.add(w)
    return len(nb)


def main():
    cube = range(1 << K)
    dist = Counter()
    witness = {}
    count = 0
    for T in itertools.combinations(cube, 6):
        if edges_in(T) != 7:
            continue
        count += 1
        S = [embed(x) for x in cube if x not in set(T)]
        assert len(S) == R
        b = boundary(S)
        dist[b] += 1
        witness.setdefault(b, T)
    print(f"6-subsets of Q_5 with 7 edges: {count}")
    print("boundary distribution:", dict(sorted(dist.items())))
    print(
        "min boundary over box-form D=57 sets (conditional reduction):",
        min(dist),
        "witness T:",
        witness[min(dist)],
    )


if __name__ == "__main__":
    main()
