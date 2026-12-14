"""Lemma R (top case): in A(n,k), m=n-k, a vertex u has degree k*m, a set Q with
a vertex of full degree and |Q| = k*m+1 equals N[u], and
|boundary(N[u])| = C(k,2) * m*(m+1)  (all vertices at distance exactly 2).
Checks the closed form by direct BFS for several (n,k).  Usage: no args.
"""

from itertools import permutations
from math import comb


def nbrs(v, n):
    k = len(v)
    for p in range(k):
        for y in range(n):
            if y not in v:
                yield v[:p] + (y,) + v[p + 1 :]


def main():
    ok = True
    for n, k in [(4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (9, 4), (10, 5)]:
        m = n - k
        u = tuple(range(k))
        N1 = set(nbrs(u, n))
        assert len(N1) == k * m
        Q = N1 | {u}
        bd = {w for v in Q for w in nbrs(v, n)} - Q
        want = comb(k, 2) * m * (m + 1)
        flag = "ok" if len(bd) == want else "MISMATCH"
        ok &= len(bd) == want
        print(f"A({n},{k}): |N[u]|={len(Q)} boundary={len(bd)} formula={want} {flag}")
    raise SystemExit(0 if ok else 1)


if __name__ == "__main__":
    main()
