#!/usr/bin/env python3
"""Check the claim that the k=4, R=23 'protrusion' of audit_frozen_hull --families
is an artifact of a missing family, using the punctured mixed box
(K_a x Q_b^c ...) minus a vertex.

A mixed box has one coordinate with `a` symbols and `t` coordinates with 2
symbols each (disjoint pools), k = 1 + t.  Remove `punct` vertices.  Reports
R, D, X, E(R), and the diagonal ceiling mu_diag = ceil((R^2-R-X)/D) against the
scan's flagged secant ceiling for the candidate (32,70) vs top (D,X).

Usage: check_punctured_mixed_box.py [a=3] [t=3] [punct=1]
"""

import itertools
import math
import sys


def E(r):
    return sum(bin(j).count("1") for j in range(r))


def ext_dirs(V, k, nsym):
    Vs = set(V)
    mult = {}
    for p in range(k):
        seen = set()
        for v in Vs:
            used = set(v)
            for y in range(nsym):
                if y in used:
                    continue
                w = v[:p] + (y,) + v[p + 1 :]
                if w not in Vs:
                    seen.add(w)
        for w in seen:
            mult[w] = mult.get(w, 0) + 1
    return mult


def main():
    a = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    t = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    punct = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    k = 1 + t
    pools = [list(range(a))]
    nxt = a
    for _ in range(t):
        pools.append([nxt, nxt + 1])
        nxt += 2
    V = [v for v in itertools.product(*pools)]
    V = V[: len(V) - punct]  # remove the last `punct` vertices (lex order)
    R = len(V)
    U = sum(len({v[:p] + v[p + 1 :] for v in V}) for p in range(k))
    D = R * k - U
    X = sum(m - 1 for m in ext_dirs(V, k, nxt + 1).values())
    if D <= 0:
        sys.exit(
            f"D={D} <= 0 (R={R}); mu_diag undefined; use smaller punct or larger a,t"
        )
    mu_diag = math.ceil((R * R - R - X) / D)
    print(f"k={k} R={R} D={D} X={X} E(R)={E(R)}  D==E(R): {D == E(R)}")
    print(f"mu_diag(top=({D},{X})) = {mu_diag}")
    for d2, x2 in [(32, 70)]:
        if D > d2:
            print(
                f"secant ceiling of ({d2},{x2}) vs this top: "
                f"{math.ceil((x2 - X) / (D - d2))}"
            )


if __name__ == "__main__":
    main()
