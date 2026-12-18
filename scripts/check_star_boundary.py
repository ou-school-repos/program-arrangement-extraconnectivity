#!/usr/bin/env python3
"""Brute-force check of the partial-star boundary formula in A(n,K).

Star: center (0..K-1), a_p leaves along coordinate p using free symbols
K..n-1 (m = n-K of them).  Claimed:
    X(S)   = sum_{p<q} a_p a_q - sum_s C(c_s,2)      (c_s = #coords using symbol s)
    |dS|   = (m+1)((K-1)R+1) - K R - X(S),           R = 1 + sum a_p
Full star (a_p = m): |dS| = K(K-1) m (m+1) / 2.
Also checks the coset formula (K-r) m (m+r)!/m!.
Usage: check_star_boundary.py   (self-contained; exits nonzero on mismatch)
"""

import itertools
import math
import random
import sys


def neighbors(w, n):
    used = set(w)
    for p in range(len(w)):
        for s in range(n):
            if s not in used:
                yield w[:p] + (s,) + w[p + 1 :]


def boundary(S, n):
    S = set(S)
    out = set()
    for w in S:
        for v in neighbors(w, n):
            if v not in S:
                out.add(v)
    return len(out)


def star(n, K, a, rng):
    m = n - K
    center = tuple(range(K))
    S = {center}
    c = [0] * m
    for p in range(K):
        syms = rng.sample(range(m), a[p])
        for s in syms:
            c[s] += 1
            w = list(center)
            w[p] = K + s
            S.add(tuple(w))
    X = sum(a[p] * a[q] for p in range(K) for q in range(p + 1, K)) - sum(
        math.comb(x, 2) for x in c
    )
    R = len(S)
    return S, (m + 1) * ((K - 1) * R + 1) - K * R - X


def main():
    rng = random.Random(1)
    bad = 0
    for n, K in [(5, 3), (6, 3), (7, 3), (7, 4), (8, 4), (8, 5)]:
        m = n - K
        a = [m] * K
        S, f = star(n, K, a, rng)
        b = boundary(S, n)
        full = K * (K - 1) * m * (m + 1) // 2
        ok = b == f == full
        bad += not ok
        print(
            f"full star A({n},{K}) R={len(S)} brute={b} formula={f} closed={full} {'OK' if ok else 'MISMATCH'}"
        )
        for _ in range(20):
            a = [rng.randint(0, m) for _ in range(K)]
            S, f = star(n, K, a, rng)
            b = boundary(S, n)
            if b != f:
                bad += 1
                print(f"  partial MISMATCH A({n},{K}) a={a} brute={b} formula={f}")
    # coset family: freeze K-r coords, active r coords range over injective words
    for n, K, r in [(6, 3, 1), (6, 3, 2), (7, 4, 2), (8, 4, 2)]:
        m = n - K
        act = list(range(K - r, K))
        pool = list(
            range(K - r, K - r + m + r)
        )  # m+r active symbols; frozen use 0..K-r-1
        pool = [s for s in range(n) if s >= K - r][: m + r]
        S = set()
        for tup in itertools.permutations(pool, r):
            S.add(tuple(range(K - r)) + tup)
        b = boundary(S, n)
        f = (K - r) * m * len(S)
        ok = b == f
        bad += not ok
        print(
            f"coset A({n},{K}) r={r} R={len(S)} brute={b} formula={f} {'OK' if ok else 'MISMATCH'}"
        )
    # headline numbers from the paste
    K, m = 8, 32
    print(
        "A(40,8) full star:",
        K * (K - 1) * m * (m + 1) // 2,
        " cube Q_8:",
        (m + 1) * 1024 - 8 * 256,
    )
    print(
        "A(9,5) R=21 star:",
        5 * 4 * 4 * 5 // 2,
        " A(10,5) R=26 star:",
        5 * 4 * 5 * 6 // 2,
    )
    sys.exit(1 if bad else 0)


main()
