"""Check box-fiber bound: Q subset of an r-box P in A(N,k), defect(Q)=E(|Q|) =>
X(Q) + |{w in P\\Q : w adjacent to Q}| <= r*b - 2E(b)."""

import itertools
import sys


def E(n):
    return sum(bin(j).count("1") for j in range(n))


def check(N, k, r):
    pools = [(p, p + k) if p < r else (p,) for p in range(k)]  # pool p: {p,k+p} or {p}
    P = [v for v in itertools.product(*pools) if len(set(v)) == k]
    allv = [v for v in itertools.permutations(range(N), k)]
    bad = 0
    tested = 0
    for mask in range(1, 1 << len(P)):
        Q = [P[i] for i in range(len(P)) if mask >> i & 1]
        b = len(Q)
        U = sum(len({q[:p] + q[p + 1 :] for q in Q}) for p in range(k))
        if b * k - U != E(b):
            continue
        Qs = set(Q)
        tested += 1
        mult = {}
        for w in allv:
            if w in Qs:
                continue
            m = 0
            for p in range(k):
                if any(q[:p] + q[p + 1 :] == w[:p] + w[p + 1 :] for q in Qs):
                    m += 1
            mult[w] = m
        X = sum(max(m - 1, 0) for m in mult.values())
        Ps = set(P)
        bd = sum(1 for w in Ps - Qs if mult.get(w, 0) > 0)
        if X + bd > r * b - 2 * E(b):
            bad += 1
            print("VIOLATION", r, b, X, bd, Q)
    print(f"N={N} k={k} r={r}: tested {tested}, violations {bad}")
    return bad


total = 0
for N, k, r in [(7, 3, 2), (7, 3, 3), (8, 4, 2)]:
    total += check(N, k, r)
sys.exit(1 if total else 0)
