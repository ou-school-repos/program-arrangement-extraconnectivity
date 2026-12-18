#!/usr/bin/env python3
"""Test the exact last-coordinate slice recurrence for V in A(n,K), K=k+1.

Q_s = {u in A(n-1,k) over alphabet minus s : (u,s) in V}, a_s=|Q_s|, M=max a_s,
P = {u : (u,s) in V for some s}.  Claimed (every multiplicity):
  (1) D_K(V) = (R-|P|) + sum_s D_k(Q_s)
  (2) X_K(V) = sum_s X_k(Q_s) + sum_s |dQ_s & P|
      (dQ_s = external boundary of Q_s inside A(n-1,k) over alphabet minus s)
  (3) Delta_K(V) = (|P|-M) + Gamma(a) + sum Delta_k(Q_s), Gamma>=0
      with E(R)=sum_{j<R} popcount(j), Delta = E(|W|) - D(W)  (needs D<=E)
Also tests the bit-complement identity E(2^d-s)+d*s = E(2^d)+E(s) and, for
R=2^d sets, the coordinate bound
  Delta(V) >= (|P_c|-m_c) + (d-1)s_c - 2E(s_c).
Usage: check_last_coord_recurrence.py [K=4] [N=7] [TRIALS=400] [SEED=1]
"""

import random
import sys


def E(r):
    return sum(bin(j).count("1") for j in range(r))


def dprojs(V, k):
    return [len({v[:p] + v[p + 1 :] for v in V}) for p in range(k)]


def defect(V, k):
    return len(V) * k - sum(dprojs(V, k))


def ext_dirs(V, k, alphabet):
    """dict w -> number of directions p with w in B_p(V); V a set of k-tuples."""
    Vs = set(V)
    mult = {}
    for p in range(k):
        seen = set()
        for v in Vs:
            used = set(v)
            for y in alphabet:
                if y in used:
                    continue
                w = v[:p] + (y,) + v[p + 1 :]
                if w not in Vs:
                    seen.add(w)
        for w in seen:
            mult[w] = mult.get(w, 0) + 1
    return mult


def coll(V, k, alphabet):
    return sum(t - 1 for t in ext_dirs(V, k, alphabet).values())


def rand_set(K, n, R, rng, cluster):
    syms = list(range(n if not cluster else min(n, K + 3)))
    out = set()
    tries = 0
    while len(out) < R and tries < 5000:
        tries += 1
        if cluster and out and rng.random() < 0.7:
            v = list(rng.choice(sorted(out)))
            p = rng.randrange(K)
            y = rng.choice(syms)
            if y in v:
                continue
            v[p] = y
            out.add(tuple(v))
        else:
            out.add(tuple(rng.sample(syms, K)))
    return out


def main():
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    T = int(sys.argv[3]) if len(sys.argv) > 3 else 400
    rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    k = K - 1
    bad = {"d": 0, "x": 0, "delta": 0, "coord": 0}
    for d in range(1, 8):
        for s in range(0, 2**d + 1):
            assert E(2**d - s) + d * s == E(2**d) + E(s)
    nt = 0
    for t in range(T):
        R = rng.randint(2, 10)
        V = rand_set(K, n, R, rng, t % 2)
        R = len(V)
        if R < 2:
            continue
        nt += 1
        Q, P = {}, set()
        for v in V:
            Q.setdefault(v[-1], set()).add(v[:-1])
            P.add(v[:-1])
        D = defect(V, K)
        Xc = coll(V, K, range(n))
        sumD = sum(defect(q, k) for q in Q.values())
        if D != (R - len(P)) + sumD:
            bad["d"] += 1
        sx = 0
        for s, q in Q.items():
            alpha = [y for y in range(n) if y != s]
            sx += coll(q, k, alpha)
            bd = set(ext_dirs(q, k, alpha))
            sx += len(bd & P)
        if Xc != sx:
            bad["x"] += 1
        a = [len(q) for q in Q.values()]
        M = max(a)
        Gamma = E(R) - (R - M) - sum(E(x) for x in a)
        Delta = E(R) - D
        rhs = (len(P) - M) + Gamma + sum(E(len(q)) - defect(q, k) for q in Q.values())
        # Delta_k(Q_s) = E(a_s)-D_k(Q_s); identity: Delta = (|P|-M)+Gamma+sum Delta_k
        if Delta != rhs or Gamma < 0:
            bad["delta"] += 1
    print(f"K={K} n={n} sets={nt} bad={bad}")
    # coordinate bound on R=2^d sets
    cnt = 0
    for t in range(T):
        d = rng.choice([2, 3])
        R = 2**d
        V = rand_set(K, n, R, rng, 1)
        if len(V) != R:
            continue
        D = defect(V, K)
        if D > E(R):
            bad["coord"] += 1
            continue
        for c in range(K):
            from collections import Counter

            cnt_c = Counter(v[c] for v in V)
            m_c = max(cnt_c.values())
            s_c = R - m_c
            Pc = len({v[:c] + v[c + 1 :] for v in V})
            cnt += 1
            if E(R) - D < (Pc - m_c) + (d - 1) * s_c - 2 * E(s_c):
                bad["coord"] += 1
    print(f"coordinate-bound checks={cnt} bad={bad['coord']}")
    if any(bad.values()):
        sys.exit(1)


if __name__ == "__main__":
    main()
