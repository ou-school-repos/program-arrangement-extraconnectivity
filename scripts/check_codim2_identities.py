#!/usr/bin/env python3
"""Test the pasted codimension-2 slice identities for A(n,k) (k >= 3).

For V in A(n,k) and coordinates p<q let bdry_p(V) be the vertices w not in V
obtained from some v in V by replacing coordinate p, and
  I_pq = |bdry_p(V) & bdry_q(V)|,   z = drop_{p,q}, R_z = |V_z|,
  P_zp = {v_p : v in V_z}.
Checks (all for random and structured V):
  (a) I_pq = sum_z (|P_zp||P_zq| - |P_zp & P_zq| - R_z)
  (b) D_p + D_q = sum_z (2R_z - |P_zp| - |P_zq|)
  (c) sum_{r not in {p,q}} D_r = sum_{x,y} D_{k-2}(W_xy), W_xy = {z : (x,y,z) in V}
  (d) X = sum_{w not in V} (#{p : w in bdry_p} - 1)_+   (X via the score identity)
  (e) max_pq I_pq <= X <= sum_pq I_pq
Usage: check_codim2_identities.py [K] [N] [TRIALS]
"""

import itertools
import random
import sys


def drop(v, p):
    return v[:p] + v[p + 1 :]


def drop2(v, p, q):
    return tuple(v[i] for i in range(len(v)) if i not in (p, q))


def check(V, n, k):
    Vs = set(V)
    R = len(V)
    m = n - k
    bd = []
    for p in range(k):
        s = set()
        for v in V:
            for x in range(n):
                w = v[:p] + (x,) + v[p + 1 :]
                if w != v and len(set(w)) == k and w not in Vs:
                    s.add(w)
        bd.append(s)
    allb = set().union(*bd)
    D = [R - len({drop(v, p) for v in V}) for p in range(k)]
    Dtot = sum(D)
    ext = len(allb)
    X = R * k * m - ext - (m + 1) * Dtot
    X_alt = sum(max(0, sum(w in b for b in bd) - 1) for w in allb)
    errs = []
    if X != X_alt:
        errs.append(f"(d) X={X} alt={X_alt}")
    Is = {}
    for p, q in itertools.combinations(range(k), 2):
        inter = len(bd[p] & bd[q])
        Is[p, q] = inter
        slices = {}
        for v in V:
            slices.setdefault(drop2(v, p, q), []).append(v)
        sa = 0
        sb = 0
        for z, vs in slices.items():
            Pp = {v[p] for v in vs}
            Pq = {v[q] for v in vs}
            sa += len(Pp) * len(Pq) - len(Pp & Pq) - len(vs)
            sb += 2 * len(vs) - len(Pp) - len(Pq)
        if inter != sa:
            errs.append(f"(a) pq={p, q} I={inter} formula={sa}")
        if D[p] + D[q] != sb:
            errs.append(f"(b) pq={p, q} Dp+Dq={D[p] + D[q]} formula={sb}")
        fib = {}
        for v in V:
            fib.setdefault((v[p], v[q]), set()).add(drop2(v, p, q))
        rest = sum(D[r] for r in range(k) if r not in (p, q))
        sc = 0
        for W in fib.values():
            for r in range(k - 2):
                sc += len(W) - len({w[:r] + w[r + 1 :] for w in W})
        if rest != sc:
            errs.append(f"(c) pq={p, q} rest={rest} formula={sc}")
    if not (max(Is.values()) <= X <= sum(Is.values())):
        errs.append(f"(e) max I={max(Is.values())} X={X} sum I={sum(Is.values())}")
    return errs


def main():
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    trials = int(sys.argv[3]) if len(sys.argv) > 3 else 400
    random.seed(1)
    verts = list(itertools.permutations(range(n), k))
    bad = {}
    total = 0
    for _ in range(trials):
        R = random.randint(2, 12)
        base = random.choice(verts)
        # clustered sets (neighbours of a seed) give many collisions
        pool = [v for v in verts if sum(a != b for a, b in zip(v, base)) <= 2]
        V = random.sample(pool if random.random() < 0.7 else verts, R)
        total += 1
        for e in check(V, n, k):
            bad.setdefault(e[:3], []).append(e)
    print(f"k={k} n={n} sets={total}")
    for key, lst in sorted(bad.items()):
        print(f"{key}: {len(lst)} failures, e.g. {lst[0]}")
    if not bad:
        print("all identities and inequalities hold")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
