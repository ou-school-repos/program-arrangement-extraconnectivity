#!/usr/bin/env python3
"""Reproduce the extra compression counterexamples in folded-downset-model.md.

  * averaging over coordinates has positive total gain (A(6,3));
  * largest N_K drop picks an unrealisable compression (A(5,3));
  * smallest folding-cost increase picks a bad coordinate (A(5,3));
  * the good-coordinate lemma fails for an optimal set in A(4,2).

Run from the repository root: python3 scripts/check_compression_counterexamples.py
"""

from __future__ import annotations

from itertools import permutations

from check_fold_compression import F, compress


def Cp_order(T, p, order):
    """Compress coordinate p using a global symbol priority order."""
    lines = {}
    for x in T:
        lines.setdefault(x[:p] + x[p + 1 :], []).append(x)
    return sorted(
        {
            root[:p] + (order[j],) + root[p:]
            for root, xs in lines.items()
            for j in range(len(xs))
        }
    )


def NK(T, q, k):
    lines = {(p, x[:p] + x[p + 1 :]) for x in T for p in range(k)}
    ext = set()
    for p, root in lines:
        for a in range(q):
            w = root[:p] + (a,) + root[p:]
            if w not in T:
                ext.add(w)
    return len(ext)


def V_opt(T, n, k):
    """Minimum |N_A| over injective realizations of narrow T (None if none)."""
    T = sorted(T)
    q = n - k + 1
    mu = {}
    lines = {(p, x[:p] + x[p + 1 :]) for x in T for p in range(k)}
    for p, root in lines:
        for a in range(q):
            w = root[:p] + (a,) + root[p:]
            if w not in T:
                mu[w] = mu.get(w, 0) + 1
    syms = [sorted({x[p] for x in T}) for p in range(k)]
    corners = [
        (w, c - 1)
        for w, c in mu.items()
        if c >= 2 and all(w[p] in syms[p] for p in range(k))
    ]
    slots = [(p, a) for p in range(k) for a in syms[p]]
    pos = {s: i for i, s in enumerate(slots)}
    words_last = {}
    for x in T:
        words_last.setdefault(max(pos[(p, x[p])] for p in range(k)), []).append(x)
    corn_last = {}
    for w, c in corners:
        corn_last.setdefault(max(pos[(p, w[p])] for p in range(k)), []).append((w, c))
    lab = {}
    best = [10**9]

    def rec(i, mx, cost):
        if cost >= best[0]:
            return
        if i == len(slots):
            best[0] = cost
            return
        p, a = slots[i]
        for L in range(min(n, mx + 2)):
            if any(lab.get((p, b)) == L for b in syms[p]):
                continue
            lab[(p, a)] = L
            ok = all(
                len({lab[(r, x[r])] for r in range(k)}) == k
                for x in words_last.get(i, [])
            )
            if ok:
                add = sum(
                    c
                    for w, c in corn_last.get(i, [])
                    if len({lab[(r, w[r])] for r in range(k)}) < k
                )
                rec(i + 1, max(mx, L), cost + add)
            del lab[(p, a)]

    rec(0, -1, 0)
    if best[0] >= 10**9:
        return None
    return NK(T, q, k) + best[0]


def main():
    # Averaging counterexample, A(6,3), m=3, q=4.
    T = [(0, 0, 0), (0, 3, 0), (2, 0, 0), (2, 0, 3), (2, 3, 0), (3, 3, 0), (3, 3, 2)]
    vals = [F(compress(T, p, 4), 6, 3) for p in range(3)]
    assert F(T, 6, 3) == 30 and vals == [30, 30, 31]
    print(
        "averaging A(6,3): F(T)=30, F(C_p T)=",
        vals,
        "sum change",
        sum(v - 30 for v in vals),
    )

    # Largest-N_K-drop counterexample, A(5,3), optimal 7-set.
    T = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 2, 0)]
    nk0 = NK(T, 3, 3)
    drops = []
    fvals = []
    for p in range(3):
        C = compress(T, p, 3)
        drops.append(nk0 - NK(C, 3, 3))
        fvals.append(F(C, 5, 3))
    assert F(T, 5, 3) == 17 and nk0 == 14
    assert drops == [0, 1, 0] and fvals == [17, None, 17]
    print("largest N_K drop A(5,3): F(T)=17, N_K=14, drops=", drops, "F(C_p T)=", fvals)

    # Smallest folding-cost increase, A(5,3), 8-set.
    T = [
        (0, 0, 0),
        (1, 2, 0),
        (2, 0, 0),
        (2, 0, 2),
        (2, 1, 0),
        (2, 1, 1),
        (2, 2, 0),
        (2, 2, 2),
    ]
    VT = V_opt(T, 5, 3)
    vals = [V_opt(compress(T, p, 3), 5, 3) for p in range(3)]
    assert VT == 19 and vals == [20, 19, None]
    print("smallest kappa increase A(5,3): V(T)=19, V(C_p T)=", vals)

    # No good coordinate at all in A(4,2), optimal 6-set.
    n, k, q = 4, 2, 3
    T = [(0, 0), (0, 1), (1, 0), (1, 2), (2, 1), (2, 2)]
    assert F(T, n, k) == 5
    for p in range(k):
        assert all(
            F(Cp_order(T, p, order), n, k) is None for order in permutations(range(q))
        )
    print("good-coordinate failure A(4,2): F(T)=5, F(C_p T)=None for all p/orders")


if __name__ == "__main__":
    main()
