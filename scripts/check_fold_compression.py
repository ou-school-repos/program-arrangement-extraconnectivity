"""Test 'compression with folding': does one-coordinate compression ever raise
F(T) = min over realisations of |N_A| (= |N_K(T)| + min Lambda)?

T is any subset of [q]^k (q=m+1), realised as a narrow set of A(n,k) by mapping
each coordinate's used abstract symbols injectively into [n] such that every
word stays injective.  F(T) is the minimum exact external boundary over all such
realisations.  C_p(T) replaces, on every line in direction p, the occupied
symbols by {0,...,j-1}.  Lemma to test: F(C_p(T)) <= F(T) (when T realisable).

Random sampling over T, p; prints the first counterexamples and a summary.
"""

import random
import sys
from itertools import product


def NA(S, n, k):
    Ss = set(S)
    nb = set()
    for v in S:
        used = set(v)
        for i in range(k):
            for y in range(n):
                if y not in used:
                    w = v[:i] + (y,) + v[i + 1 :]
                    if w not in Ss:
                        nb.add(w)
    return len(nb)


def F(T, n, k):
    """Min |N_A| over injective realisations of T; None if unrealisable."""
    T = sorted(T)
    slots = sorted({(c, w[c]) for w in T for c in range(k)})
    idx = {s: i for i, s in enumerate(slots)}
    lab = [-1] * len(slots)
    used = [set() for _ in range(k)]
    best = [None]

    def rec(i, mx):
        if i == len(slots):
            S = [tuple(lab[idx[(c, w[c])]] for c in range(k)) for w in T]
            if all(len(set(s)) == k for s in S):
                b = NA(S, n, k)
                if best[0] is None or b < best[0]:
                    best[0] = b
            return
        c = slots[i][0]
        for L in range(min(mx + 2, n)):
            if L in used[c]:
                continue
            lab[i] = L
            used[c].add(L)
            rec(i + 1, max(mx, L))
            used[c].discard(L)
        lab[i] = -1

    rec(0, -1)
    return best[0]


def compress(T, p, q):
    lines = {}
    for w in T:
        lines.setdefault(w[:p] + w[p + 1 :], []).append(w[p])
    out = set()
    for r, xs in lines.items():
        for j in range(len(xs)):
            out.add(r[:p] + (j,) + r[p:])
    return out


def main():
    n, k, R, trials = map(int, sys.argv[1:5])
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    q = n - k + 1
    # optional: only test sets that are themselves optimal (F(T) == Phi(|T|)),
    # given as comma-separated exact profile values for R=1,2,...
    phi = [int(x) for x in sys.argv[6].split(",")] if len(sys.argv) > 6 else None
    rng = random.Random(seed)
    cube = list(product(range(q), repeat=k))
    bad = checked = sets = stuck = 0
    for _ in range(trials):
        r = rng.randint(2, R)
        T = set(rng.sample(cube, r))
        f0 = F(T, n, k)
        if f0 is None or (phi is not None and f0 != phi[len(T) - 1]):
            continue
        moves = []
        for p in range(k):
            C = compress(T, p, q)
            if C == T:
                continue
            f1 = F(C, n, k)
            checked += 1
            moves.append((p, f1))
            if f1 is None or f1 > f0:
                bad += 1
                if bad <= 3:
                    print(
                        "COUNTEREXAMPLE",
                        sorted(T),
                        "p=",
                        p,
                        "F(T)=",
                        f0,
                        "F(C_p T)=",
                        f1,
                    )
        if moves:
            sets += 1
            if not any(f1 is not None and f1 <= f0 for _, f1 in moves):
                stuck += 1
                if stuck <= 3:
                    print("NO GOOD COORDINATE", sorted(T), "F(T)=", f0, "moves", moves)
    print(
        f"A({n},{k}) R<={R}: checked {checked} (T,p) pairs, "
        f"compression raised F in {bad}; "
        f"{sets} non-compressed sets, {stuck} with NO non-increasing coordinate"
    )


if __name__ == "__main__":
    main()
