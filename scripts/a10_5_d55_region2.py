"""A(10,5), R=26, D=55 'region 2': sets with a coordinate of >=3 slices.

If a coordinate q has >=3 nonempty slices of sizes a_i, then
  D(S) <= sum E(a_i) + R - max a_i  <= 55,
with equality only for the seven partitions printed by
a10_5_top_defect_strata.py.  So D=55 with such a coordinate forces: the
partition is one of the seven, every slice (a set of 4-words in the other
coordinates) has maximum defect E(a_i), and every slice projection lies inside
the largest slice L (|pi_{-q}(S)| = max a_i).

Enumeration (CONDITIONAL on shellability/classification of max-defect sets,
used to generate them by one-point growth inside [3]^4; the growth counts match
exhaustive scans of [3]^4 for sizes <= 7):
  * F[a] = all max-defect a-subsets of [3]^4, by growth;
  * L runs over orbit representatives of F[a_1] under the symmetry group of
    [3]^4 (coordinate permutations, symbol permutations per coordinate);
  * every other slice B_i runs over all members of F[a_i] contained in L;
  * all injective real-symbol realisations of the abstract set in A(10,5)
    (restricted-growth labelling, every word injective) are enumerated and the
    exact external boundary of each is computed.
Reports, per partition, number of abstract configurations, realisations, and the
minimum boundary; boundary <= 297 would be a counterexample to Phi=298.
"""

import itertools
import sys
import time
from collections import Counter

N, K, R = 10, 5, 26
PARTS = [
    (16, 9, 1),
    (16, 8, 2),
    (13, 12, 1),
    (12, 12, 2),
    (10, 8, 8),
    (9, 9, 8),
    (8, 8, 8, 2),
]


def E(r):
    return sum(bin(i).count("1") for i in range(r))


W4 = list(itertools.product(range(3), repeat=4))


def pdef(S):
    return sum(len(S) - len({w[:q] + w[q + 1 :] for w in S}) for q in range(4))


def grow(maxsize):
    fam = {1: {frozenset([w]) for w in W4}}
    for r in range(2, maxsize + 1):
        nxt = set()
        for S in fam[r - 1]:
            for w in W4:
                if w not in S:
                    T = S | {w}
                    if pdef(T) == E(r):
                        nxt.add(T)
        fam[r] = nxt
    return fam


def gens():
    """Generators of the symmetry group of [3]^4 acting on words."""
    g = []
    for p in range(3):
        g.append(lambda w, p=p: w[:p] + (w[p + 1], w[p]) + w[p + 2 :])
    for p in range(4):
        for a, b in ((0, 1), (1, 2)):
            g.append(
                lambda w, p=p, a=a, b=b: w[:p]
                + ((b if w[p] == a else a if w[p] == b else w[p]),)
                + w[p + 1 :]
            )
    return g


def orbit_reps(sets):
    seen, reps = set(), []
    G = gens()
    for S in sets:
        if S in seen:
            continue
        reps.append(S)
        stack = [S]
        seen.add(S)
        while stack:
            X = stack.pop()
            for g in G:
                Y = frozenset(g(w) for w in X)
                if Y not in seen:
                    seen.add(Y)
                    stack.append(Y)
    return reps


def boundary(S):
    Ss = set(S)
    nb = set()
    for v in S:
        used = set(v)
        for i in range(K):
            for y in range(N):
                if y not in used:
                    w = v[:i] + (y,) + v[i + 1 :]
                    if w not in Ss:
                        nb.add(w)
    return len(nb)


def realisations(words):
    """Yield injective real-symbol images (restricted growth labels < N)."""
    slots = sorted({(c, w[c]) for w in words for c in range(K)})
    idx = {s: i for i, s in enumerate(slots)}
    last = {}
    for wi, w in enumerate(words):
        last.setdefault(max(idx[(c, w[c])] for c in range(K)), []).append(wi)
    lab = [-1] * len(slots)
    usedcoord = [set() for _ in range(K)]

    def rec(i, mx):
        if i == len(slots):
            yield [tuple(lab[idx[(c, w[c])]] for c in range(K)) for w in words]
            return
        c = slots[i][0]
        for L in range(min(mx + 2, N)):
            if L in usedcoord[c]:
                continue
            lab[i] = L
            ok = True
            for wi in last.get(i, ()):
                ws = words[wi]
                if len({lab[idx[(cc, ws[cc])]] for cc in range(K)}) < K:
                    ok = False
                    break
            if ok:
                usedcoord[c].add(L)
                yield from rec(i + 1, max(mx, L))
                usedcoord[c].discard(L)
        lab[i] = -1

    yield from rec(0, -1)


def run_partition(part, fam, reps, target_defect=55):
    a1 = part[0]
    best, dist, nabs, nreal = 10**9, Counter(), 0, 0
    witness = None

    def choose(i, L, chosen):
        if i == len(part):
            yield list(chosen)
            return
        for B in fam[part[i]]:
            if B <= L:
                chosen.append(B)
                yield from choose(i + 1, L, chosen)
                chosen.pop()

    for L in reps[a1]:
        for rest in choose(1, L, []):
            slices = [L] + rest
            words = [(si,) + b for si, B in enumerate(slices) for b in sorted(B)]
            assert len(words) == R and pdef_full(words) == target_defect
            nabs += 1
            for real in realisations(words):
                nreal += 1
                b = boundary(real)
                dist[b] += 1
                if b < best:
                    best, witness = b, real
    return best, dist, nabs, nreal, witness


def pdef_full(words):
    return sum(len(words) - len({w[:q] + w[q + 1 :] for w in words}) for q in range(K))


def main():
    t0 = time.time()
    want = [tuple(map(int, a.split(","))) for a in sys.argv[1:]] or PARTS
    fam = grow(max(p[0] for p in want))
    print(
        "family sizes:",
        {r: len(v) for r, v in fam.items() if r in {x for p in want for x in p}},
        f"{time.time() - t0:.0f}s",
        flush=True,
    )
    reps = {a: orbit_reps(sorted(fam[a], key=sorted)) for a in {p[0] for p in want}}
    print("orbit reps of L:", {a: len(v) for a, v in reps.items()}, flush=True)
    overall = 10**9
    for part in want:
        best, dist, nabs, nreal, wit = run_partition(part, fam, reps)
        overall = min(overall, best)
        print(
            f"{part}: abstract={nabs} realisations={nreal} "
            f"min boundary={best} X_max={650 - 330 - best if nreal else None} "
            f"dist(low5)={dict(sorted(dist.items())[:5])}  "
            f"{time.time() - t0:.0f}s",
            flush=True,
        )
    print("OVERALL min boundary over D=55 region 2:", overall)


if __name__ == "__main__":
    main()
