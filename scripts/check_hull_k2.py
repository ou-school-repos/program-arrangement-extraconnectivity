"""Brute-force the frozen defect-collision hull of A(2R, 2) and compare with the
claimed closed forms: collisionMax(2,R,d) = floor((2R-d)^2/4) - R (balanced,
disjoint projections) and slopeThreshold(2, a*a) = a(a+1)/2.

Definitions follow Lean: D = R*k - sum_p |pi_p(S)|, X = total_coord_edges - ext.
"""

import itertools
import sys


def hull(R, k=2):
    n = k * R
    verts = [v for v in itertools.permutations(range(n), k)]
    best = {}
    for S in itertools.combinations(verts, R):
        Sset = set(S)
        roots = 0
        coord = 0
        ext = set()
        for p in range(k):
            proj = {v[:p] + v[p + 1 :] for v in S}
            roots += len(proj)
            cb = set()
            for q in proj:
                for s in range(n):
                    w = q[:p] + (s,) + q[p:]
                    if len(set(w)) == k and w not in Sset:
                        cb.add(w)
            coord += len(cb)
            ext |= cb
        d = R * k - roots
        x = coord - len(ext)
        if best.get(d, -1) < x:
            best[d] = x
    return best


def hull_fast_k2(R):
    """O(R^3) exact projection-triple scan for the frozen k=2 hull.

    A triple (p, q, c) = (|P0|, |P1|, |P0 cap P1|) is realized exactly when
    0 <= c <= min(p, q), max(p, q) <= R <= p*q - c.
    """
    best = {}
    for p in range(1, R + 1):
        for q in range(1, R + 1):
            for c in range(0, min(p, q) + 1):
                if R <= p * q - c:
                    d = 2 * R - (p + q)
                    x = p * q - c - R
                    if best.get(d, -1) < x:
                        best[d] = x
    return best


def slope_threshold(best):
    dmax = max(best)
    mu = 0
    for d, x in best.items():
        if d < dmax:
            gap = dmax - d
            need = max(0, x - best[dmax])
            mu = max(mu, -(-need // gap))
    return mu


def main():
    # Brute force is exponential but R=4 takes only ~8 s (367,290 4-subsets of
    # A(8,2)); hull_fast_k2 covers larger R, or pass an explicit R.
    max_brute = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    failures = 0
    for R in range(1, max_brute + 1):
        best = hull(R)
        fast = hull_fast_k2(R)
        pred = {d: (2 * R - d) ** 2 // 4 - R for d in best}
        ok = all(best[d] == pred[d] for d in best)
        fast_ok = fast == best
        failures += (not ok) + (not fast_ok)
        print(
            R,
            "hull",
            dict(sorted(best.items())),
            "closed form ok:",
            ok,
            "fast matches brute:",
            fast_ok,
            "slopeThreshold:",
            slope_threshold(best),
        )
    print("square-volume slopeThreshold(2, a^2) via O(R^3) scan:")
    for a in range(2, 11):
        R = a * a
        got = slope_threshold(hull_fast_k2(R))
        want = a * (a + 1) // 2
        ok = got == want
        failures += not ok
        print(
            "a =",
            a,
            "R =",
            R,
            "slopeThreshold =",
            got,
            "formula ok:",
            ok,
        )
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
