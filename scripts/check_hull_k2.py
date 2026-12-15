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
    for R in range(1, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 4):
        best = hull(R)
        pred = {d: (2 * R - d) ** 2 // 4 - R for d in best}
        ok = all(best[d] == pred[d] for d in best)
        print(
            R,
            "hull",
            dict(sorted(best.items())),
            "closed form ok:",
            ok,
            "slopeThreshold:",
            slope_threshold(best),
        )


if __name__ == "__main__":
    main()
