"""Independent check of the exact pair decomposition of the vertex boundary.

For S subset of A(n,k), R=|S|, m=n-k, with t_L = |S cap L| over lines L:

  |N(S)| = R(km+1-R) + sum_{L: t_L>=1} (t_L-1)(t_L-m-1) + IN + 2*P3 + INV + Y

  IN  = sum_{v in S} sum_{p<q} d_p(v) d_q(v),  d_p(v) = t_{L_p(v)} - 1
  P3  = number of unordered pairs of S at Hamming distance >= 3
  INV = number of (distance-2 pair, midpoint) incidences whose midpoint word
        repeats a symbol (non-injective)  [each distance-2 pair has 2 midpoints]
  Y   = sum over external injective words w of
          (sum_{p<q} a_p(w) a_q(w)) - (#{p : a_p(w) > 0} - 1)^+ ,
        a_p(w) = |S cap (line through w in direction p)|.
The check computes |N| by brute force and Y directly from its definition, and
asserts the identity, Y >= 0, and (reported) the Star and Hamming-ball splits.
"""

import itertools
import random
import sys


def lines_through(v, p, n):
    """Points of A(n,k) on the line through v in direction p (incl. v)."""
    used = set(v[:p] + v[p + 1 :])
    return [v[:p] + (s,) + v[p + 1 :] for s in range(n) if s not in used]


def decompose(S, n, k):
    m = n - k
    R = len(S)
    Ss = set(S)
    # line multiplicities
    t = {}
    for v in S:
        for p in range(k):
            t[(p, v[:p] + v[p + 1 :])] = t.get((p, v[:p] + v[p + 1 :]), 0) + 1
    line_term = sum((c - 1) * (c - m - 1) for c in t.values())
    IN = 0
    for v in S:
        d = [t[(p, v[:p] + v[p + 1 :])] - 1 for p in range(k)]
        IN += sum(d[p] * d[q] for p, q in itertools.combinations(range(k), 2))
    P3 = INV = 0
    for u, v in itertools.combinations(S, 2):
        diff = [p for p in range(k) if u[p] != v[p]]
        if len(diff) >= 3:
            P3 += 1
        elif len(diff) == 2:
            p, q = diff
            for mid in (u[:p] + (v[p],) + u[p + 1 :], u[:q] + (v[q],) + u[q + 1 :]):
                if len(set(mid)) < k:
                    INV += 1
    # boundary and Y by definition
    ext = set()
    for v in S:
        for p in range(k):
            for w in lines_through(v, p, n):
                if w not in Ss:
                    ext.add(w)
    Y = 0
    for w in ext:
        a = [t.get((p, w[:p] + w[p + 1 :]), 0) for p in range(k)]
        pos = sum(1 for x in a if x > 0)
        Y += sum(a[p] * a[q] for p, q in itertools.combinations(range(k), 2)) - max(
            pos - 1, 0
        )
    N = len(ext)
    rhs = R * (k * m + 1 - R) + line_term + IN + 2 * P3 + INV + Y
    return dict(
        N=N,
        line=line_term,
        IN=IN,
        P3=P3,
        INV=INV,
        Y=Y,
        rhs=rhs,
        const=R * (k * m + 1 - R),
    )


def nbrs(v, n):
    used = set(v)
    return [
        v[:p] + (s,) + v[p + 1 :]
        for p in range(len(v))
        for s in range(n)
        if s not in used
    ]


def main():
    n, k = 10, 5
    base = tuple(range(k))
    star = [base] + [
        base[:p] + (s,) + base[p + 1 :] for p in range(k) for s in range(k, n)
    ]
    hb = [tuple(2 * q + ((x >> q) & 1) for q in range(k)) for x in range(26)]
    for name, S in (("Star", star), ("Hamming ball 26", hb)):
        d = decompose(S, n, k)
        print(f"{name}: {d}")
        assert d["N"] == d["rhs"], name
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    bad = negY = 0
    trials = 400
    for _ in range(trials):
        n2 = rng.randint(5, 9)
        k2 = rng.randint(2, 4)
        R = rng.randint(1, 14)
        S = {tuple(rng.sample(range(n2), k2))}
        while len(S) < R:
            v = rng.choice(sorted(S))
            S.add(
                rng.choice(nbrs(v, n2))
                if rng.random() < 0.8
                else tuple(rng.sample(range(n2), k2))
            )
        d = decompose(sorted(S), n2, k2)
        bad += d["N"] != d["rhs"]
        negY += d["Y"] < 0
    print(f"random sets: {trials}, identity failures={bad}, Y<0 cases={negY}")
    return 1 if bad or negY else 0


if __name__ == "__main__":
    sys.exit(main())
