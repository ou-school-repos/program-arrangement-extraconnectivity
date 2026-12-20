"""Sweep every inequality of the unified lambda_{m+r} proof in exact integers.

Target: lambda_{m+r}(A(k+m,k)) = Z_r(k,m) = (m+1)(k-1)m + r*k*m - r(r+1)
for k >= 2, m >= 4, 1 <= r <= m.  Each check prints the (m, r, k) triples where
the inequality fails; an empty list means it holds on the whole box.
"""

import sys
from math import perm

MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
KMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 12


def Z(k, m, r):
    return (m + 1) * (k - 1) * m + r * k * m - r * (r + 1)


def P(m, R):
    """Small-set profile: 2*edges at most, for R <= 2m+1."""
    return R * (R - 1) if R <= m + 1 else (m + 1) * m + (R - m) * (R - m - 1)


def F(m, R):
    return 2 * m * m + 4 * m + 3 * m * (R - 2 * m - 2)


def run():
    checks = {}

    def add(name, m, r, k, ok):
        if not ok:
            checks.setdefault(name, []).append((m, r, k))

    for m in range(4, MMAX + 1):
        for r in range(1, m + 1):
            # k = 2 base, q = 1 and q >= 2
            for s in range(r, m + 1):
                add("base q=1", m, r, 2, (s - r) * (2 * m - 1 - r - s) >= 0)
            add("base q>=2", m, r, 2, 2 * m * m - Z(2, m, r) >= 0)
            # light slices: sizes m+1+t, t <= r-1
            for t in range(0, r):
                add("light", m, r, 0, P(m, m + 1 + t) <= (m + 1 + t) * m)
            for k in range(3, KMAX + 1):
                n = m + k
                # small sets m+r+1 <= R <= 2m+1
                for R in range(m + r + 1, 2 * m + 2):
                    add("small", m, r, k, R * k * m - P(m, R) >= Z(k, m, r))
                # two lines
                add(
                    "2m+2", m, r, k, (2 * m + 2) * k * m - 2 * m * (m + 2) >= Z(k, m, r)
                )
                # linear-slope range 2m+3 <= R <= 2m+r-1
                for R in range(2 * m + 3, 2 * m + r):
                    add("F", m, r, k, R * k * m - F(m, R) >= Z(k, m, r))
                # slice sum from R = 2m+r
                add(
                    "slice-sum",
                    m,
                    r,
                    k,
                    k * (k - 2) * m * (2 * m + r) >= (k - 1) * Z(k, m, r),
                )
                # H/M/L: b >= 2 needs 2 Z_{k-1} >= Z_k
                add("b>=2", m, r, k, 2 * Z(k - 1, m, r) >= Z(k, m, r))
                # b = 0, a = 1: m N' >= Z_k, N' = (n-1)_{k-1}
                Np = perm(n - 1, k - 1)
                add("a=1", m, r, k, m * Np >= Z(k, m, r))
                # pairs
                if k >= 4:
                    add("b=1 pair", m, r, k, perm(n - 2, k - 1) >= m * (m + 1 + r))
                    add("b=0 two pairs", m, r, k, 2 * perm(n - 2, k - 1) >= Z(k, m, r))
                else:
                    add(
                        "b=1 two pairs k=3", m, r, k, 2 * (m + 1) * m >= m * (m + 1 + r)
                    )
                    add("b=0 four pairs k=3", m, r, k, 4 * (m + 1) * m >= Z(3, m, r))
                # witness: components of the complement large enough
                add("witness", m, r, k, k * m - 2 >= m + r + 1)
            # r = m, k = 3 family
            if r == m:
                Np = (m + 2) * (m + 1)
                add(
                    "r=m d>=1",
                    m,
                    r,
                    3,
                    (m + 1) * (Np - 2 * m) + 2 * (2 * m + 1) > (m + 3) * Np // 2,
                )
    for name in sorted(
        set(
            list(checks)
            + [
                "base q=1",
                "base q>=2",
                "light",
                "small",
                "2m+2",
                "F",
                "slice-sum",
                "b>=2",
                "a=1",
                "b=1 pair",
                "b=0 two pairs",
                "b=1 two pairs k=3",
                "b=0 four pairs k=3",
                "witness",
                "r=m d>=1",
            ]
        )
    ):
        bad = checks.get(name, [])
        print(f"{name:22s} {'OK' if not bad else 'FAILS ' + str(len(bad))}")
        if bad:
            ms = sorted({(m, r) for m, r, _ in bad})
            ks = sorted({k for _, _, k in bad})
            print(
                "   (m,r) failing:",
                ms[:40],
                "..." if len(ms) > 40 else "",
                " k:",
                ks[:8],
            )


if __name__ == "__main__":
    run()


def fext(m, x):
    """Upper bound on 2|E(S)| for |S| = x <= 3m-1 (profile, two lines, then F)."""
    if x <= 2 * m + 1:
        return P(m, x)
    return F(m, x)


def check_f_induction(mmax=80):
    """The split step of the linear-slope lemma F, for 2m+3 <= R <= 3m-1.

    Either a word of degree at most 3m/2 is deleted, or the largest proper slice A
    (a words) satisfies 4a - 4 >= 3m + 1 and 2e(S) <= fext(a) + fext(b) + 2b, b = R - a.
    """
    bad = []
    for m in range(4, mmax + 1):
        for R in range(2 * m + 3, 3 * m):
            if fext(m, R - 1) + 3 * m > F(m, R):
                bad.append((m, R, "delete"))
            for a in range(-(-(3 * m + 5) // 4), R):
                b = R - a
                if fext(m, a) + fext(m, b) + 2 * b > F(m, R):
                    bad.append((m, R, a))
    print("F split step:", "OK" if not bad else f"FAILS {len(bad)}: {bad[:12]}")


if __name__ == "__main__":
    check_f_induction()
