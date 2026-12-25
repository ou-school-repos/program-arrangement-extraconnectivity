#!/usr/bin/env python3
"""A(10,5) window: plain slice recursion versus the symbol-exclusion bound.

For a shape x (largest part x1) and pool size P, with f = proved Phi_{9,4},
  A_s = max(0, f(x_s) + x_s - P),   B = max(0, 4 - (P - x1)),
  plain   = max(sum f, 6P - r + sum A_s)
  coupled = 6P - r + A_1 + sum_{s>1} max(A_s, B)  (Lean `coupledList`)
and the bound is min over x1 <= P <= r of max(plain, coupled).
"""

from a105_open_shapes import PROVED, shapes

# Phi_{8,3}, volumes 0..26: Lean `phi83better`, and local-search upper values.
PROVED83 = [
    0,
    15,
    24,
    32,
    36,
    43,
    46,
    49,
    48,
    55,
    58,
    61,
    60,
    66,
    68,
    70,
    69,
    72,
    72,
    73,
    74,
    75,
    76,
    78,
    77,
    77,
    76,
]
UPPER83 = [
    0,
    15,
    24,
    32,
    36,
    43,
    46,
    49,
    48,
    55,
    58,
    61,
    60,
    66,
    68,
    71,
    70,
    73,
    72,
    78,
    80,
    83,
    82,
    85,
    84,
    90,
    92,
]


# Phi_{7,2}: Lean `phi72` (volumes above 16 have no bound in the table).
PROVED72 = [0, 10, 14, 17, 16, 19, 18, 20, 19, 18, 20, 19, 18, 19, 18, 17, 16] + [
    0
] * 10


def coupled(r, P, a, b):
    """Lean `coupledList`: the largest slice (first entry) keeps its own term."""
    return 6 * P - r + a[0] + sum(max(y, b) for y in a[1:])


def rung(r, table, K):
    """max(plain, coupled) one or two rungs down, A(K+5,K) -> A(K+6,K+1)."""
    best = 10**9
    for shape in shapes(r, r, K + 6):
        f = [table[x] for x in shape]
        for P in range(shape[0], r + 1):
            a = [max(0, v + x - P) for v, x in zip(f, shape)]
            b = max(0, K - (P - shape[0]))
            v = max(sum(f), 6 * P - r + sum(a), coupled(r, P, a, b))
            best = min(best, v)
    return best


def bound94(r, table):
    return rung(r, table, 3)


def phi(x):
    return PROVED[x] if x <= 26 else 170


def bound(shape, r, table=None):
    f = [table[x] if table and x <= 26 else phi(x) for x in shape]
    best = None
    for P in range(shape[0], r + 1):
        a = [max(0, v + x - P) for v, x in zip(f, shape)]
        b = max(0, 4 - (P - shape[0]))
        v = max(sum(f), 6 * P - r + sum(a), coupled(r, P, a, b))
        if best is None or v < best[0]:
            best = (v, P)
    return best


if __name__ == "__main__":
    total = 0
    for r in range(26, 33):
        rows = [(bound(s, r), s) for s in shapes(r, r, 10)]
        bad = sorted(t for t in rows if t[0][0] < 298)
        total += len(bad)
        print(f"r={r}: min bound {min(rows)[0][0]}, open shapes {len(bad)}")
        for (v, P), s in bad[:3]:
            print(f"    {s} bound={v} P={P}")
    print("open shapes in total:", total)
    print("Phi_{9,4} one rung down (r=30 needs 161 at 23 and 164 at 24):")
    for r in (23, 24, 25, 26):
        print(
            f"  {r}: table {PROVED[r]}, from proved Phi83 {bound94(r, PROVED83)},"
            f" from upper Phi83 {bound94(r, UPPER83)}"
        )

    better83 = [0] + [max(PROVED83[x], rung(x, PROVED72, 2)) for x in range(1, 27)]
    print(
        "Phi83 raised from two rungs down at volumes",
        {x: better83[x] for x in range(27) if better83[x] > PROVED83[x]},
    )
    for label, t83 in (
        ("proved Phi83 (Lean `low94'`)", PROVED83),
        ("Phi83 raised as above (not in Lean)", better83),
    ):
        better = [0] + [max(PROVED[x], bound94(x, t83)) for x in range(1, 27)]
        print(
            f"cascade with {label}: Phi94 raised at",
            {x: better[x] for x in range(27) if better[x] > PROVED[x]},
        )
        total = 0
        for r in range(26, 33):
            bad = sorted((bound(s, r, better), s) for s in shapes(r, r, 10))
            bad = [t for t in bad if t[0][0] < 298]
            total += len(bad)
            print(f"  r={r}: open shapes {len(bad)}", bad[0] if bad else "")
        print("open shapes in total:", total)
