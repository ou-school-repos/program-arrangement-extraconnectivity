#!/usr/bin/env python3
"""A(10,5) window: plain slice recursion versus the symbol-exclusion bound.

For a shape x (largest part x1) and pool size P, with f = proved Phi_{9,4},
  A_s = max(0, f(x_s) + x_s - P),   B = max(0, 4 - (P - x1)),
  plain   = max(sum f, 6P - r + sum A_s)
  coupled = 6P - r + sum max(A_s, B) - B
and the bound is min over x1 <= P <= r of max(plain, coupled).

The "lifted" variant replaces B per secondary slice by sigma4(x_s - d) - d when
x_s > d = P - x1, where sigma4(m) = 4m - E(m) is the least total size of the four
coordinate projections of m words.
"""

from a105_open_shapes import PROVED, shapes


def phi(x):
    return PROVED[x] if x <= 26 else 170


def sigma4(m):
    return 4 * m - sum(bin(i).count("1") for i in range(m))


def bound(shape, r, lift=False):
    f = [phi(x) for x in shape]
    best = None
    for P in range(shape[0], r + 1):
        a = [max(0, v + x - P) for v, x in zip(f, shape)]
        b = max(0, 4 - (P - shape[0]))
        d = P - shape[0]
        if lift:
            c = [max(b, sigma4(x - d) - d if x > d else 0) for x in shape]
        else:
            c = [b] * len(shape)
        coupled = sum(max(y, z) for y, z in zip(a[1:], c[1:])) + a[0]
        v = max(sum(f), 6 * P - r + sum(a), 6 * P - r + coupled)
        if best is None or v < best[0]:
            best = (v, P)
    return best


if __name__ == "__main__":
    for lift, r in ((v, r) for v in (False, True) for r in range(26, 33)):
        if r == 26:
            print("lifted:" if lift else "single-vertex:")
        rows = [(bound(s, r, lift), s) for s in shapes(r, r, 10)]
        bad = sorted(t for t in rows if t[0][0] < 298)
        print(f"r={r}: min bound {min(rows)[0][0]}, open shapes {len(bad)}")
        for (v, P), s in bad[:3]:
            print(f"    {s} bound={v} P={P}")
