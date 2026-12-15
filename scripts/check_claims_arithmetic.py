#!/usr/bin/env python3
"""Sanity-check the arithmetic paper claims stated as Props in Claims.lean.

Checks (exhaustively for small parameters): two-regular recursion of E,
power-of-two partition gap, exact supremum density f(R) >= 1, and the
C(R) formula X(HB_R) = (R - f(R))/2.
"""


def pop(i):
    return bin(i).count("1")


N = 1 << 12
E = [0]
for i in range(N):
    E.append(E[-1] + pop(i))
bl = lambda x: x.bit_length()


def C_constant(R):  # mirrors Lean C_constant: (R-1) + sum_bit_length R - E R
    return (R - 1) + sum(bl(x) for x in range(1, R)) - E[R]


# two-regular recursion
for m in range(0, N // 2):
    assert E[2 * m] == 2 * E[m] + m, m
    assert E[2 * m + 1] == 2 * E[m] + m + pop(m), m

# sup density: d = ceil log2 R = bit_length(R-1)
for R in range(1, N):
    d = bl(R - 1)
    f = 4 * E[R] - R * (2 * d + 1) + 2 ** (d + 1)
    assert f >= 1, R
    C = (
        (R - 1) + sum(bl(x) for x in range(1, R)) - E[R] + E[R]
    )  # = (R-1)+sum L ... see below
    # X(HB_R)=C-E with C=(R-1)+sum_{x<R} bl(x)-E ... use Lean: C_constant = (R-1)+sum_bit_length R - E
    Lean_C = (R - 1) + sum(bl(x) for x in range(1, R)) - E[R]
    X = Lean_C - E[R]
    assert 2 * X == R - f, (R, X, f)


# partition gap: all partitions of 2^d (d<=5) into >=2 parts, except (h,h)
def parts(n, mx=None):
    mx = n if mx is None else mx
    if n == 0:
        yield []
        return
    for a in range(min(n, mx), 0, -1):
        for r in parts(n - a, a):
            yield [a] + r


for d in range(1, 6):
    n = 2**d
    h = n // 2
    for p in parts(n):
        if len(p) < 2 or p == [h, h]:
            continue
        assert sum(E[a] for a in p) + n - max(p) <= E[n] - (d - 1), (d, p)
print("all arithmetic claims check out")
