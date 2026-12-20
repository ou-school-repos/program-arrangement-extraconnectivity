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


def bl(x):
    return x.bit_length()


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
    X = C_constant(R) - E[R]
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


# Split linear threshold (thm:restricted), U <= 2B versus U > 2B.
def split_threshold():
    for k in range(3, 41):
        a_k = 2 * k + k * (k - 1) * ((k + 1) ** 2 + 4)
        p = k * (8 * k - 6)
        q = k * (k * k + 2 * k - 2)
        # never weaker than the single-case threshold (3k-2) A_k B / (2(k-2))
        assert p <= a_k and 2 * (k - 2) * q <= (3 * k - 2) * a_k, k
        for h in range(2, 41):
            b = k + (k - 1) * h
            g = (k - 2) * (h - 1)
            assert b <= (3 * k - 2) * (h - 1), (k, h)
            m = max(-(-(3 * k - 2) * p * b // (2 * (k - 2))), q * b)
            r, x_of = b * b, lambda u: k * (k - 1) * (4 * b * b + u * u)
            # U <= 2B: worst R = B^2, Delta = U = 2B
            assert x_of(2 * b) + 2 * k * r <= 2 * (m + 1) * g, (k, h)
            # U > 2B: convex in U, so the endpoints suffice
            for u in (2 * b, (k + 1) * b):
                lhs = k * (k - 1) * (4 * min(r, b * u // 2) + u * u)
                lhs += 2 * k * min(r, b * u // 2)
                assert lhs <= 2 * (m + 1) * (u - b), (k, h, u)


split_threshold()
print("split linear threshold: ok")
