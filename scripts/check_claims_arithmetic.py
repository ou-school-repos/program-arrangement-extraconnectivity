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


# Split linear threshold (thm:restricted), U <= 5B/4 versus U > 5B/4.
def split_threshold():
    for k in range(3, 41):
        p = k * (89 * k - 57)
        q = k * (5 * k * k + 16 * k - 13)
        for h in range(2, 41):
            b = k + (k - 1) * h
            g = (k - 2) * (h - 1)
            # g >= (k-2) B / (3k-2), i.e. (3k-2)(h-1) - B = (2k-1)(h-2) >= 0
            assert (3 * k - 2) * (h - 1) >= b, (k, h)
            assert (3 * k - 2) * (h - 1) - b == (2 * k - 1) * (h - 2), (k, h)
            m = max(-(-(3 * k - 2) * p * b // (32 * (k - 2))), -(-q * b // 2))
            r = b * b - 1  # R < B^2
            # U <= 5B/4: worst Delta = U = floor(5B/4)
            for u in range(b, 5 * b // 4 + 1):
                lhs = 16 * (k * (k - 1) * (4 * r + u * u) + 2 * k * r)
                assert lhs <= k * (89 * k - 57) * b * b, (k, h, u)
            assert 32 * m * g >= k * (89 * k - 57) * b * b, (k, h)
            # U > 5B/4: R < min(B^2, 4BU/5), Delta <= U < (k+1)B
            for u in range(5 * b // 4 + 1, (k + 1) * b + 1):
                rr = min(r, 4 * b * u // 5 - 1)
                lhs = 5 * (k * (k - 1) * (4 * rr + u * u) + 2 * k * rr)
                assert lhs <= k * (5 * k * k + 16 * k - 13) * b * u, (k, h, u)
                assert k * (5 * k * k + 16 * k - 13) * b * u <= 2 * m * u, (k, h, u)
                assert u <= 5 * (u - b), (k, h, u)


split_threshold()
print("split linear threshold: ok")
