#!/usr/bin/env python3
"""Scan full-star (R = k*m+1) vs embedded Hamming ball over all (n, k).

Hamming value H = (R*k - E(R))*m - C(R) (Lean hamming_profile), valid when the
embedding gate holds: d = bit_length(R-1) <= min(k, m).
Full-star boundary = C(k,2)*m*(m+1) (Lean card_boundary_fullStar).
Also checks the claimed closed forms D(star)=k*m, X(star)=C(k,2)*m*(m-1)
and score = (m+1)D + X on explicit stars.
"""

from math import comb

from check_collision_claims import star, stats

K_MAX, M_MAX = 40, 400


def E_table(N):
    t = [0]
    for i in range(N):
        t.append(t[-1] + bin(i).count("1"))
    return t


def hamming_value(R, k, m, E, bl_prefix):
    C = (R - 1) + bl_prefix[R] - E[R]  # bl_prefix[R] = sum_{x=1}^{R-1} bit_length(x)
    return (R * k - E[R]) * m - C


if __name__ == "__main__":
    N = K_MAX * M_MAX + 2
    E = E_table(N)
    bl = [0, 0]  # bl[R] = sum_{x=1}^{R-1} bit_length(x)
    for R in range(2, N + 1):
        bl.append(bl[R - 1] + (R - 1).bit_length())
    hits, tested = [], 0
    for k in range(2, K_MAX + 1):
        for m in range(1, M_MAX + 1):
            R = k * m + 1
            d = (R - 1).bit_length()
            if d > min(k, m):
                continue  # embedding gate fails
            tested += 1
            H = hamming_value(R, k, m, E, bl)
            S = comb(k, 2) * m * (m + 1)
            if H <= S:
                hits.append((k + m, k, m, R, H, S))
    print(f"embeddable pairs tested: {tested}")
    print("pairs with H <= star boundary (n,k,m,R,H,star):", hits)
    # closed forms on explicit stars
    for n, k in [(7, 3), (8, 4), (10, 5)]:
        m = n - k
        ext, D, X = stats(star(n, k), n, k)
        assert (ext, D, X) == (
            comb(k, 2) * m * (m + 1),
            k * m,
            comb(k, 2) * m * (m - 1),
        )
        score = (m + 1) * D + X
        assert score == k * (k + 1) * m * m // 2 - k * (k - 3) * m // 2
    print("star closed forms (ext, D, X, score) verified on A(7,3), A(8,4), A(10,5)")
