#!/usr/bin/env python3
"""Check claims about defect D, collisions X, boundary for explicit sets.

Mirrors Lean: B_p(S) = {w not in S : w differs from some v in S only at p},
ext = |union B_p|, X = sum_p |B_p| - ext, D = R*k - sum_p |roots_p(S)|.
Always asserts the proved identity ext + (m+1)*D + X = R*k*m.
"""


def stats(S, n, k):
    S = set(S)
    m = n - k
    B = []
    for p in range(k):
        Bp = set()
        for v in S:
            used = set(v)
            for x in range(n):
                if x not in used:
                    w = v[:p] + (x,) + v[p + 1 :]
                    if w not in S:
                        Bp.add(w)
        B.append(Bp)
    ext = len(set().union(*B))
    X = sum(len(b) for b in B) - ext
    roots = sum(len({v[:p] + v[p + 1 :] for v in S}) for p in range(k))
    D = len(S) * k - roots
    assert ext + (m + 1) * D + X == len(S) * k * m, "identity failed"
    return ext, D, X


def E(r):
    return sum(bin(i).count("1") for i in range(r))


def hamming(R, n, k, d):
    """First R binary labels; bit p set -> fresh symbol k+p, else symbol p."""
    return [
        tuple((k + p) if (i >> p) & 1 else p for p in range(d)) + tuple(range(d, k))
        for i in range(R)
    ]


def star(n, k, j=None):
    c = tuple(range(k))
    S = {c}
    for p in range(j or k):
        for s in range(k, n):
            S.add(c[:p] + (s,) + c[p + 1 :])
    return S


if __name__ == "__main__":
    # 1. two adjacent vertices in one coordinate line
    for n, k in [(5, 3), (7, 3), (9, 3)]:
        a = tuple(range(k))
        b = (k,) + a[1:]
        ext, D, X = stats({a, b}, n, k)
        if (D, X) != (1, 0):
            raise AssertionError(f"adjacent pair A({n},{k}): unexpected (D,X)={(D, X)}")
        print(f"adjacent pair A({n},{k}): (ext,D,X) =", (ext, D, X))
    # 2. diagonal 2-slice matching, m = 2R-2
    for R in (2, 3, 4):
        k = 3
        n = 2 * R + (k - 2)
        S = {(i, R + i) + tuple(range(2 * R, 2 * R + k - 2)) for i in range(R)}
        ext, D, X = stats(S, n, k)
        if (D, X) != (0, R * R - R):
            raise AssertionError(
                f"S_diag R={R}: unexpected (D,X)={(D, X)}, expected (0, {R * R - R})"
            )
        print(
            f"S_diag R={R} A({n},{k}) m={n - k}: (ext,D,X) =",
            (ext, D, X),
            "R^2-R =",
            R * R - R,
            "E(R) =",
            E(R),
        )
    # 3. d-boxes: X should be 0
    for d, n, k in [(2, 6, 3), (3, 8, 4), (3, 9, 4)]:
        S = set(hamming(2**d, n, k, d))
        ext, D, X = stats(S, n, k)
        if X != 0:
            raise AssertionError(f"box d={d} A({n},{k}): expected X=0, got {X}")
        print(f"box d={d} A({n},{k}): (ext,D,X) =", (ext, D, X))
    # 4. A(10,5) R=26: full star vs Hamming ball
    st = star(10, 5)
    hb = set(hamming(26, 10, 5, 5))
    s_ext, s_D, s_X = stats(st, 10, 5)
    h_ext, h_D, h_X = stats(hb, 10, 5)
    if len(st) != 26 or len(hb) != 26:
        raise AssertionError(f"expected R=26 sets, got star={len(st)}, HB={len(hb)}")
    if not h_ext < s_ext:
        raise AssertionError(
            f"expected Hamming ball boundary < star boundary, got {h_ext} >= {s_ext}"
        )
    print("A(10,5) R=26 star :", (len(st), s_ext, s_D, s_X))
    print("A(10,5) R=26 HB   :", (len(hb), h_ext, h_D, h_X), "E(26) =", E(26))
    print(
        "dX =",
        s_X - h_X,
        " dD =",
        h_D - s_D,
        " slope =",
        (s_X - h_X) / (h_D - s_D),
        " m+1 =",
        6,
    )
