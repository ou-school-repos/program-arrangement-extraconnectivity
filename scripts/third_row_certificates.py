"""Symbolic certificates for the third-row proof (docs/2026-12-20-third-row.md).

Substitute m = 3s+u, s = 1+v with u, v >= 0 (this covers every m >= 3 and
1 <= s <= m/3).  Each listed expression must have only nonnegative coefficients in
(u, v), which proves it is >= 0 on the whole range.  (The k = 2 base needs only
m - s >= 3, true for m >= 4, s <= m/3.)
usage: third_row_certificates.py
"""
from sympy import Poly, expand, symbols

U, V = symbols("u v", nonnegative=True)


def main():
    s = 1 + V
    m = 3 * s + U
    d = 2 * m + 2 + s
    t0 = 2 * m**2 + 4 * m + s**2 + 3 * s
    h = 2 * m + 1 + s
    n2 = (m + 2) * (m + 1)
    sigma = 2 * m + s**2 + 3 * s - s * m
    exprs = {
        "b>=3: 3Dm-2T0": 3 * d * m - 2 * t0,
        "b=2, H empty: (m-1)D-sigma": (m - 1) * d - sigma,
        "b=2, pair: (m+1)m-sigma": (m + 1) * m - sigma,
        "b=1, three pairs: 3m+3-D": 3 * m + 3 - d,
        "b=0, six pairs: T0-3sm": t0 - 3 * s * m,
        "j>=1: 2Dm-T0": 2 * d * m - t0,
        "single heavy: m(N-1)-3Dm+T0": m * (n2 - 1) - 3 * d * m + t0,
        "N-2h": n2 - 2 * h,
        "(m-1)(N-2h)": (m - 1) * (n2 - 2 * h),
        "small slices k=3, R=6m": 10 * m**2 - 22 * m - 6 * s * m + 2 * s**2 + 6 * s,
        "slope both large": 4 * m**2 + 2 * m + 3 * s * m - s**2 - 3 * s - 12 * m,
        "slope lower end: 3m^2-4ms+14m-12s-41": 3 * m**2 - 4 * m * s + 14 * m - 12 * s - 41,
        "increment slack 3m-2s-4-2": 3 * m - 2 * s - 6,
    }
    bad = 0
    for name, e in exprs.items():
        poly = Poly(expand(e), V, U)
        neg = [c for c in poly.coeffs() if c < 0]
        status = "ok" if not neg else "NEGATIVE: " + str(poly.as_expr())
        bad += bool(neg)
        print(f"{name:55s} {status}")
    return bad


if __name__ == "__main__":
    raise SystemExit(main())
