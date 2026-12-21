"""Symbolic certificates for the third-row proof (docs/2026-12-20-third-row.md).

Range: m >= 4, 1 <= s <= 2m/5, (m, s) != (5, 2).  Three families cover it:
s = 1, m = 4+u; s = 2, m = 6+u; s = 3+v, 2m = 5s+w (u, v, w >= 0 integers).  Each listed
expression must have only nonnegative coefficients, which proves it is >= 0 on the
whole family.  (The k = 2 base needs only m - s >= 3, true on this range; the
hypothesis (H) fails only at the excluded point (5, 2).)
usage: third_row_certificates.py
"""

from sympy import Poly, expand, symbols

U, V, W = symbols("u v w", nonnegative=True)


def quartic(m, t):
    """Q(m,t): 4R^2 D_C(a0) = 2Q for the degree-forced end of regime C."""
    return (
        4 * m**4
        - 4 * m**3 * t
        - 12 * m**2 * t**2
        - 12 * m**2 * t
        - 24 * m**2
        + 2 * m * t**3
        + 6 * m * t**2
        - 18 * m * t
        - 32 * m
        + t**4
        + 6 * t**3
        + 9 * t**2
        - 4 * t
        - 13
    )


def grid(m, t):
    """2(2m-t)(m-2t) - 2m - 2t - 20, the q = (b+1)/3 endpoint of the grid bound."""
    return 2 * (2 * m - t) * (m - 2 * t) - 2 * m - 2 * t - 20


def piecewise():
    """Q and the grid endpoint on 1 <= t <= 2m/5: t = 1..4, then t >= 5."""
    t5 = 5 + V
    m5 = (5 * t5 + W) / 2
    return {
        "Q, t=1, m>=5": (quartic(5 + W, 1), (W,)),
        "Q, t=2, m>=7": (quartic(7 + W, 2), (W,)),
        "Q, t=3, m>=9": (quartic(9 + W, 3), (W,)),
        "Q, t=4, m>=11": (quartic(11 + W, 4), (W,)),
        "Q, t>=5, 2m=5t+w": (quartic(m5, t5), (V, W)),
        "grid, t=1, m>=5": (grid(5 + W, 1), (W,)),
        "grid, t=2, m>=6": (grid(6 + W, 2), (W,)),
        "grid, t=3, m>=8": (grid(8 + W, 3), (W,)),
        "grid, t=4, m>=10": (grid(10 + W, 4), (W,)),
        "grid, t>=5, 2m=5t+w": (grid(m5, t5), (V, W)),
    }


FAMILIES = {
    "s=1, m=4+u": (1, 4 + U, (U,)),
    "s=2, m=6+u": (2, 6 + U, (U,)),
    "s=3+v, 2m=5s+w": (3 + V, (5 * (3 + V) + W) / 2, (V, W)),
}


def main():
    bad = 0
    for label, (s, m, gens) in FAMILIES.items():
        print("family", label)
        bad += check_family(s, m, gens)
    bad += check_quartic_grid()
    return bad


def check_family(s, m, gens):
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
        "slope lower end": 3 * m**2 - 4 * m * s + 14 * m - 12 * s - 41,
        "increment slack 3m-2s-4-2": 3 * m - 2 * s - 6,
        "hypothesis (H)": 2 * m**2 - 4 * s * m - s**2 - 3 * s - 4,
        "k=2 base m-s-3": m - s - 3,
    }
    bad = 0
    for name, e in exprs.items():
        poly = Poly(expand(e), *gens)
        neg = [c for c in poly.coeffs() if c < 0]
        status = "ok" if not neg else "NEGATIVE: " + str(poly.as_expr())
        bad += bool(neg)
        print(f"{name:55s} {status}")
    return bad


def check_quartic_grid():
    bad = 0
    # Leftover single cases: Q(4,1)<0 and Q(6,2)<0 are covered by the degree-forced
    # rounding argument in the doc (a0 rounds up to a >= m, deficit exactly 0 or > 0),
    # and the grid endpoint at (4,1) by the explicit two-level values 10,18,18,18 <= 20.
    # Record the raw values so the doc's numbers are reproducible.
    print(
        "Q(4,1) =",
        quartic(4, 1),
        " Q(6,2) =",
        quartic(6, 2),
        " grid(4,1) =",
        grid(4, 1),
    )
    for name, (e, gens) in piecewise().items():
        poly = Poly(expand(e), *gens)
        neg = [c for c in poly.coeffs() if c < 0]
        print(f"{name:55s} {'ok' if not neg else 'NEGATIVE'}")
        bad += bool(neg)
    return bad


if __name__ == "__main__":
    raise SystemExit(main())
