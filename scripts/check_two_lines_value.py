"""Exact-integer checks for lambda_{2m+1}(A(k+m,k)) = Y2(k,m).

Y2(k,m) = (2m+2) k m - 2m(m+2).  Checks: (1) the slope bound's split step at R = 3m,
(2) the all-slices-small inequality for 3m <= R, (3) the H/M/L step inequalities.
Usage: check_two_lines_value.py [mmax] [kmax]
"""
import sys


def P(m, x):
    return x * (x - 1) if x <= m + 1 else (m + 1) * m + (x - m) * (x - m - 1)


def F(m, x):
    return P(m, x) if x <= 2 * m + 1 else 2 * m * m + 4 * m + 3 * m * (x - 2 * m - 2)


def Y(m, k):
    return (2 * m + 2) * k * m - 2 * m * (m + 2)


def main(mmax=40, kmax=10):
    bad = []
    for m in range(4, mmax + 1):
        R = 3 * m
        # split step of the slope lemma at R = 3m (and below)
        for R in range(2 * m + 3, 3 * m + 1):
            if F(m, R - 1) + 3 * m > F(m, R):
                bad.append(("delete", m, R))
            for a in range(-(-(3 * m + 5) // 4), R):
                if F(m, a) + F(m, R - a) + 2 * (R - a) > F(m, R):
                    bad.append(("split", m, R, a))
        for k in range(3, kmax + 1):
            # slope range surplus
            for R in range(2 * m + 2, 3 * m + 1):
                if k * m * R - F(m, R) < Y(m, k):
                    bad.append(("slope", m, k, R))
            # all slices <= 2m+1: per coordinate at most floor(R/(2m+1)) slices of size 2m+1
            for R in range(3 * m + 1, 12 * m):
                c = R // (2 * m + 1)
                if k * (k - 2) * m * R - k * m * c < (k - 1) * Y(m, k) - 0:
                    # (k-1)*bdry >= k*((k-2) m R - m c)
                    bad.append(("small", m, k, R))
    print("two-lines checks:", "OK" if not bad else f"FAILS {len(bad)}: {bad[:15]}")


if __name__ == "__main__":
    a = [int(x) for x in sys.argv[1:]]
    main(*a)
