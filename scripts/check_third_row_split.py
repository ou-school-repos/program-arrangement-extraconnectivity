"""Check the largest-slice split for the third-row profile G.

G(R) = P(R) for R <= 2m+1 and G(2m+2+t) = 2m^2+4m+t^2+3t for 0 <= t <= tau(m),
where tau(m) is the largest t with 2m^2-4tm-t^2-3t-4 >= 0.  If 2e(S) > G(R) then
some word has degree >= ceil((G(R)+1)/R), so a largest slice a satisfies
2a-2 >= that degree.  List the (m, t, a) with G(a)+G(b)+2b > G(R) in that range.
usage: check_third_row_split.py [mmax]
"""
import sys


def prof(m, x):
    return (m + 1) * m + (x - m) * (x - m - 1) if x >= m else x * (x - 1)


def tau(m):
    t = 0
    while 2 * m * m - 4 * (t + 1) * m - (t + 1) ** 2 - 3 * (t + 1) - 4 >= 0:
        t += 1
    return t


def main():
    mmax = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    for m in range(4, mmax + 1):
        ta = tau(m)

        def g(x):
            if x <= 2 * m + 1:
                return prof(m, x)
            return 2 * m * m + 4 * m + (x - 2 * m - 2) ** 2 + 3 * (x - 2 * m - 2)

        bad = []
        for t in range(1, ta + 1):
            r = 2 * m + 2 + t
            gr = g(r)
            deg = -(-(gr + 1) // r)
            amin = (deg + 2 + 1) // 2
            for a in range(max(amin, 1), r):
                b = r - a
                if g(a) + g(b) + 2 * b > gr:
                    bad.append((t, a, g(a) + g(b) + 2 * b - gr))
        print(m, "tau", ta, "failures", bad[:8], len(bad))


main()
