// Spread-regime check for the third-row profile lemma
// (docs/2026-12-20-third-row.md).
//
// Lemma Z: if every slice of S (|S| = N) has <= a words, then
//   2e(S) <= N * min(2a-2, a + N/a - 2).
// (Bipartite graph slices x lines with N edges and all degrees <= a:
//  sum d^2 <= N(a + N/a).)  This is increasing in a.
//
// For |S| = N = 2m+2+t take the regime a <= m, a >= t+1, b = N-a <= 2m+1 where
// the split deficit is D_C(a)/2 = -a^2 + a(m+t+3) - mt - 2m - t - 3.  Let ac be
// the largest a <= m with D_C(a) < 0 (ac >= t+1 since D_C(t+1)/2 = t-m-1).
// All a <= ac are then covered by Z (monotone), so the profile bound
// 2e <= T(t) = 2m^2+4m+t^2+3t follows if Z(ac) <= T(t); a > ac by D_C >= 0.
//
// usage: check_third_row_spread [mmax=2000] ; prints failing (m,t), exit 1 on
// any.
#include <cstdio>
#include <cstdlib>

int main(int argc, char **argv) {
    const long mmax = argc > 1 ? std::atol(argv[1]) : 2000;
    long fails = 0, worst_m = 0, worst_t = 0;
    double worst = 1e18;
    for (long m = 4; m <= mmax; ++m) {
        for (long t = 1; t <= m - 3; ++t) {
            const long n = 2 * m + 2 + t;
            const long T = 2 * m * m + 4 * m + t * t + 3 * t;
            long ac = t + 1;
            for (long a = m; a >= t + 1; --a) {
                if (-a * a + a * (m + t + 3) - m * t - 2 * m - t - 3 < 0) {
                    ac = a;
                    break;
                }
            }
            // Z(ac) <= T: via 2a-2 or via a + N/a - 2 (multiply by a)
            const bool deg_ok = n * (2 * ac - 2) <= T;
            const bool rook_ok = n * (ac * ac + n - 2 * ac) <= ac * T;
            if (!(deg_ok || rook_ok)) {
                std::printf("FAIL m=%ld t=%ld ac=%ld\n", m, t, ac);
                ++fails;
            } else {
                const double margin =
                    static_cast<double>(T) -
                    static_cast<double>(n) *
                        (static_cast<double>(ac) +
                         static_cast<double>(n) / static_cast<double>(ac) - 2);
                if (margin < worst) {
                    worst = margin;
                    worst_m = m;
                    worst_t = t;
                }
            }
        }
    }
    std::printf(
        "m<=%ld: %ld failures; smallest rook-margin %.2f at (m,t)=(%ld,%ld)\n",
        mmax, fails, worst, worst_m, worst_t);
    return fails ? 1 : 0;
}
