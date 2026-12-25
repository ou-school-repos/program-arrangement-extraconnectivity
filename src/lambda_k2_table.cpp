// Table of lambda_h(A(m+2,2)) from the exact row-filling profile.
//
// With n = m+2 and R = q(n-1)+t, 0 <= t <= n-2, the least edge boundary of R
// words is B(R) = (2m+2)R - gq, where gq is the sum of squared line sums of
// the row-filled matrix (A2EdgeProfile).  lambda_h is the least B(R) over
// h+1 <= R <= |V|/2.  The table is printed with the minimizing R and the
// h-range where each value is attained.
//
// usage: lambda_k2_table m
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>

namespace {

long gq(long n, long q, long t) {
    return q * ((n - 1) * (n - 1) + 1) + (n - 2) * q * q + t * t +
           (2 * q - 1) * t + 2 * std::min(t, n - 1 - q);
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 2)
        return 1;
    const long m = std::atol(argv[1]);
    const long n = m + 2;
    const long half = n * (n - 1) / 2;
    std::vector<long> b(half + 1, 0);
    for (long r = 1; r <= half; ++r) {
        const long q = r / (n - 1);
        const long t = r % (n - 1);
        b[r] = (2 * m + 2) * r - gq(n, q, t);
    }
    long best = -1;
    long bestR = 0;
    for (long h = half - 1; h >= m; --h) {
        for (long r = h + 1; r <= half; ++r) {
            if (best < 0 || b[r] < best) {
                best = b[r];
                bestR = r;
            }
        }
        std::printf("h=%ld (h-m=%ld) lambda=%ld at R=%ld\n", h, h - m, best,
                    bestR);
        best = -1;
    }
    return 0;
}
