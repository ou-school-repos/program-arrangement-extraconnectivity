// Arithmetic audit for the two-band top-collision prediction Xi(k,R).
//
// Xi(k,R) is the predicted maximum cross-collision count at defect E(R):
//   binary band  R <= 2^k:       C_constant(R) - E(R)
//   ternary band 2^k < R <= 3*2^(k-1): (k-1)(R-2^k) - 2 E(R-2^k)
// with natural-number truncation.
//
// For zero-deficit 2- and 3-slice partitions a1 >= a2 (>= a3) of R, the exact
// cross-collision slice recurrence is
//   Xi(k+1,R) = Xi(k,a1) + ... + boundary contribution.
// This tool checks the necessary arithmetic condition that the boundary budget
//   budget = Xi(k+1,R) - sum_i Xi(k,a_i)
// is nonnegative for all such partitions (k <= 5, R <= 48).  Bounding the
// actual slice boundary |∂Q_i ∩ P| by this budget is a separate structural
// lemma; the tool deliberately does not substitute a loose generic bound.
//
// Usage:
//   audit_xi_partitions [KMAX=5] [RMAX=48]
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

static std::vector<long long> E, SBL;

static long long popcount64(long long x) {
    return __builtin_popcountll(static_cast<unsigned long long>(x));
}

static void init_tables(int nmax) {
    E.assign(nmax + 1, 0);
    SBL.assign(nmax + 1, 0);
    for (int n = 1; n <= nmax; ++n)
        E[n] = E[n - 1] + popcount64(n - 1);
    for (int R = 1; R <= nmax; ++R) {
        long long s = 0;
        for (int x = 1; x < R; ++x)
            s += 64 - __builtin_clzll(static_cast<unsigned long long>(x));
        SBL[R] = (R - 1) + s;
    }
}

static long long Xi(int k, int R) {
    long long p = 1LL << k;
    if (R <= p) {
        long long v = SBL[R] - 2 * E[R];
        return v > 0 ? v : 0;
    }
    if (k == 0 || R > 3 * (1LL << (k - 1)))
        return -1; // outside the attainment range
    int b = R - static_cast<int>(p);
    long long v = 1LL * (k - 1) * b - 2 * E[b];
    return v > 0 ? v : 0;
}

int main(int argc, char **argv) {
    int KMAX = argc > 1 ? std::atoi(argv[1]) : 5;
    int RMAX = argc > 2 ? std::atoi(argv[2]) : 48;
    init_tables(256);

    long long checks2 = 0, checks3 = 0, failures = 0;
    long long minBudget2 = (1LL << 60), minBudget3 = (1LL << 60);
    int arg2 = -1, arg3 = -1;

    for (int k = 1; k <= KMAX; ++k) {
        int maxR = std::min(RMAX, 3 * (1 << (k - 1)));
        for (int R = 1; R <= maxR; ++R) {
            long long rhs = Xi(k + 1, R);
            if (rhs < 0)
                continue;

            // Zero-deficit two-slice partitions: E(R) = E(a)+E(b)+min(a,b).
            for (int b = 1; b <= R / 2; ++b) {
                int a = R - b;
                if (E[R] != E[a] + E[b] + b)
                    continue;
                long long budget = rhs - Xi(k, a) - Xi(k, b);
                ++checks2;
                if (budget < 0) {
                    ++failures;
                    if (failures <= 20)
                        std::printf("NEG2 k=%d R=%d (%d,%d) budget=%lld\n", k,
                                    R, a, b, budget);
                }
                if (budget < minBudget2) {
                    minBudget2 = budget;
                    arg2 = (k << 24) | (R << 12) | a;
                }
            }

            // Zero-deficit three-slice partitions:
            // E(R) = (R-max) + E(a)+E(b)+E(c),  a >= b >= c.
            for (int c = 1; c <= R / 3; ++c) {
                for (int b = c; b <= (R - c) / 2; ++b) {
                    int a = R - b - c;
                    if (a < b)
                        continue;
                    if (E[R] != (R - a) + E[a] + E[b] + E[c])
                        continue;
                    long long budget = rhs - Xi(k, a) - Xi(k, b) - Xi(k, c);
                    ++checks3;
                    if (budget < 0) {
                        ++failures;
                        if (failures <= 20)
                            std::printf(
                                "NEG3 k=%d R=%d (%d,%d,%d) budget=%lld\n", k, R,
                                a, b, c, budget);
                    }
                    if (budget < minBudget3) {
                        minBudget3 = budget;
                        arg3 = (k << 24) | (R << 12) | a;
                    }
                }
            }
        }
    }

    std::printf("Xi partition arithmetic: k<=%d R<=%d\n", KMAX, RMAX);
    std::printf("2-slice partitions: %lld, min boundary budget: %lld", checks2,
                minBudget2);
    if (checks2)
        std::printf(" (k=%d R=%d a=%d)", arg2 >> 24, (arg2 >> 12) & 0xFFF,
                    arg2 & 0xFFF);
    std::printf("\n3-slice partitions: %lld, min boundary budget: %lld",
                checks3, minBudget3);
    if (checks3)
        std::printf(" (k=%d R=%d a=%d)", arg3 >> 24, (arg3 >> 12) & 0xFFF,
                    arg3 & 0xFFF);
    std::printf("\nnegative budgets: %lld -> %s\n", failures,
                failures == 0 ? "PASS" : "FAIL");
    return failures == 0 ? 0 : 1;
}
