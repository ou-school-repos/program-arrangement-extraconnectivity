// Planning tool for a Lean certificate of the bootstrap
//   Phi_{7,2} -> Phi_{8,3}(..60) -> Phi_{9,4}(27..60) -> Phi_{10,5}(33..60).
// Each rung is A(N,K) -> A(N+1,K+1) with N+1-K = 6.  For a slice shape
// x_1 >= ... >= x_m (m <= N+1) and pool P in [x_1, R] the plain bound is
//   max( sum phi(x_i), 6P - R + sum max(0, phi(x_i)+x_i-P) ).
// For each rung and each R this prints the exact minimum, the number of shapes,
// and how many shapes survive the cheap test
//   sum phi(x_i) + max(0, 6-m) x_1 >= target          (no pool enumeration).
// Inputs are only the tables Lean already proves (phi72, phi83better,
// phi94ext) plus the minima computed by the previous rung.
//
// Build: g++ -O3 -std=c++17 -o a105_bootstrap_plan src/a105_bootstrap_plan.cpp
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>

struct Rung {
    int parts, R, target;
    const std::vector<int> &phi;
    long long shapes = 0, hard = 0, open = 0, best = 1LL << 60;
    int hardM[11] = {};
    std::vector<int> a;

    Rung(int parts_, int R_, int target_, const std::vector<int> &phi_)
        : parts(parts_), R(R_), target(target_), phi(phi_) {}

    void leaf() {
        shapes++;
        const int m = static_cast<int>(a.size()), x1 = a[0];
        const long long sum =
            std::accumulate(a.begin(), a.end(), 0LL,
                            [&](long long acc, int x) { return acc + phi[x]; });
        long long low = 1LL << 60;
        for (int P = x1; P <= R; P++) {
            const long long b = std::accumulate(
                a.begin(), a.end(), 6LL * P - R, [&](long long acc, int x) {
                    return acc + std::max(0, phi[x] + x - P);
                });
            low = std::min(low, std::max(b, sum));
        }
        best = std::min(best, low);
        open += low < target;
        if (sum + (long long)std::max(0, 6 - m) * x1 < target)
            hard++, hardM[m]++;
    }
    void go(int left, int cap) {
        if (!left) {
            leaf();
            return;
        }
        if ((int)a.size() == parts)
            return;
        for (int x = std::min(left, cap); x >= 1; x--) {
            if (x * (parts - (int)a.size()) < left)
                break;
            a.push_back(x);
            go(left - x, x);
            a.pop_back();
        }
    }
};

static Rung run(int parts, int R, int target, const std::vector<int> &phi) {
    Rung g(parts, R, target, phi);
    g.go(R, R);
    return g;
}

static void report(const char *name, const Rung &g) {
    printf("%s R=%2d min=%4lld target=%d shapes=%7lld open=%6lld hard=%6lld m:",
           name, g.R, g.best, g.target, g.shapes, g.open, g.hard);
    for (int m = 1; m <= 10; m++)
        if (g.hardM[m])
            printf(" %d=%d", m, g.hardM[m]);
    printf("\n");
}

// argv[1] = flat floor c claimed for Phi_{8,3} on 27..60 (default: exact
// minima).
int main(int argc, char **argv) {
    const int floor83 = argc > 1 ? atoi(argv[1]) : 0;
    std::vector<int> f72 = {0,  10, 14, 17, 16, 19, 18, 20, 19,
                            18, 20, 19, 18, 19, 18, 17, 16};
    f72.resize(61, 0);
    std::vector<int> f83 = {0,  15, 24, 32, 36, 43, 46, 49, 48,
                            55, 58, 61, 60, 66, 68, 70, 69, 72,
                            72, 73, 74, 75, 76, 78, 77, 77, 76};
    f83.resize(61, 0);
    std::vector<int> f94 = {0,   20,  34,  47,  56,  67,  76,  84,  88,
                            95,  102, 109, 116, 123, 126, 129, 128, 135,
                            141, 143, 145, 144, 152, 157, 162, 163, 168};
    f94.resize(61, 0);

    for (int R = 17; R <= 60; R++) { // rung A0
        const bool flat = floor83 && R >= 27;
        const Rung g = run(8, R, flat ? floor83 : 0, f72);
        if (flat) {
            report("phi83", g);
            f83[R] = static_cast<int>(std::min<long long>(g.best, floor83));
        } else {
            f83[R] = std::max(f83[R], static_cast<int>(g.best));
            printf("phi83 %2d %lld\n", R, g.best);
        }
    }
    for (int R = 27; R <= 60; R++) { // rung A
        const Rung g = run(9, R, 170, f83);
        report("phi94", g);
        f94[R] = static_cast<int>(std::min<long long>(g.best, 170));
        fflush(stdout);
    }
    for (int R = 33; R <= 60; R++) { // rung B (the window)
        report("phi105", run(10, R, 298, f94));
        fflush(stdout);
    }
}
