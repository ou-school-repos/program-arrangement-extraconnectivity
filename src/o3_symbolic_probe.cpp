// Probe: how much of the dual-certified O3 boundary table does the symbolic
// bound `o3Num` (RootedBoundsResearch.lean) recover?  For each volume t of O3
// in H, every split t = l + h (l swaps, l <= C(k,2)) is evaluated at the best
// integer parameters (r, p, q) and the minimum over splits is compared with
// the table used by `layer` in a105_bound_ablation.cpp.
#include <algorithm>
#include <iostream>
#include <vector>

namespace {

long long choose2(long long x) { return x * (x - 1) / 2; }

// Mirrors `o3Num` / `o3CeilLower` in RootedBoundsResearch.lean exactly.
long long o3Num(long long m, long long k, long long l, long long h, long long r,
                long long p, long long q) {
    const long long cCod = std::max(m - 1, 2LL);
    return p * ((k - 2) * m) * l + (r - 1) * (k * m - 3) * h -
           cCod * (l * h + choose2(h)) - h * choose2(r) - (p + 1 - q) * h -
           l * choose2(q);
}

long long ceilDiv(long long a, long long b) {
    return a >= 0 ? (a + b - 1) / b : -((-a) / b);
}

long long bestSplit(int m, int k, int l, int h, bool pEqualsRMinusOne) {
    long long best = 0;
    for (int r = 2; r <= 60; ++r) {
        for (int p = 1; p <= r - 1; ++p) {
            if (pEqualsRMinusOne && p != r - 1)
                continue;
            for (int q = 1; q <= p + 1; ++q)
                best = std::max(best, ceilDiv(o3Num(m, k, l, h, r, p, q),
                                              choose2(r)));
        }
    }
    return best;
}

void report(const char *name, int m, int k, const std::vector<int> &table) {
    std::cout << name << ": t table  all-(r,p,q)  p=r-1\n";
    for (int t = 0; t < static_cast<int>(table.size()); ++t) {
        long long minAll = 1'000'000, minTop = 1'000'000;
        for (int l = 0; l <= std::min(t, k * (k - 1) / 2); ++l) {
            minAll = std::min(minAll, bestSplit(m, k, l, t - l, false));
            minTop = std::min(minTop, bestSplit(m, k, l, t - l, true));
        }
        std::cout << "  t=" << t << " table=" << table[static_cast<size_t>(t)]
                  << " symbolic=" << minAll << " p=r-1:" << minTop
                  << (minAll > table[static_cast<size_t>(t)] ? "  EXCEEDS" : "")
                  << "\n";
    }
}

} // namespace

int main() {
    report("A(9,4)", 5, 4,
           {0, 10, 20, 27, 30, 31, 33, 35, 36, 36, 37, 37, 37, 37, 37, 37, 37,
            36, 36, 36, 35, 35, 34, 34, 33, 33, 32});
    report("A(8,3)", 5, 3,
           {0, 5, 10, 12, 13, 14, 13, 14, 14, 14, 14, 14, 13, 13, 12, 12, 11,
            11, 10, 10, 9, 8, 8, 7, 6, 6, 5});
    return 0;
}
