// Enumerate the capped bridge on exactly four occupied rows in A(m+2,2).
// Simultaneous symbol permutations fix the row labels to 0,1,2,3.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <numeric>
#include <vector>

int main() {
    for (int m = 4; m <= 9; ++m)
        for (int d = 0; d <= 1; ++d) {
            const int R = 4 * m - d, n = m + 2;
            int best = std::numeric_limits<int>::max();
            long long count = 0;
            std::vector<int> masks(4), cols(n);
            auto enumerate = [&](auto &&self, int i) -> void {
                if (i < 4) {
                    // If a row is short, relabel it as row zero.
                    for (int mask = 0; mask < (1 << n); ++mask) {
                        if ((mask & (1 << i)) ||
                            __builtin_popcount(static_cast<unsigned>(mask)) !=
                                m - (i == 0 ? d : 0))
                            continue;
                        masks[i] = mask;
                        self(self, i + 1);
                    }
                    return;
                }
                std::fill(cols.begin(), cols.end(), 0);
                for (int mask : masks)
                    for (int j = 0; j < n; ++j)
                        cols[j] += (mask >> j) & 1;
                int loss = 0, twice = 0;
                for (int mask : masks) {
                    int r = __builtin_popcount(static_cast<unsigned>(mask));
                    twice += r * (r - 1);
                    for (int j = 0; j < n; ++j)
                        loss += ((mask >> j) & 1) ? (m - r) * (m - cols[j])
                                                  : r * cols[j];
                }
                twice = std::accumulate(
                    cols.begin(), cols.end(), twice,
                    [](int acc, int c) { return acc + c * (c - 1); });
                if (m * twice + loss != R * (m * m - 2 * m + R))
                    std::abort();
                best = std::min(best, loss);
                ++count;
            };
            enumerate(enumerate, 0);
            std::printf("m=%d R=%d representatives=%lld minLoss=%d\n", m, R,
                        count, best);
        }
}
