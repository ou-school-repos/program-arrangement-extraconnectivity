// Is the A(m+2,2) edge count superadditive over slices? With e(R) the most
// edges on R words of A(m+2,2) (row filling, thm:a2-profile) and slice sizes
// q_1 >= q_2 >= ... (at least two) summing to R < (m+1)(m+2), test
//   e(R) >= sum_i e(q_i) + X(q),
// X(q) the most cross-slice edges when a line holds at most m+1 words, one per
// slice (columns filled greedily by the largest remaining slices).
// The second count uses min(X, sum e(q_i) / 2) in place of X.
// Caution: X ignores that a word's symbols are distinct (two full lines in
// different slices share at most m projections, not m+1), so a violation here is
// a slack model, not a counterexample. The first ones are two parts of size m+1.
// Usage: bin/check_slice_superadditivity mmax [list]
#include <algorithm>
#include <cstddef>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <numeric>
#include <vector>

// e(R) = (W(R) - 2R) / 2, W the sum of squared row and column counts of the
// row-filled set in an n x n grid without its diagonal.
static long edges(int n, int R) {
    std::vector<long> col(static_cast<std::size_t>(n), 0);
    long w = 0;
    for (int i = 0, left = R; left > 0; ++i) {
        const int take = std::min(left, n - 1);
        for (int j = n - 1, used = 0; used < take; --j)
            if (j != i)
                ++col[static_cast<std::size_t>(j)], ++used;
        w += static_cast<long>(take) * take;
        left -= take;
    }
    w = std::accumulate(col.begin(), col.end(), w,
                        [](long acc, long c) { return acc + c * c; });
    return (w - 2 * R) / 2;
}

static long cross(std::vector<int> q, int cap) {
    long x = 0;
    while (!q.empty() && q.front() > 0) {
        long c = 0;
        for (std::size_t i = 0; i < q.size() && c < cap && q[i] > 0; ++i)
            --q[i], ++c;
        x += c * (c - 1) / 2;
        std::sort(q.begin(), q.end(), std::greater<int>());
    }
    return x;
}

int main(int argc, char **argv) {
    const int mmax = argc >= 2 ? std::atoi(argv[1]) : 0;
    const bool list = argc == 3; // print the splits failing the second count
    if (mmax < 1 || mmax > 8) {
        std::fprintf(stderr, "usage: %s mmax [list]  (mmax 1..8)\n", argv[0]);
        return 2;
    }
    for (int m = 1; m <= mmax; ++m) {
        const int limit = (m + 1) * (m + 2);
        std::vector<long> e(static_cast<std::size_t>(limit));
        for (int R = 0; R < limit; ++R)
            e[static_cast<std::size_t>(R)] = edges(m + 2, R);
        long splits = 0, bad = 0, tight = 0, worst = 0;
        long bad2 = 0, worst2 = 0;
        std::vector<int> witness2;
        int first = 0; // smallest R failing the first count
        std::vector<int> q, witness;
        for (int R = 2; R < limit; ++R) {
            std::function<void(int, int, long)> rec = [&](int left, int top,
                                                          long inner) {
                if (left == 0) {
                    if (q.size() < 2)
                        return;
                    ++splits;
                    const long x = cross(q, m + 1);
                    const long gap = e[static_cast<std::size_t>(R)] - inner - x;
                    const long gap2 = e[static_cast<std::size_t>(R)] - inner -
                                      std::min(x, inner / 2);
                    bad2 += gap2 < 0;
                    if (gap2 < 0 && list) {
                        std::printf("  R=%d gap %ld X=%ld sum=%ld:", R, gap2,
                                    std::min(x, inner / 2), inner);
                        for (int v : q)
                            std::printf(" %d", v);
                        std::printf("\n");
                    }
                    if (gap2 < worst2)
                        worst2 = gap2, witness2 = q;
                    tight += gap == 0;
                    bad += gap < 0;
                    if (gap < 0 && !first)
                        first = R;
                    if (gap < worst)
                        worst = gap, witness = q;
                    return;
                }
                for (int a = std::min(left, top); a >= 1; --a) {
                    q.push_back(a);
                    rec(left - a, a, inner + e[static_cast<std::size_t>(a)]);
                    q.pop_back();
                }
            };
            rec(R, R, 0);
        }
        std::printf("m=%d: R<%d, %ld splits, %ld violations, %ld tight", m,
                    limit, splits, bad, tight);
        if (bad) {
            std::printf(", worst %ld at", worst);
            for (int a : witness)
                std::printf(" %d", a);
        }
        std::printf("\n  first failing R: %d (2m+1 = %d)", first, 2 * m + 1);
        std::printf("\n  with X <= inner/2: %ld violations", bad2);
        if (bad2) {
            std::printf(", worst %ld at", worst2);
            for (int a : witness2)
                std::printf(" %d", a);
        }
        std::printf("\n");
        std::fflush(stdout);
    }
    return 0;
}
