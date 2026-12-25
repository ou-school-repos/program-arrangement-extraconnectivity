// Middle case of the A(m+3,3) plateau window: the largest slice holds q words,
// V(1 - 2V/(3R)) < q < V - 2m, with V = (m+2)(m+1). Every (m, R, q) is tested
// against proved bounds only:
//   |dS| >= (slice boundary of T) + m q + |dU| - 2 d,  d = R - q
// (a word outside the slice has at most one neighbor in it).
// and, over the three coordinate directions, 2|dS| >= 3 min sum of slice
// boundaries over m+3 slices of at most q words that add to R.
// Slice boundary (A(m+2,2), t = V - q remaining words): Poincare, degree bound,
// the small-set lemma (t <= 2m gives m t), and removal of a minimum degree word
// from a set of size t - 1. |dU|: degree bound d(3m - d + 1), Laplacian gap m
// of A(m+3,3), and for U also the half-volume bound and its own three-direction
// slice sum.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>

namespace {

using Int = long long;

Int ceil_div(const Int a, const Int b) { return (a + b - 1) / b; }

// Lower bounds L(t) for the boundary of t words of A(m+2,2).
std::vector<Int> slice_bounds(const Int m) {
    const Int V = (m + 2) * (m + 1);
    std::vector<Int> low(static_cast<std::size_t>(V) + 1, 0);
    for (Int t = 1; t <= V / 2; ++t) {
        Int bound = std::max({ceil_div(m * t * (V - t), V), t * (2 * m - t + 1),
                              t >= m + 1 ? m * (m + 1) : Int{0},
                              t <= 2 * m ? m * t : Int{0}});
        // Removing a minimum degree word (degree at most floor(2e/t)) leaves
        // t - 1 words: B >= L(t-1) + 2m - 2 floor((2mt - B)/t).
        const Int previous = low[static_cast<std::size_t>(t - 1)];
        while (bound + 2 * ((2 * m * t - bound) / t) < previous + 2 * m)
            ++bound;
        low[static_cast<std::size_t>(t)] = bound;
    }
    for (Int t = V / 2 + 1; t <= V; ++t)
        low[static_cast<std::size_t>(t)] = low[static_cast<std::size_t>(V - t)];
    return low;
}

// F[R]: least total slice boundary over m+3 slices, each of at most q words,
// holding R words in all.
std::vector<Int> split_bounds(const std::vector<Int> &low, const Int m,
                              const Int q, const Int most) {
    const Int none = 1LL << 50;
    std::vector<Int> best(static_cast<std::size_t>(most) + 1, none);
    best[0] = 0;
    for (Int slice = 0; slice < m + 3; ++slice)
        for (Int total = most; total > 0; --total)
            for (Int t = 1; t <= std::min(q, total); ++t)
                best[static_cast<std::size_t>(total)] =
                    std::min(best[static_cast<std::size_t>(total)],
                             best[static_cast<std::size_t>(total - t)] +
                                 low[static_cast<std::size_t>(t)]);
    return best;
}

// Number of (R, q) in the middle case, first <= R <= last, that stay open.
Int uncovered(const Int m, const std::vector<Int> &low, const Int first,
              const Int last, const bool report) {
    const Int V = (m + 2) * (m + 1);
    const Int N = (m + 3) * V;
    Int bad = 0;
    std::vector<std::vector<Int>> split;
    for (Int q = 0; q < V - 2 * m; ++q)
        split.emplace_back(); // filled only where the first bound fails
    for (Int R = first; R <= last; ++R)
        for (Int q = 1; q < V - 2 * m && q <= R; ++q) {
            if (3 * R * q <= V * (3 * R - 2 * V))
                continue; // evenly spread case
            const Int d = R - q;
            // U lies in S, so its slices also hold at most q words, and the
            // half-volume bound of A(m+3,3) applies from d = m + 1 to N / 2.
            Int rest = std::max(
                {Int{0}, d * (3 * m - d + 1), ceil_div(m * d * (N - d), N),
                 d >= m + 1 && 2 * d <= N ? 2 * m * (m + 1) : Int{0}});
            auto &table = split[static_cast<std::size_t>(q)];
            if (low[static_cast<std::size_t>(V - q)] + m * q + rest - 2 * d <
                m * V) {
                if (table.empty())
                    table = split_bounds(low, m, q, (m + 2) * (m + 2));
                rest = std::max(
                    rest, ceil_div(3 * table[static_cast<std::size_t>(d)], 2));
            }
            const Int bound =
                low[static_cast<std::size_t>(V - q)] + m * q + rest - 2 * d;
            if (bound >= m * V)
                continue;
            const Int all = table[static_cast<std::size_t>(R)];
            if (3 * all > 2 * (m * V - 1))
                continue;
            if (++bad <= 4 && report)
                std::cout << "m=" << m << " R=" << R << " q=" << q << " short "
                          << m * V - std::max(bound, ceil_div(3 * all, 2))
                          << '\n';
        }
    return bad;
}

} // namespace

int main(int argc, char **argv) {
    // m = 11..60 pass; m = 4..10 keep uncovered pairs.
    const Int max_m = argc > 1 ? std::atoll(argv[1]) : 40;
    const Int min_m = argc > 2 ? std::atoll(argv[2]) : 11;
    Int last_bad = 0;
    for (Int m = min_m; m <= max_m; ++m) {
        const Int V = (m + 2) * (m + 1);
        const std::vector<Int> low = slice_bounds(m);
        const Int bad = uncovered(m, low, V - 2 * m, (m + 2) * (m + 2), true);
        // Control: m full rows and one word, of size m(m+1)+1, is below mV, so
        // bounds that leave nothing uncovered there are wrong.
        if (uncovered(m, low, V - 2 * m - 1, V - 2 * m - 1, false) == 0) {
            std::cout << "m=" << m << " control failed" << std::endl;
            return 1;
        }
        if (bad > 0) {
            std::cout << "m=" << m << " uncovered pairs: " << bad << '\n';
            last_bad = m;
        }
    }
    std::cout << "checked m=" << min_m << ".." << max_m
              << ", last m with a gap: " << last_bad << std::endl;
    return last_bad == 0 ? 0 : 1;
}
