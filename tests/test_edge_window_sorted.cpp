// The whole A(m+3,3) plateau window from one inequality. Slice S by the first
// coordinate and order the slice sizes q_1 >= ... >= q_{m+3}. Lines in that
// direction hold at most m+1 words, so they contribute m R - 2 P boundary
// edges, where P counts pairs of words of S differing only there. Slices i < j
// share at most q_j tails, so P <= sum (j-1) q_j. Hence
//     |dS| >= sum_j ( L(q_j) + q_j (m - 2(j-1)) )
// with L(t) a lower bound for the boundary of t words of A(m+2,2).
// With q the largest slice over all three directions, the three-direction sum
// 2|dS| >= 3 F_q(R) is used as well, and q <= V(1 - 2V/(3R)) is proved in
// general. For m = 4..30 every window size closes, using at m = 4 the exact
// A(6,2) profile computed here; the default run covers m = 4..20.
#include "finite_edge.hpp"

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <map>
#include <random>
#include <vector>

namespace {

using Int = long long;

// Lower bounds L(t) for the boundary of t words of A(m+2,2).
std::vector<Int> slice_bounds(const Int m, const bool strict_poincare = false) {
    const Int V = (m + 2) * (m + 1);
    std::vector<Int> low(static_cast<std::size_t>(V) + 1, 0);
    for (Int t = 1; t <= V / 2; ++t) {
        const Int numerator = m * t * (V - t);
        const Int poincare =
            strict_poincare ? numerator / V + 1 : (numerator + V - 1) / V;
        Int bound = std::max({poincare, t * (2 * m - t + 1),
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
    if (m == 4) { // exact minimum boundary in A(6,2), by exhaustive scan
        const auto scan = arrangement::finite::scan_edge_connectivity(
            6, 2, static_cast<int>(V / 2));
        for (Int t = 1; t <= V; ++t)
            low[static_cast<std::size_t>(t)] =
                t == V ? 0
                       : scan.min_edge_boundary[static_cast<std::size_t>(
                             std::min(t, V - t))];
        if (strict_poincare)
            for (Int t = 1; t < V; ++t)
                low[static_cast<std::size_t>(t)] = std::max(
                    low[static_cast<std::size_t>(t)], m * t * (V - t) / V + 1);
    }
    return low;
}

// least[R] over nonincreasing slice sizes adding to R, for R <= most.
std::vector<Int> least_boundary(const std::vector<Int> &low, const Int m,
                                const Int most) {
    const Int V = (m + 2) * (m + 1);
    const Int cap = std::min(V, most);
    const Int none = 1LL << 50;
    const auto width = static_cast<std::size_t>(cap) + 1;
    const auto at = [width](const Int rest, const Int top) {
        return static_cast<std::size_t>(rest) * width +
               static_cast<std::size_t>(top);
    };
    // next[rest][top]: slices after the current one, each at most top.
    std::vector<Int> next(static_cast<std::size_t>(most + 1) * width, none);
    for (Int top = 0; top <= cap; ++top)
        next[at(0, top)] = 0;
    std::vector<Int> here = next;
    for (Int j = m + 2; j >= 1; --j) {
        for (Int rest = 1; rest <= most; ++rest) {
            here[at(rest, 0)] = none;
            for (Int q = 1; q <= cap; ++q) {
                Int value = here[at(rest, q - 1)];
                if (q <= rest && next[at(rest - q, q)] < none)
                    value =
                        std::min(value, next[at(rest - q, q)] +
                                            low[static_cast<std::size_t>(q)] +
                                            q * (m - 2 * j));
                here[at(rest, q)] = value;
            }
        }
        next = here;
    }
    // least[R * width + q]: all slices, the largest of exactly q words.
    std::vector<Int> least(next.size(), none);
    for (Int R = 1; R <= most; ++R)
        for (Int q = 1; q <= std::min(cap, R); ++q)
            least[at(R, q)] =
                next[at(R - q, q)] + low[static_cast<std::size_t>(q)] + q * m;
    return least;
}

// F[R]: least total slice boundary over m+3 slices of at most q words.
std::vector<Int> split_bounds(const std::vector<Int> &low, const Int m,
                              const Int q, const Int most) {
    std::vector<Int> best(static_cast<std::size_t>(most) + 1, 1LL << 50);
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

// Number of window sizes with some largest slice size q left open, taking q
// as the largest over all three directions and slicing along that one.
Int open_sizes(const Int m, const std::vector<Int> &low, const Int first,
               const Int last, const bool require_strict = false) {
    const Int V = (m + 2) * (m + 1);
    const std::vector<Int> sorted = least_boundary(low, m, last);
    const Int width = std::min(V, last) + 1;
    std::vector<bool> open(static_cast<std::size_t>(last) + 1, false);
    for (Int q = 1; q < width; ++q) {
        const std::vector<Int> split = split_bounds(low, m, q, last);
        for (Int R = std::max(first, q); R <= last; ++R) {
            if (3 * R * q <= V * (3 * R - 2 * V))
                continue; // evenly spread, proved in general
            const Int bound =
                std::max(sorted[static_cast<std::size_t>(R * width + q)],
                         (3 * split[static_cast<std::size_t>(R)] + 1) / 2);
            if (require_strict ? bound <= m * V : bound < m * V)
                open[static_cast<std::size_t>(R)] = true;
        }
    }
    return std::count(open.begin(), open.end(), true);
}

// The sliced inequality with the true boundary inside each slice, on random
// sets of A(n,3).
bool inequality_holds(const int n, const int trials) {
    const arrangement::finite::Graph graph(n, 3);
    const auto all = graph.vertices();
    const std::vector<arrangement::finite::Word> words(all.begin(), all.end());
    std::mt19937 rng(1);
    for (int trial = 0; trial < trials; ++trial) {
        const auto density = static_cast<unsigned>(1 + trial % 9);
        std::map<arrangement::finite::Word, bool> in;
        for (const auto &word : words)
            in[word] = rng() % 10 < density;
        std::vector<Int> size(static_cast<std::size_t>(n), 0);
        Int boundary = 0;
        Int inside = 0;
        for (const auto &word : words) {
            if (!in[word])
                continue;
            const auto first = word[0];
            ++size[static_cast<std::size_t>(first)];
            for (const auto &other : graph.neighbors(word))
                if (!in[other]) {
                    ++boundary;
                    inside += other[0] == first ? 1 : 0;
                }
        }
        std::sort(size.rbegin(), size.rend());
        Int bound = inside;
        for (std::size_t j = 0; j < size.size(); ++j)
            bound += size[j] * (n - 3 - 2 * static_cast<Int>(j));
        if (boundary < bound)
            return false;
    }
    return true;
}

} // namespace

int main(int argc, char **argv) {
    const Int max_m = argc > 1 ? std::atoll(argv[1]) : 20;
    const Int min_m = argc > 2 ? std::atoll(argv[2]) : 4;
    for (const int n : {5, 6, 7})
        if (!inequality_holds(n, 2000)) {
            std::cout << "inequality fails in A(" << n << ",3)" << std::endl;
            return 1;
        }
    bool ok = true;
    for (Int m = min_m; m <= max_m; ++m) {
        const std::vector<Int> low = slice_bounds(m);
        const Int bad = open_sizes(m, low, m * (m + 1) + 2, (m + 2) * (m + 2));
        // Control: m full rows and one word is a real set below mV.
        if (open_sizes(m, low, m * (m + 1) + 1, m * (m + 1) + 1) == 0) {
            std::cout << "m=" << m << " control failed" << std::endl;
            return 1;
        }
        std::cout << "m=" << m << " open sizes: " << bad << std::endl;
        ok = ok && bad == 0;
        if (m <= 19) {
            const std::vector<Int> strict_low = slice_bounds(m, true);
            const Int strict_bad = open_sizes(
                m, strict_low, (m + 2) * (m + 1) + 1, (m + 2) * (m + 2), true);
            std::cout << "m=" << m
                      << " unresolved strict-right sizes: " << strict_bad
                      << std::endl;
            ok = ok && strict_bad == 0;
        }
    }
    return ok ? 0 : 1;
}
