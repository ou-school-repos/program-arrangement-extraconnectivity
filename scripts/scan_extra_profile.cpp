// Test the conjecture
//   lambda_h(A(k+m,k)) = lambda_h(A(m+2,2)) + (k-2) m (h+1)
// against exact minimum boundaries of sets whose components have >= h+1
// vertices and total size <= limit (A(n,k) is vertex transitive). The right
// side uses the proved A(n,2) profile: row-filled sets are optimal.
// Build: g++ -O3 -march=native -std=c++20 scripts/scan_extra_profile.cpp
//        -o bin/scan_extra_profile
// Usage: bin/scan_extra_profile n k limit
#include <algorithm>
#include <cstddef>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <vector>

using Graph = std::vector<std::vector<std::size_t>>;
constexpr long INF = 1L << 40;

// Vertices in lexicographic order.
static Graph arrangement(int n, int k) {
    std::vector<std::vector<int>> words{{}};
    for (int p = 0; p < k; ++p) {
        std::vector<std::vector<int>> next;
        for (const auto &w : words)
            for (int a = 0; a < n; ++a)
                if (std::find(w.begin(), w.end(), a) == w.end()) {
                    next.push_back(w);
                    next.back().push_back(a);
                }
        words.swap(next);
    }
    Graph g(words.size());
    for (std::size_t i = 0; i < words.size(); ++i)
        for (std::size_t j = 0; j < words.size(); ++j) {
            int diff = 0;
            for (std::size_t p = 0; p < words[i].size(); ++p)
                diff += words[i][p] != words[j][p];
            if (diff == 1)
                g[i].push_back(j);
        }
    return g;
}

struct Search {
    const Graph &g;
    std::size_t limit;
    std::vector<long> best;
    std::vector<int> inner;
    std::vector<char> seen;
    long deg;

    Search(const Graph &graph, std::size_t lim, std::vector<long> b,
           std::vector<int> in, std::vector<char> s, long d)
        : g(graph), limit(lim), best(std::move(b)), inner(std::move(in)),
          seen(std::move(s)), deg(d) {}

    void rec(std::vector<std::size_t> ext, std::size_t size, long bdry) {
        best[size] = std::min(best[size], bdry);
        if (size == limit)
            return;
        while (!ext.empty()) {
            const std::size_t v = ext.back();
            ext.pop_back();
            const long nb = bdry + deg - 2 * inner[v];
            if (size + 1 == limit) { // leaf: no need to extend
                best[limit] = std::min(best[limit], nb);
                continue;
            }
            std::vector<std::size_t> next = ext, added;
            for (std::size_t u : g[v])
                if (!seen[u])
                    seen[u] = 1, added.push_back(u), next.push_back(u);
            for (std::size_t u : g[v])
                ++inner[u];
            rec(std::move(next), size + 1, nb);
            for (std::size_t u : g[v])
                --inner[u];
            for (std::size_t u : added)
                seen[u] = 0;
        }
    }
};

// Minimum boundary over connected sets of each size <= limit.
static std::vector<long> connected_minima(const Graph &g, std::size_t limit) {
    Search s{g,
             limit,
             std::vector<long>(limit + 1, INF),
             std::vector<int>(g.size(), 0),
             std::vector<char>(g.size(), 0),
             static_cast<long>(g[0].size())};
    s.seen[0] = 1;
    std::vector<std::size_t> ext;
    for (std::size_t u : g[0])
        s.seen[u] = 1, ++s.inner[u], ext.push_back(u);
    s.rec(std::move(ext), 1, s.deg);
    return s.best;
}

// lambda_h(A(n,2)) from row-filled sets: rows (first letter) are filled in
// turn, each next word having the most neighbors among those already chosen.
static std::vector<long> plane(int n) {
    const Graph g = arrangement(n, 2);
    const std::size_t half = g.size() / 2;
    const std::size_t row = static_cast<std::size_t>(n) - 1;
    std::vector<long> bdry(half + 1, 0), inner(g.size(), 0);
    std::vector<char> in(g.size(), 0);
    for (std::size_t r = 1; r <= half; ++r) {
        const std::size_t first = (r - 1) / row * row;
        std::size_t pick = first;
        for (std::size_t v = first; v < first + row; ++v)
            if (!in[v] && (in[pick] || inner[v] > inner[pick]))
                pick = v;
        in[pick] = 1;
        bdry[r] =
            bdry[r - 1] + static_cast<long>(g[pick].size()) - 2 * inner[pick];
        for (std::size_t u : g[pick])
            ++inner[u];
    }
    for (std::size_t r = half; r-- > 1;)
        bdry[r] = std::min(bdry[r], bdry[r + 1]);
    return bdry; // bdry[h+1] = lambda_h
}

int main(int argc, char **argv) {
    if (argc != 4) {
        std::fprintf(stderr, "usage: %s n k limit\n", argv[0]);
        return 2;
    }
    const int n = std::atoi(argv[1]), k = std::atoi(argv[2]), m = n - k;
    if (k < 3 || m < 1) {
        std::fprintf(stderr, "need k >= 3 and n > k\n");
        return 2;
    }
    const Graph g = arrangement(n, k);
    const std::size_t limit =
        std::min(static_cast<std::size_t>(std::atoi(argv[3])), g.size() / 2);
    const std::vector<long> conn = connected_minima(g, limit);
    const std::vector<long> two = plane(m + 2);
    int failures = 0;
    for (std::size_t h = static_cast<std::size_t>(m) + 1;
         h < limit && h + 1 < two.size(); ++h) {
        std::vector<long> all(limit + 1, INF);
        all[0] = 0;
        for (std::size_t r = h + 1; r <= limit; ++r)
            for (std::size_t a = h + 1; a <= r; ++a)
                all[r] = std::min(all[r], conn[a] + all[r - a]);
        const auto it = std::min_element(
            all.begin() + static_cast<std::ptrdiff_t>(h) + 1, all.end());
        const long want = two[h + 1] + static_cast<long>(k - 2) * m *
                                           static_cast<long>(h + 1);
        failures += *it != want;
        std::printf("A(%d,%d) h=%zu sizes<=%zu: min %ld at %td, predicted %ld"
                    "%s\n",
                    n, k, h, limit, *it, it - all.begin(), want,
                    *it == want ? "" : "  MISMATCH");
        std::fflush(stdout);
    }
    return failures != 0;
}
