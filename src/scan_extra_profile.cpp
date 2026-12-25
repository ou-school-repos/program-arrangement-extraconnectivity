// Test, size by size, the conjecture
//   Theta_{A(k+m,k)}(R) = Theta_{A(m+2,2)}(R) + (k-2) m R
// (Theta = minimum edge boundary over R vertices) for R <= limit, using the
// A(n,2) profile 2(n-1)R - g_n(R) of thm:a2-profile. Disconnected sets are
// sums of connected ones; A(n,k) is vertex transitive. lambda_h is then the
// minimum of the right side over R >= h+1, not a shift of lambda_h(A(m+2,2)).
// Build: make bin/scan_extra_profile
// Usage: bin/scan_extra_profile n k limit
//        bin/scan_extra_profile --minima maxm  (where min over R>=h+1 is not at
//        h+1)
#include <algorithm>
#include <cstddef>
#include <cstdio>
#include <cstdlib>
#include <string_view>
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

struct ProfileSearch {
    const Graph &g;
    std::size_t limit;
    std::vector<long> best;
    std::vector<int> inner;
    std::vector<char> seen;
    long deg;

    ProfileSearch(const Graph &graph, std::size_t lim, std::vector<long> b,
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
    ProfileSearch s{g,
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

// Theta_{A(n,2)}(R) for R < n(n-1).
static long plane(long n, long R) {
    const long q = R / (n - 1), t = R % (n - 1);
    const long g = q * ((n - 1) * (n - 1) + 1) + (n - 2) * q * q + t * t +
                   (2 * q - 1) * t + 2 * std::min(t, n - 1 - q);
    return 2 * (n - 1) * R - g;
}

static void minima(long maxm) {
    for (long m = 1; m <= maxm; ++m) {
        const long n = m + 2, half = n * (n - 1) / 2;
        for (long h = m + 1; h < half; ++h) {
            long at = h + 1;
            for (long R = h + 2; R <= half; ++R)
                if (plane(n, R) < plane(n, at))
                    at = R;
            if (at != h + 1) // k = 2; larger k adds (k-2)mR and favors h+1
                std::printf("m=%ld h=%ld: lambda_h(A(%ld,2))=%ld at R=%ld, "
                            "Theta(h+1)=%ld\n",
                            m, h, n, plane(n, at), at, plane(n, h + 1));
        }
    }
}

int main(int argc, char **argv) {
    if (argc == 3 && std::string_view(argv[1]) == "--minima") {
        minima(std::atol(argv[2]));
        return 0;
    }
    if (argc != 4) {
        std::fprintf(stderr, "usage: %s n k limit | --minima maxm\n", argv[0]);
        return 2;
    }
    const int n = std::atoi(argv[1]), k = std::atoi(argv[2]), m = n - k;
    if (k < 3 || m < 1) {
        std::fprintf(stderr, "need k >= 3 and n > k\n");
        return 2;
    }
    const Graph g = arrangement(n, k);
    const std::size_t half = static_cast<std::size_t>((m + 2) * (m + 1) / 2);
    const std::size_t limit =
        std::min({static_cast<std::size_t>(std::atoi(argv[3])), g.size() / 2,
                  2 * half - 1});
    const std::vector<long> conn = connected_minima(g, limit);
    std::vector<long> all(limit + 1, 0);
    int failures = 0;
    for (std::size_t R = 1; R <= limit; ++R) {
        all[R] = conn[R];
        for (std::size_t a = 1; a < R; ++a)
            all[R] = std::min(all[R], conn[a] + all[R - a]);
        const long r = static_cast<long>(R);
        const long want = plane(m + 2, r) + static_cast<long>(k - 2) * m * r;
        failures += all[R] != want;
        std::printf("A(%d,%d) R=%zu: min %ld, predicted %ld%s\n", n, k, R,
                    all[R], want, all[R] == want ? "" : "  MISMATCH");
    }
    std::printf("%d mismatches over R <= %zu\n", failures, limit);
    return failures != 0;
}
