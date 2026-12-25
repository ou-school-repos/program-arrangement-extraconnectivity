// Is kappa^(h)(A(n,k)) = (h+1)(k-1)m + m - h already at small m = n-k?
// Enumerates every connected set of at most `limit` vertices containing vertex
// 0 (A(n,k) is vertex transitive), keeps those with internal degree >= h that
// are not cliques, and reports the smallest vertex boundary of each size.
// A value below the formula is a candidate counterexample (the far side of the
// cut is not checked); sets larger than `limit` are not covered.
// Build: make bin/scan_restricted_threshold
// Usage: bin/scan_restricted_threshold n k h limit
#include <algorithm>
#include <cstddef>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <utility>
#include <vector>

using Graph = std::vector<std::vector<std::size_t>>;

using Words = std::vector<std::vector<int>>;

static Graph arrangement(int n, int k, Words &words) {
    words = {{}};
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

struct ThresholdSearch {
    const Graph &g;
    std::size_t h, limit;
    std::vector<long> best;
    std::vector<int> inner; // neighbors inside the current set
    std::vector<char> in, seen;
    std::vector<std::size_t> set;
    std::vector<std::vector<std::size_t>> witness; // a minimizer per size
    long boundary = 0; // vertices outside the set with inner > 0

    ThresholdSearch(const Graph &graph, std::size_t min_deg, std::size_t lim,
                    std::vector<long> b, std::vector<int> nb,
                    std::vector<char> inside, std::vector<char> vis,
                    std::vector<std::vector<std::size_t>> w)
        : g(graph), h(min_deg), limit(lim), best(std::move(b)),
          inner(std::move(nb)), in(std::move(inside)), seen(std::move(vis)),
          witness(std::move(w)) {}

    void add(std::size_t v) {
        boundary -= inner[v] > 0;
        in[v] = 1;
        set.push_back(v);
        std::for_each(g[v].begin(), g[v].end(), [this](std::size_t u) {
            if (inner[u]++ == 0 && !in[u])
                ++boundary;
        });
    }
    void drop(std::size_t v) {
        for (std::size_t u : g[v])
            if (--inner[u] == 0 && !in[u])
                --boundary;
        set.pop_back();
        in[v] = 0;
        boundary += inner[v] > 0;
    }
    void record() {
        bool clique = true;
        for (std::size_t v : set) {
            const auto d = static_cast<std::size_t>(inner[v]);
            if (d < h)
                return;
            clique = clique && d + 1 == set.size();
        }
        if (!clique && boundary < best[set.size()]) {
            best[set.size()] = boundary;
            witness[set.size()] = set;
        }
    }
    void rec(std::vector<std::size_t> ext) {
        record();
        if (set.size() == limit)
            return;
        // Each further vertex raises an internal degree by at most one.
        const std::size_t room = limit - set.size();
        if (std::any_of(set.begin(), set.end(), [this, room](std::size_t v) {
                return static_cast<std::size_t>(inner[v]) + room < h;
            }))
            return;
        while (!ext.empty()) {
            const std::size_t v = ext.back();
            ext.pop_back();
            std::vector<std::size_t> next = ext, added;
            for (std::size_t u : g[v])
                if (!seen[u])
                    seen[u] = 1, added.push_back(u), next.push_back(u);
            add(v);
            rec(std::move(next));
            drop(v);
            for (std::size_t u : added)
                seen[u] = 0;
        }
    }
};

// The words of a set, its number U of occupied lines (summed over directions)
// and its cross collisions X, so that boundary = (m+1)U - kR - X.
static void describe(const Graph &g, const Words &words,
                     const std::vector<std::size_t> &set) {
    const std::size_t k = words[0].size();
    std::set<std::pair<std::size_t, std::vector<int>>> lines;
    std::map<std::size_t, std::set<std::size_t>> mult; // outside word -> dirs
    for (std::size_t v : set) {
        std::printf(" ");
        for (int a : words[v])
            std::printf("%d", a);
        for (std::size_t p = 0; p < k; ++p) {
            std::vector<int> root = words[v];
            root[p] = -1;
            lines.emplace(p, root);
        }
        for (std::size_t u : g[v])
            if (std::find(set.begin(), set.end(), u) == set.end())
                for (std::size_t p = 0; p < k; ++p)
                    if (words[u][p] != words[v][p])
                        mult[u].insert(p);
    }
    std::size_t x = 0;
    for (const auto &[u, dirs] : mult)
        x += dirs.size() - 1;
    std::printf("  U=%zu X=%zu\n", lines.size(), x);
}

int main(int argc, char **argv) {
    if (argc != 5) {
        std::fprintf(stderr, "usage: %s n k h limit\n", argv[0]);
        return 2;
    }
    const int n = std::atoi(argv[1]), k = std::atoi(argv[2]);
    const int h = std::atoi(argv[3]), m = n - k;
    Words words;
    const Graph g = arrangement(n, k, words);
    const auto limit = static_cast<std::size_t>(std::atoi(argv[4]));
    ThresholdSearch s{g,
                      static_cast<std::size_t>(h),
                      limit,
                      std::vector<long>(limit + 1, -1),
                      std::vector<int>(g.size(), 0),
                      std::vector<char>(g.size(), 0),
                      std::vector<char>(g.size(), 0),
                      std::vector<std::vector<std::size_t>>(limit + 1)};
    std::fill(s.best.begin(), s.best.end(), static_cast<long>(g.size()) + 1);
    s.seen[0] = 1;
    s.add(0);
    std::vector<std::size_t> ext;
    for (std::size_t u : g[0])
        s.seen[u] = 1, ext.push_back(u);
    s.rec(std::move(ext));
    const long formula = static_cast<long>((h + 1) * (k - 1) * m + m - h);
    int below = 0;
    for (std::size_t r = 1; r <= limit; ++r) {
        if (s.best[r] > static_cast<long>(g.size()))
            continue;
        below += s.best[r] < formula;
        std::printf("A(%d,%d) h=%d R=%zu: min boundary %ld, formula %ld%s\n", n,
                    k, h, r, s.best[r], formula,
                    s.best[r] < formula    ? "  BELOW"
                    : s.best[r] == formula ? "  tie"
                                           : "");
        if (s.best[r] <= formula)
            describe(g, words, s.witness[r]);
    }
    std::printf("A(%d,%d) h=%d R<=%zu: %d sizes below the formula\n", n, k, h,
                limit, below);
    return 0;
}
