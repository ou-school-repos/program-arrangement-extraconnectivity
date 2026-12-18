#ifndef FINITE_FAMILIES_HPP
#define FINITE_FAMILIES_HPP

// Closed-form extremal candidates in A(n,K) built on the reference model in
// finite_alphabet.hpp.  Each builder returns an actual vertex set, so the
// closed forms below can be checked against brute-force boundary counts.
//
//   partial star : centre (0..K-1) plus a[p] leaves along coordinate p, using
//                  the free symbols K..n-1 assigned cyclically.
//                    X(S)   = sum_{p<q} a_p a_q - sum_s C(c_s, 2)
//                    |dS|   = (m+1)((K-1)R + 1) - K R - X(S),  R = 1 + sum a_p
//                  and for the full star (a_p = m): |dS| = K(K-1) m (m+1) / 2.
//   coset        : freeze K-r coordinates, let the other r range over all
//                  injective words on the m+r remaining symbols.
//                    X(S) = 0,  |dS| = (K-r) m |S|,  |S| = (m+r)!/m!.

#include "finite_alphabet.hpp"

#include <algorithm>
#include <cstddef>
#include <numeric>
#include <vector>

namespace arrangement::finite {

struct StarBuild {
    VertexSet set;

    [[nodiscard]] const std::vector<int> &symbol_uses() const {
        return symbol_uses_;
    }

  private:
    std::vector<int> symbol_uses_;

    StarBuild(VertexSet set_, std::vector<int> uses)
        : set(std::move(set_)), symbol_uses_(std::move(uses)) {}

    friend StarBuild partial_star(const Graph &graph,
                                  const std::vector<int> &a);
};

struct StarFormula {
    long long size = 0;
    long long cross_collisions = 0;
    long long boundary = 0;
};

[[nodiscard]] inline StarBuild partial_star(const Graph &graph,
                                            const std::vector<int> &a) {
    const int k = graph.k();
    const int m = graph.n() - k;
    if (static_cast<int>(a.size()) != k)
        throw std::invalid_argument(
            "partial_star needs one leaf count per coordinate");
    if (std::any_of(a.begin(), a.end(), [m](const int leaves) {
            return leaves < 0 || leaves > m;
        })) {
        throw std::invalid_argument(
            "partial_star leaf count is outside [0,n-k]");
    }
    Word center(static_cast<std::size_t>(k));
    for (int i = 0; i < k; ++i)
        center[static_cast<std::size_t>(i)] = i;
    std::vector<Word> words{center};
    std::vector<int> uses(static_cast<std::size_t>(m), 0);
    int next_symbol = 0;
    for (int p = 0; p < k; ++p) {
        for (int j = 0; j < a[static_cast<std::size_t>(p)]; ++j) {
            // Balance symbol usage globally.  Restarting the cyclic assignment
            // at each coordinate can leave a symbol highly overused when the
            // leaf counts are noncontiguous.
            const int s = next_symbol++ % m;
            Word w = center;
            w[static_cast<std::size_t>(p)] = k + s;
            words.push_back(std::move(w));
            ++uses[static_cast<std::size_t>(s)];
        }
    }
    return StarBuild(graph.make_set(words), std::move(uses));
}

[[nodiscard]] inline StarFormula
star_formula(const int n, const int k, const std::vector<int> &a,
             const std::vector<int> &symbol_uses) {
    const long long m = n - k;
    long long sum_a = 0;
    long long e2 = 0;
    for (int p = 0; p < k; ++p) {
        sum_a += a[static_cast<std::size_t>(p)];
        for (int q = p + 1; q < k; ++q)
            e2 += static_cast<long long>(a[static_cast<std::size_t>(p)]) *
                  a[static_cast<std::size_t>(q)];
    }
    const long long same_symbol_pairs = std::accumulate(
        symbol_uses.begin(), symbol_uses.end(), 0LL,
        [](const long long total, const int c) {
            return total + static_cast<long long>(c) * (c - 1) / 2;
        });
    StarFormula f;
    f.size = 1 + sum_a;
    f.cross_collisions = e2 - same_symbol_pairs;
    f.boundary =
        (m + 1) * ((k - 1) * f.size + 1) - k * f.size - f.cross_collisions;
    return f;
}

[[nodiscard]] inline StarFormula star_formula(const int n, const int k,
                                              const std::vector<int> &a,
                                              const StarBuild &built) {
    return star_formula(n, k, a, built.symbol_uses());
}

[[nodiscard]] inline VertexSet coset_family(const Graph &graph, const int r) {
    const int n = graph.n();
    const int k = graph.k();
    const int m = n - k;
    std::vector<int> pool;
    for (int s = k - r; s < n; ++s)
        pool.push_back(s);
    pool.resize(static_cast<std::size_t>(m + r));
    Word prefix(static_cast<std::size_t>(k - r));
    for (int i = 0; i < k - r; ++i)
        prefix[static_cast<std::size_t>(i)] = i;
    std::vector<Word> level{prefix};
    for (int depth = 0; depth < r; ++depth) {
        std::vector<Word> next;
        for (const Word &w : level)
            for (const int s : pool)
                if (std::find(w.begin(), w.end(), s) == w.end()) {
                    Word v = w;
                    v.push_back(s);
                    next.push_back(std::move(v));
                }
        level = std::move(next);
    }
    return graph.make_set(level);
}

} // namespace arrangement::finite

#endif
