#include "finite_alphabet.hpp"
#include "finite_provenance.hpp"

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using arrangement::finite::Graph;
using arrangement::finite::VertexSet;
using arrangement::finite::Word;

namespace {
void require(const bool condition, const std::string &message) {
    if (!condition)
        throw std::runtime_error(message);
}

std::size_t boundary_size(const Graph &graph, const VertexSet &set) {
    return graph.external_neighbors(set).size();
}

VertexSet full_star(const Graph &graph) {
    std::vector<Word> words;
    Word center(static_cast<std::size_t>(graph.k()));
    for (int i = 0; i < graph.k(); ++i)
        center[static_cast<std::size_t>(i)] = i;
    words.push_back(center);
    for (int position = 0; position < graph.k(); ++position) {
        for (int symbol = graph.k(); symbol < graph.n(); ++symbol) {
            Word word = center;
            word[static_cast<std::size_t>(position)] = symbol;
            words.push_back(std::move(word));
        }
    }
    return graph.make_set(words);
}

VertexSet hamming_ball(const Graph &graph, const int volume) {
    const int k = graph.k();
    const int n = graph.n();
    const int d = std::min(k, n - k);
    std::vector<Word> words;
    for (int label = 0; label < volume; ++label) {
        Word word;
        word.reserve(static_cast<std::size_t>(k));
        for (int position = 0; position < k; ++position) {
            if (position < d && ((label >> position) & 1) != 0)
                word.push_back(k + position);
            else
                word.push_back(position);
        }
        words.push_back(std::move(word));
    }
    return graph.make_set(words);
}

void test_known_witness_and_provenance() {
    const Graph graph(10, 5);
    const VertexSet star = full_star(graph);
    const auto star_metrics = graph.metrics(star);
    require(star_metrics.size == 26, "A(10,5) star size");
    require(star_metrics.defect == 25, "A(10,5) star defect");
    require(star_metrics.cross_collisions == 200, "A(10,5) star X");
    require(star_metrics.external_boundary == 300, "A(10,5) star boundary");
    for (const auto &check : graph.core_checks(star))
        require(check.holds, check.identity + ": " + check.detail);
    for (const auto &check : graph.collision_checks(star))
        require(check.holds, check.identity + ": " + check.detail);

    const VertexSet ball = hamming_ball(graph, 26);
    require(graph.metrics(ball).external_boundary == 298,
            "A(10,5) R=26 Hamming ball boundary is 298");
    for (const auto &check : graph.core_checks(ball))
        require(check.holds, check.identity + ": " + check.detail);

    using arrangement::provenance::Certified;
    const auto proved = Certified<int>::lean_proved(
        298, "Arrangement.kappa25_A105_ge_298_of_window_26_29");
    require(proved.require_lean_proved("test") == 298,
            "LeanProved provenance passes");
    const auto computed = Certified<int>::computed(298, "C++ finite scan");
    bool threw = false;
    try {
        (void)computed.require_lean_proved("certified_bound");
    } catch (const std::logic_error &) {
        threw = true;
    }
    require(threw, "Computed provenance is rejected by certified consumer");
    require(!arrangement::finite::spec_bindings().empty(),
            "spec bindings are present");

    const Graph small(3, 2);
    const auto pair = small.make_set({Word{1, 0}, Word{0, 1}});
    const auto repaired = small.push_repair_b_to_a(pair, 0, 1);
    require(repaired.has_value() && repaired->size() == 2,
            "push repair preserves a transposed pair");
}

// Partial star: centre (0..K-1) plus a[p] leaves along coordinate p, using the
// free symbols K..n-1 assigned cyclically.  Returns the set and the number of
// coordinates c[s] that use each free symbol s.
struct StarBuild {
    VertexSet set;
    std::vector<int> symbol_uses;
};

StarBuild partial_star(const Graph &graph, const std::vector<int> &a) {
    const int k = graph.k();
    const int m = graph.n() - k;
    Word center(static_cast<std::size_t>(k));
    for (int i = 0; i < k; ++i)
        center[static_cast<std::size_t>(i)] = i;
    std::vector<Word> words{center};
    std::vector<int> uses(static_cast<std::size_t>(m), 0);
    for (int p = 0; p < k; ++p) {
        for (int j = 0; j < a[static_cast<std::size_t>(p)]; ++j) {
            const int s = (p + j) % m;
            Word w = center;
            w[static_cast<std::size_t>(p)] = k + s;
            words.push_back(std::move(w));
            ++uses[static_cast<std::size_t>(s)];
        }
    }
    return {graph.make_set(words), uses};
}

// Star boundary formula, checked by brute force on small graphs:
//   X = sum_{p<q} a_p a_q - sum_s C(c_s, 2)
//   |dS| = (m+1)((K-1)R + 1) - K R - X,   R = 1 + sum a_p
// and, for the full star (a_p = m), |dS| = K(K-1) m (m+1) / 2.
void test_partial_star_formula() {
    const int cases[][2] = {{5, 3}, {6, 3}, {7, 3}, {7, 4}, {8, 4}, {8, 5}};
    for (const auto &nk : cases) {
        const Graph graph(nk[0], nk[1]);
        const int k = nk[1];
        const int m = nk[0] - nk[1];
        std::vector<std::vector<int>> shapes{
            std::vector<int>(static_cast<std::size_t>(k), m)};
        for (int shift = 0; shift <= m; ++shift) {
            std::vector<int> a(static_cast<std::size_t>(k));
            for (int p = 0; p < k; ++p)
                a[static_cast<std::size_t>(p)] = (p * 2 + shift) % (m + 1);
            shapes.push_back(a);
        }
        for (const auto &a : shapes) {
            const auto built = partial_star(graph, a);
            long long sum_a = 0;
            long long e2 = 0;
            for (int p = 0; p < k; ++p) {
                sum_a += a[static_cast<std::size_t>(p)];
                for (int q = p + 1; q < k; ++q)
                    e2 +=
                        static_cast<long long>(a[static_cast<std::size_t>(p)]) *
                        a[static_cast<std::size_t>(q)];
            }
            long long same_symbol_pairs = 0;
            for (const int c : built.symbol_uses)
                same_symbol_pairs += static_cast<long long>(c) * (c - 1) / 2;
            const long long x = e2 - same_symbol_pairs;
            const long long r = 1 + sum_a;
            const long long formula = (m + 1) * ((k - 1) * r + 1) - k * r - x;
            const auto metrics = graph.metrics(built.set);
            require(static_cast<long long>(metrics.size) == r,
                    "partial star size");
            require(static_cast<long long>(metrics.cross_collisions) == x,
                    "partial star collision count X");
            require(static_cast<long long>(metrics.external_boundary) ==
                        formula,
                    "partial star boundary formula");
            bool full = true;
            for (const int v : a)
                full = full && v == m;
            if (full)
                require(formula == static_cast<long long>(k) * (k - 1) * m *
                                       (m + 1) / 2,
                        "full star closed form");
        }
    }
}

// Coset family: freeze K-r coordinates, let the other r range over all
// injective words on the m+r symbols not used by the frozen part.  X = 0 and
// |dS| = (K-r) m (m+r)!/m!, the number of vertices times (K-r) m.
void test_coset_formula() {
    const int cases[][3] = {{6, 3, 1}, {6, 3, 2}, {7, 4, 2}, {8, 4, 2}};
    for (const auto &c : cases) {
        const int n = c[0];
        const int k = c[1];
        const int r = c[2];
        const int m = n - k;
        const Graph graph(n, k);
        std::vector<int> pool;
        for (int s = k - r; s < n; ++s)
            pool.push_back(s);
        pool.resize(static_cast<std::size_t>(m + r));
        std::vector<Word> words;
        Word prefix(static_cast<std::size_t>(k - r));
        for (int i = 0; i < k - r; ++i)
            prefix[static_cast<std::size_t>(i)] = i;
        // Enumerate injective r-words on the pool.
        std::vector<Word> stack{prefix};
        std::vector<Word> next;
        for (int depth = 0; depth < r; ++depth) {
            next.clear();
            for (const auto &w : stack)
                for (const int s : pool)
                    if (std::find(w.begin(), w.end(), s) == w.end()) {
                        Word v = w;
                        v.push_back(s);
                        next.push_back(std::move(v));
                    }
            stack = next;
        }
        words = stack;
        const auto set = graph.make_set(words);
        const auto metrics = graph.metrics(set);
        require(metrics.cross_collisions == 0, "coset has no collisions");
        require(metrics.external_boundary ==
                    static_cast<std::size_t>((k - r) * m) * words.size(),
                "coset boundary formula");
    }
}
} // namespace

int run_checks() {
    // Exhaust all 2^6 subsets of A(3,2), checking the C++ reference model
    // against the Lean-named identities listed by core_checks/slice_checks.
    const Graph graph(3, 2);
    const auto vertex_set = graph.vertices();
    const std::vector<Word> vertices(vertex_set.begin(), vertex_set.end());
    require(vertices.size() == 6, "A(3,2) should have 6 vertices");

    std::size_t checked_sets = 0;
    std::size_t shift_applications = 0;
    std::size_t shift_boundary_increases = 0;
    for (std::uint64_t mask = 0; mask < (std::uint64_t{1} << vertices.size());
         ++mask) {
        std::vector<Word> words;
        for (std::size_t i = 0; i < vertices.size(); ++i)
            if ((mask & (std::uint64_t{1} << i)) != 0)
                words.push_back(vertices[i]);
        const auto set = graph.make_set(words);
        ++checked_sets;

        for (const auto &check : graph.core_checks(set))
            require(check.holds, check.identity + ": " + check.detail);
        if (!set.empty()) {
            for (const auto &check : graph.slice_checks(set))
                require(check.holds, check.identity + ": " + check.detail);
            for (const auto &check : graph.collision_checks(set))
                require(check.holds, check.identity + ": " + check.detail);
        }

        // The shift experiment is more expensive because every candidate
        // requires a fresh boundary computation. Exhaust all subsets through
        // size three; the identity checks above still cover all 2^6 subsets.
        if (set.size() > 3)
            continue;
        for (int a = 0; a < graph.n(); ++a) {
            for (int b = a + 1; b < graph.n(); ++b) {
                const auto transposed =
                    graph.apply_symbol_transposition(set, a, b);
                const auto before = graph.metrics(set);
                const auto after = graph.metrics(transposed);
                require(
                    before.size == after.size &&
                        before.defect == after.defect &&
                        before.external_boundary == after.external_boundary &&
                        before.cross_collisions == after.cross_collisions,
                    "global symbol transposition must preserve graph metrics");

                const auto shifted = graph.guarded_b_to_a(set, a, b);
                if (shifted) {
                    ++shift_applications;
                    require(shifted->size() == set.size(),
                            "guarded shift must preserve cardinality");
                    if (boundary_size(graph, *shifted) >
                        boundary_size(graph, set))
                        ++shift_boundary_increases;
                }
            }
        }
    }

    test_known_witness_and_provenance();
    test_partial_star_formula();
    test_coset_formula();

    // The experiment intentionally does not assert shift monotonicity. Its
    // counterexample count is evidence about the conjecture, not a theorem.
    std::cout << "A(3,2) exhaustive subsets: " << checked_sets << '\n'
              << "valid guarded shifts: " << shift_applications << '\n'
              << "boundary-increasing guarded shifts: "
              << shift_boundary_increases << '\n';
    return 0;
}

int main() {
    try {
        return run_checks();
    } catch (const std::exception &error) {
        std::cerr << "test_finite_alphabet failed: " << error.what() << '\n';
        return 1;
    }
}
