#include "finite_alphabet.hpp"
#include "finite_candidates.hpp"
#include "finite_families.hpp"
#include "finite_provenance.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using arrangement::finite::coset_family;
using arrangement::finite::Graph;
using arrangement::finite::partial_star;
using arrangement::finite::star_formula;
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
            const auto f = star_formula(nk[0], k, a, built);
            const auto metrics = graph.metrics(built.set);
            require(static_cast<long long>(metrics.size) == f.size,
                    "partial star size");
            require(static_cast<long long>(metrics.cross_collisions) ==
                        f.cross_collisions,
                    "partial star collision count X");
            require(static_cast<long long>(metrics.external_boundary) ==
                        f.boundary,
                    "partial star boundary formula");
            bool full = true;
            for (const int v : a)
                full = full && v == m;
            if (full)
                require(f.boundary == static_cast<long long>(k) * (k - 1) * m *
                                          (m + 1) / 2,
                        "full star closed form");
        }
    }

    // A noncontiguous leaf vector used to restart the symbol cycle at each
    // coordinate and overuse one outside symbol.  The balanced assignment is
    // part of the minimizing partial-star construction.
    const Graph balance_graph(5, 3);
    const auto balanced = partial_star(balance_graph, {1, 0, 1});
    const auto uses = balanced.symbol_uses();
    require(uses.size() == 2 && uses[0] == 1 && uses[1] == 1,
            "partial-star symbols are balanced across coordinates");
}

void test_hamming_embedding_when_n_lt_2k() {
    const Graph graph(5, 3);
    const VertexSet ball = hamming_ball(graph, 4);
    require(graph.metrics(ball).external_boundary == 12,
            "A(5,3) embedded Q2 has boundary 12");
}

// Coset family: freeze K-r coordinates, let the other r range over all
// injective words on the m+r symbols not used by the frozen part.  X = 0 and
// |dS| = (K-r) m (m+r)!/m!, the number of vertices times (K-r) m.
void test_coset_formula() {
    const int cases[][3] = {{6, 3, 1}, {6, 3, 2}, {7, 4, 2}, {8, 4, 2}};
    for (const auto *const c : cases) {
        const int k = c[1];
        const int r = c[2];
        const int m = c[0] - k;
        const Graph graph(c[0], k);
        const auto set = coset_family(graph, r);
        const auto metrics = graph.metrics(set);
        require(metrics.cross_collisions == 0, "coset has no collisions");
        require(metrics.external_boundary ==
                    static_cast<std::size_t>((k - r) * m) * set.size(),
                "coset boundary formula");
    }
}
} // namespace

// Candidate envelope on A(5,3), R = 5.  The exact minimum boundary is 14 (an
// exhaustive scan over all 5-subsets, `arr regime 5 3 5`); the witness is a Q2
// plus one pendant vertex that reuses a symbol across pools, so only the Extend
// family reaches it.  Every other family stops at 15.
void test_candidate_envelope_a53_r5() {
    const Graph graph(5, 3);
    constexpr int kInf = 1 << 30;
    int best_r4 = kInf;
    std::array<int, 3> best{kInf, kInf, kInf};
    std::array<const char *, 3> best_family{"?", "?", "?"};
    arrangement::finite::enumerate_candidates(
        graph, 5,
        [&](const arrangement::finite::Family family,
            const std::vector<Word> &words) {
            const int boundary = static_cast<int>(
                graph.external_neighbors(graph.make_set(words)).size());
            if (words.size() == 4)
                best_r4 = std::min(best_r4, boundary);
            if (words.size() != 5)
                return;
            // 0: disjoint-pool families, 1: Extend, 2: Folded.
            const std::size_t index =
                family == arrangement::finite::Family::Extend ? 1
                : (family == arrangement::finite::Family::Folded ||
                   family == arrangement::finite::Family::FoldedCube)
                    ? 2
                    : 0;
            if (boundary < best[index]) {
                best[index] = boundary;
                best_family[index] = arrangement::finite::family_name(family);
            }
        });
    require(best_r4 == 12, "A(5,3) R=4 candidate minimum is 12");
    require(best[0] == 15, "A(5,3) R=5 non-extension families give 15");
    require(best[1] == 14, "A(5,3) R=5 extension family reaches exact 14");
    require(best[2] == 14, "A(5,3) R=5 folded 2x2x2 box prefix reaches 14");
    require(std::string(best_family[0]) != "?" &&
                std::string(best_family[1]) != "?" &&
                std::string(best_family[2]) != "?",
            "candidate families are named");
}

// A(6,3), R = 10: the known non-star witness (a 3-cube plus two vertices,
// boundary 30, docs/small-exact-profile-results.md).  One extra vertex on a box
// prefix is not enough: the best one-vertex candidate is 34, and only the
// two-vertex extension reaches 30.
void test_candidate_envelope_a63_r10_needs_two_extras() {
    const Graph graph(6, 3);
    constexpr int kInf = 1 << 30;
    std::array<int, 3> best{kInf, kInf, kInf};
    arrangement::finite::enumerate_candidates(
        graph, 10,
        [&](const arrangement::finite::Family family,
            const std::vector<Word> &words) {
            if (words.size() != 10)
                return;
            const int boundary = static_cast<int>(
                graph.external_neighbors(graph.make_set(words)).size());
            // 0: one-vertex families, 1: Extend2, 2: Folded.
            const std::size_t index =
                family == arrangement::finite::Family::Extend2 ? 1
                : (family == arrangement::finite::Family::Folded ||
                   family == arrangement::finite::Family::FoldedCube)
                    ? 2
                    : 0;
            best[index] = std::min(best[index], boundary);
        },
        2);
    require(best[0] == 34, "A(6,3) R=10 one-vertex candidates give 34");
    require(best[1] == 30, "A(6,3) R=10 two-vertex extension reaches 30");
    require(best[2] == 30, "A(6,3) R=10 folded box prefix also reaches 30");
}

// Canonical cube-order folded boxes reproduce, with one generator, every
// witness that needed extension vertices: A(5,3) R=5 and R=7 (the docs' 17),
// A(7,3) R=14 and A(7,4) R=10.  The values are upper bounds from explicit sets.
int folded_cube_min(const int n, const int k, const int target) {
    const Graph graph(n, k);
    std::array<int, 1> best{1 << 30};
    arrangement::finite::enumerate_folded_cube_candidates(
        graph, target,
        [&](const arrangement::finite::Family family,
            const std::vector<Word> &words) {
            if (family != arrangement::finite::Family::FoldedCube ||
                static_cast<int>(words.size()) != target)
                return;
            best[0] = std::min(
                best[0],
                static_cast<int>(
                    graph.external_neighbors(graph.make_set(words)).size()));
        });
    return best[0];
}

void test_folded_cube_witnesses() {
    require(folded_cube_min(5, 3, 5) == 14, "A(5,3) R=5 folded cube is 14");
    require(folded_cube_min(5, 3, 7) == 17,
            "A(5,3) R=7 folded cube is 17, below the full star 18");
    require(folded_cube_min(6, 3, 10) == 30, "A(6,3) R=10 folded cube is 30");
    require(folded_cube_min(7, 3, 14) == 51, "A(7,3) R=14 folded cube is 51");
    require(folded_cube_min(7, 4, 10) == 58, "A(7,4) R=10 folded cube is 58");
    // k = 4: the coset A(3,2) inside A(5,4) is a folded box with two size-3
    // pools, so these need the raised per-pool and total extra-symbol budget.
    require(folded_cube_min(5, 4, 5) == 11, "A(5,4) R=5 folded cube is 11");
    require(folded_cube_min(5, 4, 6) == 12, "A(5,4) R=6 folded cube is 12");
}

// A(5,4), R = 5: the exact minimum is 11 (`arr regime 5 4 5`), a 5-vertex path
// inside a coset (a copy of A(3,2) = C6).  Whole cosets cannot reach it; BFS
// prefixes of the coset do.
void test_coset_prefix_a54_r5() {
    const Graph graph(5, 4);
    std::array<int, 1> best{1 << 30};
    arrangement::finite::enumerate_coset_prefix_candidates(
        graph, 5,
        [&](const arrangement::finite::Family, const std::vector<Word> &words) {
            if (words.size() != 5)
                return;
            best[0] = std::min(
                best[0],
                static_cast<int>(
                    graph.external_neighbors(graph.make_set(words)).size()));
        });
    require(best[0] == 11, "A(5,4) R=5 coset prefix reaches exact 11");
}

// Complement closure.  A(4,3) is the 24-vertex star graph (m = 1).  Its exact
// profile is non-monotone: R=10 has boundary 7 although every disjoint-pool,
// folded, star, hybrid and coset candidate gives 8.  The R=7 optimum
// (boundary 7) has closure of size 24 - 7 - 7 = 10 with boundary <= 7.
void test_complement_closure_a43() {
    const Graph graph(4, 3);
    const auto vertex_set = graph.vertices();
    const std::vector<Word> vertices(vertex_set.begin(), vertex_set.end());
    std::array<int, 2> best{1 << 30,
                            0}; // best closure boundary at size 10; violations
    arrangement::finite::enumerate_candidates(
        graph, 9,
        [&](const arrangement::finite::Family, const std::vector<Word> &words) {
            const int boundary = static_cast<int>(
                graph.external_neighbors(graph.make_set(words)).size());
            const auto closure =
                arrangement::finite::complement_closure(graph, vertices, words);
            if (closure.empty())
                return;
            const int closure_boundary = static_cast<int>(
                graph.external_neighbors(graph.make_set(closure)).size());
            if (closure_boundary > boundary)
                best[1] += 1;
            if (closure.size() == 10)
                best[0] = std::min(best[0], closure_boundary);
        });
    require(best[1] == 0, "|N(closure)| <= |N(T)| for every candidate T");
    require(best[0] == 7, "A(4,3) R=10 complement closure reaches exact 7");
}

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
    test_hamming_embedding_when_n_lt_2k();
    test_coset_formula();
    test_candidate_envelope_a53_r5();
    test_candidate_envelope_a63_r10_needs_two_extras();
    test_folded_cube_witnesses();
    test_coset_prefix_a54_r5();
    test_complement_closure_a43();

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
