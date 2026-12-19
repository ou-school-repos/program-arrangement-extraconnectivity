#include "finite_alphabet.hpp"
#include "finite_candidates.hpp"
#include "finite_edge.hpp"
#include "finite_families.hpp"
#include "finite_provenance.hpp"
#include "finite_slice_bound.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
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

long double binomial(const int n, const int r) {
    long double value = 1;
    for (int i = 1; i <= r; ++i)
        value = value * static_cast<long double>(n - i + 1) /
                static_cast<long double>(i);
    return value;
}

long double harper_h(const int k, const long double volume) {
    long double best = 1;
    for (int r = 0; r <= k - 2; ++r) {
        long double lo = 0;
        long double hi = 1;
        for (int it = 0; it < 100; ++it) {
            const long double t = (lo + hi) / 2;
            long double v = 0;
            for (int i = 0; i <= r; ++i)
                v += binomial(k, i) * std::pow(t, k - i) * std::pow(1 - t, i);
            if (v < volume)
                lo = t;
            else
                hi = t;
        }
        const long double t = (lo + hi) / 2;
        const long double boundary = binomial(k, r + 1) *
                                     std::pow(t, k - r - 1) *
                                     std::pow(1 - t, r + 1);
        best = std::min(best, boundary);
    }
    return best;
}

void check_harper_transfer(const int n, const int k,
                           const std::vector<int> &exact_profile) {
    const long double ambient = std::pow(static_cast<long double>(n), k);
    long double falling_k_minus_1 = 1;
    for (int i = 0; i < k - 1; ++i)
        falling_k_minus_1 *= static_cast<long double>(n - i);
    long double falling_k =
        falling_k_minus_1 * static_cast<long double>(n - k + 1);
    const long double noninjective_words = ambient - falling_k;
    for (std::size_t i = 0; i < exact_profile.size(); ++i) {
        const long double r = static_cast<long double>(i + 1);
        const long double correction =
            std::min(static_cast<long double>(k * (k - 1)) * r,
                     binomial(k, 2) * falling_k_minus_1);
        const long double lower =
            ambient * harper_h(k, r / ambient) - correction;
        require(static_cast<long double>(exact_profile[i]) + 1e-9L >= lower,
                "Harper transfer lower bound is below exact A(" +
                    std::to_string(n) + "," + std::to_string(k) +
                    ") profile at R=" + std::to_string(i + 1));
    }
    require(noninjective_words >= 0,
            "ambient injectivity correction must be nonnegative");
}

void test_harper_transfer_sanity() {
    // Exact profiles from exhaustive arr regime scans. This is a numerical
    // sanity check of Harper's real-valued lower bound and the injectivity
    // correction, not a proof of the transfer theorem.
    check_harper_transfer(4, 3, {3, 4, 5, 6, 6, 6, 7, 8, 8, 7, 7, 6});
    check_harper_transfer(5, 3, {6, 9, 11, 12, 14, 15, 17});
}

void test_harper_ball_candidate() {
    const Graph graph(5, 3);
    bool found_pool_box = false;
    arrangement::finite::enumerate_candidates(
        graph, 6,
        [&](const arrangement::finite::Family family,
            const std::vector<Word> &words) {
            if (family != arrangement::finite::Family::HarperBall ||
                words.size() != 6)
                return;
            const auto metrics = graph.metrics(graph.make_set(words));
            if (metrics.external_boundary == 36)
                found_pool_box = true;
        });
    require(found_pool_box,
            "Harper-ball candidates include the 3-symbol injective box "
            "in A(5,3)");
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

VertexSet punctured_star(const Graph &graph) {
    std::vector<Word> words;
    Word center(static_cast<std::size_t>(graph.k()));
    for (int i = 0; i < graph.k(); ++i)
        center[static_cast<std::size_t>(i)] = i;
    for (int position = 0; position < graph.k(); ++position) {
        for (int symbol = graph.k(); symbol < graph.n(); ++symbol) {
            Word word = center;
            word[static_cast<std::size_t>(position)] = symbol;
            words.push_back(std::move(word));
        }
    }
    return graph.make_set(words);
}

VertexSet hamming_ball(const Graph &graph, int volume);

// N[v0] minus one leaf: the connected partial star of volume k*m.
VertexSet leaf_deleted_star(const Graph &graph) {
    std::vector<Word> words;
    Word center(static_cast<std::size_t>(graph.k()));
    for (int i = 0; i < graph.k(); ++i)
        center[static_cast<std::size_t>(i)] = i;
    words.push_back(center);
    for (int position = 0; position < graph.k(); ++position) {
        for (int symbol = graph.k(); symbol < graph.n(); ++symbol) {
            if (position == graph.k() - 1 && symbol == graph.n() - 1)
                continue; // the deleted leaf
            Word word = center;
            word[static_cast<std::size_t>(position)] = symbol;
            words.push_back(std::move(word));
        }
    }
    return graph.make_set(words);
}

void test_leaf_deleted_star() {
    // |N| = C(k,2) m (m+1) + 2 - k at volume R = k m.
    for (const auto &[n, k, expected] :
         {std::tuple<int, int, int>{10, 5, 297}, {11, 6, 446}, {12, 6, 626}}) {
        const Graph graph(n, k);
        const auto set = leaf_deleted_star(graph);
        const auto metrics = graph.metrics(set);
        const int m = n - k;
        require(metrics.size == static_cast<std::size_t>(k * m) &&
                    static_cast<int>(metrics.external_boundary) == expected &&
                    expected == k * (k - 1) / 2 * m * (m + 1) + 2 - k,
                "leaf-deleted star boundary C(k,2)m(m+1)+2-k at A(" +
                    std::to_string(n) + "," + std::to_string(k) + ")");
    }
}

void test_punctured_star_collision_examples() {
    {
        const Graph graph(7, 4);
        const auto star = punctured_star(graph);
        const auto metrics = graph.metrics(star);
        require(metrics.size == 12 && metrics.defect == 8 &&
                    metrics.cross_collisions == 39,
                "A(7,4) punctured star has R=12, D=8, X=39");
        require(20 - metrics.defect == 12,
                "A(7,4) punctured star has Delta=12");
        // The closing corner of every punctured-star square is the deleted
        // center, so no collision can be square_connected.
        const auto report = graph.collision_report(star);
        require(report.square_connected_collisions == 0 &&
                    report.open_square_collisions == 39,
                "A(7,4) punctured star: square_connected=0, open_square=39");
    }
    {
        const Graph graph(10, 5);
        const auto star = punctured_star(graph);
        const auto metrics = graph.metrics(star);
        require(metrics.size == 25 && metrics.defect == 20 &&
                    metrics.cross_collisions == 204 &&
                    metrics.external_boundary == 301,
                "A(10,5) punctured star has R=25, D=20, X=204, boundary=301");
        // E(25)=54, hence Delta=34 and X-m Delta=34 for m=5.
        require(metrics.cross_collisions - 5 * (54 - metrics.defect) == 34,
                "A(10,5) punctured star has Delta=34 and X-m Delta=34");
        const auto report = graph.collision_report(star);
        require(report.square_connected_collisions == 0 &&
                    report.open_square_collisions == 204,
                "A(10,5) punctured star: square_connected=0, open_square=204");
    }
    {
        const Graph graph(11, 6);
        const auto star = punctured_star(graph);
        const auto metrics = graph.metrics(star);
        // k=6, m=5: Delta=E(30)-D=71-24=47, X-(m+1)Delta=305-282=23.
        require(metrics.size == 30 && metrics.defect == 24 &&
                    metrics.cross_collisions == 305 &&
                    metrics.external_boundary == 451,
                "A(11,6) punctured star has R=30, D=24, X=305, boundary=451");
        require(graph.metrics(hamming_ball(graph, 30)).external_boundary ==
                        468 &&
                    metrics.external_boundary < 468,
                "A(11,6) R=30: punctured star (451) beats Hamming ball (468)");
        const auto report = graph.collision_report(star);
        require(report.square_connected_collisions == 0 &&
                    report.open_square_collisions == 305,
                "A(11,6) punctured star: square_connected=0, open_square=305");
    }
    {
        // The crossover is not specific to n<2k: A(12,6), R=36 also has it.
        const Graph graph(12, 6);
        const auto star = punctured_star(graph);
        const auto metrics = graph.metrics(star);
        require(metrics.size == 36 && metrics.defect == 30 &&
                    metrics.cross_collisions == 455 &&
                    metrics.external_boundary == 631,
                "A(12,6) punctured star has R=36, D=30, X=455, boundary=631");
        require(graph.metrics(hamming_ball(graph, 36)).external_boundary == 668,
                "A(12,6) R=36: Hamming ball has boundary 668 > star 631");
        const auto report = graph.collision_report(star);
        require(report.square_connected_collisions == 0 &&
                    report.open_square_collisions == 455,
                "A(12,6) punctured star: square_connected=0, open_square=455");
    }
}

void test_even_permutation_set_a43() {
    const Graph graph(4, 3);
    std::vector<int> permutation{0, 1, 2, 3};
    std::vector<Word> even_words;
    do {
        int inversions = 0;
        for (std::size_t i = 0; i < permutation.size(); ++i) {
            const int lhs = permutation[i];
            inversions = std::accumulate(permutation.begin() +
                                             static_cast<std::ptrdiff_t>(i + 1),
                                         permutation.end(), inversions,
                                         [lhs](const int sum, const int rhs) {
                                             return sum + (lhs > rhs ? 1 : 0);
                                         });
        }
        if (inversions % 2 == 0)
            even_words.emplace_back(permutation.begin(),
                                    permutation.begin() + 3);
    } while (std::next_permutation(permutation.begin(), permutation.end()));
    const auto metrics = graph.metrics(graph.make_set(even_words));
    require(metrics.size == 12 && metrics.defect == 0 &&
                metrics.cross_collisions == 24 &&
                metrics.external_boundary == 12,
            "A(4,3) even-permutation class has R=12, D=0 (Delta=E(12)=20), "
            "X=24, boundary=12");
}

void test_single_fiber_collision_formula() {
    // In A(m+2,2), place a matching between two R-symbol pools whose union
    // has size m+2. Each exterior fiber point then has the predicted collision
    // multiplicity R(R-1)-|A cap B|.
    for (const int m : {1, 2, 3, 4}) {
        const int n = m + 2;
        const Graph graph(n, 2);
        for (int r = 2; r <= m + 2; ++r) {
            const int overlap = std::max(0, 2 * r - m - 2);
            std::vector<int> left(static_cast<std::size_t>(r));
            std::vector<int> right(static_cast<std::size_t>(r));
            // A and B share exactly `overlap` symbols. Keep a derangement
            // matching, so every selected word is injective.
            for (int i = 0; i < r; ++i)
                left[static_cast<std::size_t>(i)] = i;
            int next = r;
            for (int i = 0; i < r; ++i) {
                if (i < overlap)
                    right[static_cast<std::size_t>(i)] = i;
                else
                    right[static_cast<std::size_t>(i)] = next++;
            }
            std::vector<int> permutation(static_cast<std::size_t>(r));
            for (int i = 0; i < r; ++i)
                permutation[static_cast<std::size_t>(i)] = i;
            std::vector<Word> words;
            bool found_matching = false;
            do {
                bool valid = true;
                for (int i = 0; i < r; ++i)
                    valid = valid &&
                            left[static_cast<std::size_t>(i)] !=
                                right[static_cast<std::size_t>(
                                    permutation[static_cast<std::size_t>(i)])];
                if (valid) {
                    for (int i = 0; i < r; ++i)
                        words.push_back(
                            {left[static_cast<std::size_t>(i)],
                             right[static_cast<std::size_t>(
                                 permutation[static_cast<std::size_t>(i)])]});
                    found_matching = true;
                    break;
                }
            } while (
                std::next_permutation(permutation.begin(), permutation.end()));
            require(found_matching, "single-fiber derangement exists");
            const auto fiber = graph.make_set(words);
            const auto metrics = graph.metrics(fiber);
            const int predicted = r * (r - 1) - overlap;
            require(
                metrics.cross_collisions == static_cast<std::size_t>(predicted),
                "single-fiber collision formula for m=" + std::to_string(m) +
                    ", R=" + std::to_string(r));
            // The fiber's closing corner is never selected: every collision is
            // an open square (square_connected = 0, open_square = X).
            const auto report = graph.collision_report(fiber);
            require(report.square_connected_collisions == 0 &&
                        report.open_square_collisions ==
                            static_cast<std::size_t>(predicted),
                    "single-fiber square_connected=0, open_square=X for m=" +
                        std::to_string(m) + ", R=" + std::to_string(r));
        }
    }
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

// Candidate envelope on A(5,3), R = 5. The folded-box prefix reaches the
// exact minimum 14; the other candidate families have minimum 15.
void test_candidate_envelope_a53_r5() {
    const Graph graph(5, 3);
    constexpr int kInf = 1 << 30;
    int best_r4 = kInf;
    std::array<int, 2> best{kInf, kInf};
    std::array<const char *, 2> best_family{"?", "?"};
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
            // 0: the other families, 1: folded boxes.
            const std::size_t index =
                family == arrangement::finite::Family::Folded ||
                        family == arrangement::finite::Family::FoldedCube
                    ? 1
                    : 0;
            if (boundary < best[index]) {
                best[index] = boundary;
                best_family[index] = arrangement::finite::family_name(family);
            }
        });
    require(best_r4 == 12, "A(5,3) R=4 candidate minimum is 12");
    require(best[0] == 15, "A(5,3) R=5 other families give 15");
    require(best[1] == 14, "A(5,3) R=5 folded box prefix reaches exact 14");
    require(std::string(best_family[0]) != "?" &&
                std::string(best_family[1]) != "?",
            "candidate families are named");
}

// A(6,3), R = 10: the folded-box prefix reaches the known boundary 30,
// replacing the former two-vertex extension candidate.
void test_candidate_envelope_a63_r10_folded_box() {
    const Graph graph(6, 3);
    constexpr int kInf = 1 << 30;
    int best = kInf;
    arrangement::finite::enumerate_candidates(
        graph, 10,
        [&](const arrangement::finite::Family family,
            const std::vector<Word> &words) {
            if (family != arrangement::finite::Family::FoldedCube ||
                words.size() != 10)
                return;
            best = std::min(
                best,
                static_cast<int>(
                    graph.external_neighbors(graph.make_set(words)).size()));
        });
    require(best == 30, "A(6,3) R=10 folded box reaches boundary 30");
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

// A(6,4), R=5: the balanced 4-leaf star (Delta=1, X=4) ties the Delta=0 folded
// box on slack X-(m+1)Delta=1 (m=2) and attains the same boundary 24.
// base(5)=m k R-(m+1)E(5)=40-15=25, so |N|=25+3*1-4=24.
void test_a64_r5_star_slack_tie() {
    const Graph graph(6, 4);
    const auto metrics = graph.metrics(graph.make_set({{0, 1, 2, 3},
                                                       {0, 1, 2, 4},
                                                       {0, 1, 4, 3},
                                                       {0, 5, 2, 3},
                                                       {5, 1, 2, 3}}));
    require(metrics.size == 5 && metrics.defect == 4 &&
                metrics.cross_collisions == 4 &&
                metrics.external_boundary == 24,
            "A(6,4) R=5 4-leaf star has D=4 (Delta=1), X=4, boundary 24");
    require(static_cast<int>(metrics.cross_collisions) - 3 * (5 - 4) == 1,
            "A(6,4) R=5 star slack X-(m+1)Delta equals 1");
    // All four collisions close their square through the folded-box corner, so
    // the Delta=1 star is entirely square_connected (open_square = 0).
    const auto report = graph.collision_report(graph.make_set({{0, 1, 2, 3},
                                                               {0, 1, 2, 4},
                                                               {0, 1, 4, 3},
                                                               {0, 5, 2, 3},
                                                               {5, 1, 2, 3}}));
    require(report.square_connected_collisions == 4 &&
                report.open_square_collisions == 0,
            "A(6,4) R=5 star: square_connected=4, open_square=0");
}

// Cube-order box downset in A(6,3): the weight-at-most-2 part of the cube on
// the disjoint pools {0,1} x {2,3} x {4,5}.  It is coordinatewise downward
// closed, has D = E(7) = 9 (so Delta = 0), and every collision of it closes
// its square: open_square = 0 as the general downset lemma predicts.
void test_box_downset_open_square_zero() {
    const Graph graph(6, 3);
    std::vector<Word> words;
    for (int a = 0; a < 2; ++a)
        for (int b = 0; b < 2; ++b)
            for (int c = 0; c < 2; ++c)
                if (a + b + c <= 2)
                    words.push_back({a, 2 + b, 4 + c});
    const auto box = graph.make_set(words);
    const auto metrics = graph.metrics(box);
    require(metrics.size == 7 && metrics.defect == 9 &&
                metrics.cross_collisions == 2,
            "A(6,3) weight-2 box downset has R=7, D=E(7)=9, X=2");
    const auto report = graph.collision_report(box);
    require(report.square_connected_collisions == 2 &&
                report.open_square_collisions == 0,
            "A(6,3) box downset at Delta=0 has open_square=0");
}

// Refutation of the tempting rule "Delta < popcount(R-1) => open_square = 0".
// S_12 in A(8,4) (bitstrings over the disjoint pools {0,1}x{2,3}x{4,5}x{6,7})
// has Delta = E(12) - D = 20 - 18 = 2 < 3 = popcount(11), yet w = 1010 has two
// active directions whose closing corner 0110 is absent, so open_square >= 1.
void test_s12_open_square_refutes_popcount_rule() {
    const Graph graph(8, 4);
    auto bit = [](const char *b) {
        return Word{b[0] == '0' ? 0 : 1, b[1] == '0' ? 2 : 3,
                    b[2] == '0' ? 4 : 5, b[3] == '0' ? 6 : 7};
    };
    std::vector<Word> words;
    for (const char *b : {"0000", "0001", "0100", "0101", "1001", "1100",
                          "1101", "0010", "0011", "0111", "1111", "1110"})
        words.push_back(bit(b));
    const auto set = graph.make_set(words);
    const auto metrics = graph.metrics(set);
    require(metrics.size == 12 && metrics.defect == 18,
            "A(8,4) S_12 has R=12, D=18 (Delta=2 < popcount(11)=3)");
    const auto report = graph.collision_report(set);
    require(report.cross_collisions == 8 &&
                report.square_connected_collisions == 7 &&
                report.open_square_collisions == 1,
            "A(8,4) S_12 has X=8 with open_square=1 despite Delta=2 < 3");
}

// Box downsets whose non-maximal pool symbols are pairwise disjoint have no
// open squares.  Exhausts every ordered pool tuple (pools up to max_pool) and
// every downset of the box.
void check_box_downsets(const int n, const int k, const int max_pool) {
    const Graph graph(n, k);
    std::vector<Word> pools;
    const auto grow = [&](const auto &self, const Word &prefix) -> void {
        if (!prefix.empty())
            pools.push_back(prefix);
        if (static_cast<int>(prefix.size()) == max_pool)
            return;
        for (int symbol = 0; symbol < n; ++symbol) {
            if (std::find(prefix.begin(), prefix.end(), symbol) != prefix.end())
                continue;
            Word next = prefix;
            next.push_back(symbol);
            self(self, next);
        }
    };
    grow(grow, Word{});

    std::vector<std::size_t> choice(static_cast<std::size_t>(k), 0);
    std::size_t checked = 0;
    const auto check_box = [&]() {
        // Box vertices as pool-index vectors, in lexicographic order, which is
        // a linear extension of the coordinatewise order.
        std::vector<std::vector<int>> indices;
        std::vector<Word> words;
        std::vector<int> index;
        Word word;
        const auto build = [&](const auto &self, const std::size_t p) -> void {
            if (p == choice.size()) {
                indices.push_back(index);
                words.push_back(word);
                return;
            }
            const Word &pool = pools[choice[p]];
            for (std::size_t j = 0; j < pool.size(); ++j) {
                if (std::find(word.begin(), word.end(), pool[j]) != word.end())
                    continue;
                index.push_back(static_cast<int>(j));
                word.push_back(pool[j]);
                self(self, p + 1);
                index.pop_back();
                word.pop_back();
            }
        };
        build(build, 0);

        std::vector<char> in(words.size(), 0);
        std::vector<Word> chosen;
        const auto downsets = [&](const auto &self,
                                  const std::size_t at) -> void {
            if (at == words.size()) {
                const auto report =
                    graph.collision_report(graph.make_set(chosen));
                require(report.open_square_collisions == 0,
                        "box downset has an open square");
                ++checked;
                return;
            }
            self(self, at + 1);
            for (std::size_t i = 0; i < at; ++i) {
                bool below = true;
                for (std::size_t p = 0; p < choice.size(); ++p)
                    below = below && indices[i][p] <= indices[at][p];
                if (below && in[i] == 0)
                    return;
            }
            in[at] = 1;
            chosen.push_back(words[at]);
            self(self, at + 1);
            chosen.pop_back();
            in[at] = 0;
        };
        downsets(downsets, 0);
    };

    const auto tuples = [&](const auto &self, const std::size_t p) -> void {
        if (p == choice.size()) {
            check_box();
            return;
        }
        for (std::size_t c = 0; c < pools.size(); ++c) {
            bool disjoint = true;
            for (std::size_t q = 0; q < p; ++q) {
                const Word &other = pools[choice[q]];
                disjoint = disjoint && std::find_first_of(
                                           pools[c].begin(), pools[c].end() - 1,
                                           other.begin(), other.end() - 1) ==
                                           pools[c].end() - 1;
            }
            if (!disjoint)
                continue;
            choice[p] = c;
            self(self, p + 1);
        }
    };
    tuples(tuples, 0);
    require(checked > 0, "box downset scan is empty");
}

void test_box_downsets_have_no_open_squares() {
    check_box_downsets(4, 2, 3);
    check_box_downsets(3, 2, 3);
    check_box_downsets(5, 3, 2);
    check_box_downsets(6, 3, 2);
    // Sharpness: symbol 2 is non-maximal in both pools {2<0} and {2<1}.
    const Graph graph(4, 2);
    const auto report =
        graph.collision_report(graph.make_set({{2, 1}, {0, 2}}));
    require(report.open_square_collisions > 0 &&
                report.square_connected_collisions == 0,
            "shared non-maximal pool symbol leaves an open square");
}

// square_connected <= sum over z in S of sum_{p<q} d_p(z) d_q(z), for every
// subset of A(n,k) with at most max_size vertices.
void check_wedge_bound(const int n, const int k, const std::size_t max_size) {
    const Graph graph(n, k);
    const auto vertex_set = graph.vertices();
    const std::vector<Word> vertices(vertex_set.begin(), vertex_set.end());
    std::vector<Word> chosen;
    const auto visit = [&](const auto &self, const std::size_t from) -> void {
        std::size_t wedges = 0;
        for (const Word &z : chosen) {
            std::vector<std::size_t> degree(static_cast<std::size_t>(k), 0);
            for (const Word &other : chosen) {
                std::size_t differences = 0;
                std::size_t where = 0;
                for (std::size_t p = 0; p < z.size(); ++p)
                    if (z[p] != other[p]) {
                        ++differences;
                        where = p;
                    }
                if (differences == 1)
                    ++degree[where];
            }
            std::size_t earlier = 0;
            for (const std::size_t d : degree) {
                wedges += earlier * d;
                earlier += d;
            }
        }
        const auto report = graph.collision_report(graph.make_set(chosen));
        require(report.square_connected_collisions <= wedges,
                "wedge bound on square-connected collisions");
        if (chosen.size() == max_size)
            return;
        for (std::size_t i = from; i < vertices.size(); ++i) {
            chosen.push_back(vertices[i]);
            self(self, i + 1);
            chosen.pop_back();
        }
    };
    visit(visit, 0);
}

void test_wedge_bound() {
    check_wedge_bound(3, 2, 6);
    check_wedge_bound(4, 2, 12);
    check_wedge_bound(4, 3, 5);
    check_wedge_bound(5, 3, 4);
}

// Harper's bound on the Hamming graph K_n^k itself, over every downset of
// [n]^k (compression reduces the problem to downsets).
void check_harper_downsets(const int n, const int k) {
    std::size_t total = 1;
    for (int i = 0; i < k; ++i)
        total *= static_cast<std::size_t>(n);
    std::vector<std::size_t> stride(static_cast<std::size_t>(k), 1);
    for (std::size_t p = 1; p < stride.size(); ++p)
        stride[p] = stride[p - 1] * static_cast<std::size_t>(n);
    const auto digit = [&](const std::size_t at, const std::size_t p) {
        return at / stride[p] % static_cast<std::size_t>(n);
    };
    std::vector<long double> bound(total + 1, 0);
    for (std::size_t size = 1; size < total; ++size)
        bound[size] = static_cast<long double>(total) *
                      harper_h(k, static_cast<long double>(size) /
                                      static_cast<long double>(total));
    std::vector<char> in(total, 0);
    const auto visit = [&](const auto &self, const std::size_t at,
                           const std::size_t size) -> void {
        if (at == total) {
            std::size_t boundary = 0;
            for (std::size_t w = 0; w < total; ++w) {
                if (in[w] != 0)
                    continue;
                bool adjacent = false;
                // In a downset a line meets the set iff its least point does.
                for (std::size_t p = 0; p < stride.size(); ++p)
                    adjacent = adjacent || in[w - digit(w, p) * stride[p]] != 0;
                boundary += adjacent ? 1U : 0U;
            }
            require(static_cast<long double>(boundary) + 1e-9L >= bound[size],
                    "Harper bound fails on K_" + std::to_string(n) + "^" +
                        std::to_string(k) + " at size " + std::to_string(size));
            return;
        }
        self(self, at + 1, size);
        for (std::size_t p = 0; p < stride.size(); ++p)
            if (digit(at, p) > 0 && in[at - stride[p]] == 0)
                return;
        in[at] = 1;
        self(self, at + 1, size + 1);
        in[at] = 0;
    };
    visit(visit, 0, 0);
}

// Every common-pool ball has boundary C(k,r+1) (j)_{k-r-1} (n-j)_{r+1}.
void check_harper_ball_boundaries(const int n, const int k) {
    const Graph graph(n, k);
    const auto falling = [](const int from, const int length) {
        long double value = 1;
        for (int i = 0; i < length; ++i)
            value *= std::max(0, from - i);
        return value;
    };
    const auto vertex_set = graph.vertices();
    for (int r = 0; r <= k - 2; ++r) {
        for (int j = 0; j < k - r; ++j) {
            std::vector<Word> words;
            std::copy_if(vertex_set.begin(), vertex_set.end(),
                         std::back_inserter(words), [j, r](const Word &word) {
                             return std::count_if(word.begin(), word.end(),
                                                  [j](const int x) {
                                                      return x >= j;
                                                  }) <= r;
                         });
            require(words.empty(), "common-pool ball is empty below k-r");
        }
        for (int j = k - r; j <= n; ++j) {
            std::vector<Word> words;
            std::copy_if(vertex_set.begin(), vertex_set.end(),
                         std::back_inserter(words), [j, r](const Word &word) {
                             return std::count_if(word.begin(), word.end(),
                                                  [j](const int x) {
                                                      return x >= j;
                                                  }) <= r;
                         });
            long double expected_size = 0;
            for (int i = 0; i <= r; ++i)
                expected_size +=
                    binomial(k, i) * falling(j, k - i) * falling(n - j, i);
            require(static_cast<long double>(words.size()) == expected_size,
                    "common-pool ball size formula");
            const long double expected = binomial(k, r + 1) *
                                         falling(j, k - r - 1) *
                                         falling(n - j, r + 1);
            require(static_cast<long double>(boundary_size(
                        graph, graph.make_set(words))) == expected,
                    "common-pool ball boundary formula");
        }
    }
}

// k X <= (k-1) R (U - k), over every subset of at most max_size vertices.
void check_collision_volume(const int n, const int k,
                            const std::size_t max_size) {
    const Graph graph(n, k);
    const auto vertex_set = graph.vertices();
    const std::vector<Word> vertices(vertex_set.begin(), vertex_set.end());
    std::vector<Word> chosen;
    const auto visit = [&](const auto &self, const std::size_t from) -> void {
        if (!chosen.empty()) {
            const auto metrics = graph.metrics(graph.make_set(chosen));
            const std::size_t size = chosen.size();
            const std::size_t roots =
                static_cast<std::size_t>(k) * size - metrics.defect;
            require(static_cast<std::size_t>(k) * metrics.cross_collisions <=
                        static_cast<std::size_t>(k - 1) * size *
                            (roots - static_cast<std::size_t>(k)),
                    "collision volume bound");
        }
        if (chosen.size() == max_size)
            return;
        for (std::size_t i = from; i < vertices.size(); ++i) {
            chosen.push_back(vertices[i]);
            self(self, i + 1);
            chosen.pop_back();
        }
    };
    visit(visit, 0);
}

void test_large_alphabet_results() {
    check_harper_downsets(3, 2);
    check_harper_downsets(6, 2);
    check_harper_downsets(3, 3);
    check_harper_downsets(4, 3);
    check_harper_ball_boundaries(6, 3);
    check_harper_ball_boundaries(7, 4);
    check_collision_volume(4, 2, 12);
    check_collision_volume(4, 3, 5);
    check_collision_volume(5, 3, 4);
}

// Certificate that Phi_{n,3}(R) = v + (n-n0)U for every n >= n0.
// Upper: a candidate T in A(n0,3) with |N(T)| = slice bound = v and U roots; a
// fixed set has boundary (n-2)U - 3R - X, so it grows by exactly U per symbol.
// Lower: for n >= N = max(2R+1, 7) every projected slice branch is affine
// in n with slope at least U, so equality at n0..N persists.
// Enumerate 4x4x4 downsets by choosing four nested Young diagrams.
template <int Side, class Visitor>
void visit_stacked_young_downsets(Visitor &&visit) {
    static_assert(Side >= 1 && Side <= 4);
    using Shape = std::array<int, 4>;
    std::vector<Shape> shapes;
    const auto rows = [&](const auto &self, const int i, const int cap,
                          Shape shape) -> void {
        if (i == Side) {
            shapes.push_back(shape);
            return;
        }
        for (int x = 0; x <= cap; ++x) {
            shape[static_cast<std::size_t>(i)] = x;
            self(self, i + 1, x, shape);
        }
    };
    rows(rows, 0, 4, {});
    std::array<Shape, 4> stack{};
    const auto extend = [&](const auto &self, const int layer,
                            const Shape &upper) -> void {
        if (layer == Side) {
            std::vector<Word> words;
            for (int s = 0; s < Side; ++s)
                for (int i = 0; i < Side; ++i)
                    for (int j = 0; j < stack[static_cast<std::size_t>(s)]
                                             [static_cast<std::size_t>(i)];
                         ++j)
                        words.push_back({Side * i, Side * j + 1, Side * s + 2});
            visit(words);
            return;
        }
        for (const Shape &shape : shapes) {
            bool contained = true;
            for (int i = 0; i < 4; ++i)
                contained = contained && shape[static_cast<std::size_t>(i)] <=
                                             upper[static_cast<std::size_t>(i)];
            if (!contained)
                continue;
            stack[static_cast<std::size_t>(layer)] = shape;
            self(self, layer + 1, shape);
        }
    };
    extend(extend, 0, Shape{Side, Side, Side, Side});
}

void check_stacked_young_certificates() {
    constexpr int n0 = 16;
    const Graph graph(n0, 3);
    std::array<std::size_t, 65> best{};
    std::array<std::size_t, 65> roots{};
    best.fill(std::size_t{1} << 30);
    roots.fill(std::size_t{1} << 30);
    visit_stacked_young_downsets<4>([&](const std::vector<Word> &words) {
        const std::size_t R = words.size();
        if (R < 28 || R > 64)
            return;
        const auto set = graph.make_set(words);
        const auto metrics = graph.metrics(set);
        const auto boundary = metrics.external_boundary;
        const auto U = metrics.unique_root_sum;
        if (std::tie(boundary, U) < std::tie(best[R], roots[R])) {
            best[R] = boundary;
            roots[R] = U;
        }
    });
    for (int R = 28; R <= 64; ++R) {
        const auto at = static_cast<std::size_t>(R);
        const auto slope = arrangement::finite::slice_min_slope_three(R);
        require(roots[at] == static_cast<std::size_t>(slope),
                "a stacked Young downset attains the minimum root slope");
        const long long base =
            arrangement::finite::slice_bound_three_projected(n0, R);
        require(best[at] == static_cast<std::size_t>(base),
                "stacked Young downsets meet the projected slice bound");
        // Phi_{n,3}(R) = (n-2) sigma_3(R) - c_R; printed for the paper table.
        std::cout << "K3 R=" << R << " sigma=" << slope
                  << " c=" << (n0 - 2) * slope - base << std::endl;
        const int cutoff = std::max(2 * R + 1, 7);
        for (int n = n0; n <= cutoff; ++n)
            require(arrangement::finite::slice_bound_three_projected(n, R) ==
                        base + (n - n0) * static_cast<long long>(slope),
                    "the projected bound stays on the witness line to cutoff");
    }
}

// The thickened ball in a 3x3x3 box (at most one coordinate at its top symbol)
// beats every cube-order prefix at R = 20.
void check_thickened_box_ball_at_twenty() {
    const Graph graph(10, 3);
    std::size_t best = std::size_t{1} << 30;
    std::size_t roots = std::size_t{1} << 30;
    arrangement::finite::enumerate_candidates(
        graph, 20,
        [&](const arrangement::finite::Family, const std::vector<Word> &words) {
            if (words.size() != 20)
                return;
            const auto metrics = graph.metrics(graph.make_set(words));
            if (std::tie(metrics.external_boundary, metrics.unique_root_sum) <
                std::tie(best, roots)) {
                best = metrics.external_boundary;
                roots = metrics.unique_root_sum;
            }
        });
    require(best == 126 && roots == 24,
            "candidates reach boundary 126 at A(10,3), R=20");
}

// The table of the paper's K = 3 theorem:
//   Phi_{n,3}(R) = (n-2) sigma_3(R) - kCorrection[R-1] for n >= n0(R).
constexpr std::array<int, 27> kCorrection{3,  6,  10, 12, 17, 20, 23, 24, 29,
                                          32, 35, 36, 42, 46, 49, 50, 53, 54,
                                          61, 66, 69, 70, 74, 75, 79, 80, 81};

// Lower: the slice bound equals the line at n0..max(2R+1, 7); beyond that each
// branch is affine in n with coefficient at least sigma_3(R).
// Upper: a set in A(n0,3) with sigma_3(R) roots on the line; a fixed set has
// boundary (n-2)U - 3R - X, so it stays on the line.
void check_slice_certificate(const int n0, const int first, const int last) {
    const Graph graph(n0, 3);
    std::vector<std::size_t> best(static_cast<std::size_t>(last) + 1,
                                  std::size_t{1} << 30);
    std::vector<std::size_t> roots = best;
    const auto offer = [&](const std::vector<Word> &words) {
        const std::size_t R = words.size();
        if (R < 1 || R > static_cast<std::size_t>(last))
            return;
        const auto set = graph.make_set(words);
        const std::size_t boundary = graph.external_neighbors(set).size();
        const std::size_t U = graph.metrics(set).unique_root_sum;
        if (std::tie(boundary, U) < std::tie(best[R], roots[R])) {
            best[R] = boundary;
            roots[R] = U;
        }
    };
    arrangement::finite::enumerate_candidates(
        graph, last,
        [&](const arrangement::finite::Family, const std::vector<Word> &words) {
            offer(words);
        });
    for (int R = first; R <= last; ++R) {
        const auto at = static_cast<std::size_t>(R);
        const auto slope = arrangement::finite::slice_min_slope_three(R);
        const long long value =
            (n0 - 2) * slope - kCorrection[static_cast<std::size_t>(R - 1)];
        require(static_cast<long long>(best[at]) == value,
                "a set meets the K = 3 formula at the base alphabet");
        require(static_cast<long long>(roots[at]) == slope,
                "the witness has sigma_3 roots");
        for (int n = n0; n <= std::max(2 * R + 1, 7); ++n)
            require(arrangement::finite::slice_bound_three_projected(n, R) ==
                        value + (n - n0) * slope,
                    "the slice bound stays on the witness line");
    }
}

// Exhaustive minimum of |N(S)| over R-sets; symbol symmetry pins one vertex.
std::size_t least_boundary(const Graph &graph, const int R) {
    const auto vertex_set = graph.vertices();
    const std::vector<Word> vertices(vertex_set.begin(), vertex_set.end());
    std::vector<Word> chosen{vertices.front()};
    std::size_t best = vertices.size();
    const auto extend = [&](const auto &self, const std::size_t begin) -> void {
        if (static_cast<int>(chosen.size()) == R) {
            best = std::min(
                best, graph.external_neighbors(graph.make_set(chosen)).size());
            return;
        }
        for (std::size_t i = begin; i < vertices.size(); ++i) {
            chosen.push_back(vertices[i]);
            self(self, i + 1);
            chosen.pop_back();
        }
    };
    extend(extend, 1);
    return best;
}

void test_slice_bound_three() {
    for (const int n : {3, 4, 5}) {
        const Graph graph(n, 2);
        for (int q = 1; q <= n * (n - 1); ++q)
            require(static_cast<long long>(least_boundary(graph, q)) ==
                        arrangement::finite::profile_two(n, q),
                    "profile_two is the exact A(n,2) profile");
    }
    for (const int n : {4, 5}) {
        const Graph graph(n, 3);
        for (int R = 1; R <= 4; ++R)
            require(arrangement::finite::slice_bound_three(n, R) <=
                        static_cast<long long>(least_boundary(graph, R)),
                    "slice bound is below the exact A(n,3) profile");
    }
    for (const int n : {4, 5}) {
        const Graph graph(n, 3);
        for (int R = 1; R <= 5; ++R)
            require(arrangement::finite::slice_bound_three_projected(n, R) <=
                        static_cast<long long>(least_boundary(graph, R)),
                    "projected slice bound is below the exact profile");
    }
    check_slice_certificate(5, 1, 4);
    check_slice_certificate(6, 5, 8);
    check_slice_certificate(7, 9, 12);
    check_slice_certificate(10, 13, 27);
    check_thickened_box_ball_at_twenty();
    if (std::getenv("ARR_RUN_SLOW_K3_CERT") != nullptr)
        check_stacked_young_certificates();
}

// Edge side: lambda_h = lambda^(h) = (h+1)(km-h) for h <= m = n-k, and the
// two separate at h = m+1 where cliques no longer fit in one fiber.
void test_edge_connectivity() {
    for (const auto &[n, k] : {std::pair{4, 2}, {5, 2}, {4, 3}, {5, 3}}) {
        const Graph graph(n, k);
        const int half = static_cast<int>(graph.vertex_count() / 2);
        // A(5,3) has 60 vertices; only small volumes are scanned there.
        const int max_r = n == 5 && k == 3 ? 7 : half;
        const auto res =
            arrangement::finite::scan_edge_connectivity(n, k, max_r);
        const int m = n - k;
        for (int h = 0; h <= m; ++h) {
            const auto at = static_cast<std::size_t>(h);
            const int formula = (h + 1) * (k * m - h);
            require(res.lambda_extra[at] == formula &&
                        res.lambda_restricted[at] == formula,
                    "lambda_h = lambda^(h) = (h+1)(km-h) for h <= n-k");
        }
        const auto next = static_cast<std::size_t>(m) + 1;
        if (max_r == half && next < res.lambda_extra.size())
            require(res.lambda_extra[next] < res.lambda_restricted[next],
                    "extra and restricted connectivity separate at h=n-k+1");
        for (int R = 1; R <= max_r; ++R) {
            const auto &words =
                res.min_edge_witness[static_cast<std::size_t>(R)];
            for (const auto &check :
                 arrangement::finite::edge_checks(graph, graph.make_set(words)))
                require(check.holds, check.identity);
        }
    }
}

// One-way shifting C_{b->a} never grows any coordinate projection when no word
// of the set uses both a and b.  Checked on every such subset of A(3,2),
// A(4,2).
void test_shift_projection_compression() {
    for (const int n : {3, 4}) {
        const Graph graph(n, 2);
        const auto all = graph.vertices();
        const std::vector<Word> vertices(all.begin(), all.end());
        for (std::uint64_t mask = 1; mask < (1ULL << vertices.size()); ++mask) {
            std::vector<Word> words;
            for (std::size_t i = 0; i < vertices.size(); ++i)
                if ((mask >> i) & 1ULL)
                    words.push_back(vertices[i]);
            const VertexSet set = graph.make_set(words);
            for (int a = 0; a < n; ++a) {
                for (int b = 0; b < n; ++b) {
                    const bool both = std::any_of(
                        words.begin(), words.end(), [a, b](const Word &w) {
                            return (w[0] == a && w[1] == b) ||
                                   (w[0] == b && w[1] == a);
                        });
                    if (a == b || both)
                        continue;
                    const auto shifted = graph.symbol_shift(set, a, b);
                    for (int p = 0; p < 2; ++p) {
                        std::set<Word> before;
                        std::set<Word> after;
                        std::transform(set.begin(), set.end(),
                                       std::inserter(before, before.begin()),
                                       [&graph, p](const Word &w) {
                                           return graph.project(w, p);
                                       });
                        std::transform(shifted.begin(), shifted.end(),
                                       std::inserter(after, after.begin()),
                                       [&graph, p](const Word &w) {
                                           return graph.project(w, p);
                                       });
                        require(after.size() <= before.size(),
                                "shift grew a projection");
                    }
                }
            }
        }
    }
}

// Closed forms for the edge witnesses, compared with direct graph counts.
void test_edge_witnesses() {
    namespace af = arrangement::finite;
    const Graph graph(10, 5);
    for (int h = 0; h <= 5; ++h) {
        const auto em = af::edge_metrics(graph, af::fiber_clique(graph, h));
        require(static_cast<long long>(em.edge_boundary) ==
                    af::fiber_clique_edge_formula(10, 5, h),
                "fiber clique edge boundary");
        require(em.min_surviving_degree == static_cast<std::size_t>(h),
                "fiber clique is h-restricted");
    }
    const auto pendant =
        af::edge_metrics(graph, af::pendant_fiber_clique(graph));
    require(pendant.size == 7 &&
                static_cast<long long>(pendant.edge_boundary) ==
                    af::pendant_fiber_clique_edge_formula(10, 5) &&
                pendant.min_internal_degree == 1,
            "pendant fiber clique");
    for (const auto &[n, k] : {std::pair{5, 3}, {6, 3}, {7, 4}}) {
        const Graph coset(n, k);
        for (int rows = 1; rows <= n - k + 2; ++rows) {
            const auto em =
                af::edge_metrics(coset, af::coset_row_prefix(coset, rows));
            require(static_cast<long long>(em.edge_boundary) ==
                        af::coset_row_edge_formula(n, k, rows),
                    "coset row edge boundary");
        }
    }
    // Two-row plateau of A(5,3): 24 at R = 8, 9, 12, and 26 in between.
    const Graph plateau(5, 3);
    for (const auto &[rows, partial, size, boundary] : {std::tuple{2, 2, 8, 24},
                                                        {3, 0, 9, 24},
                                                        {4, 0, 12, 24},
                                                        {3, 1, 10, 26},
                                                        {3, 2, 11, 26}}) {
        const auto em = af::edge_metrics(
            plateau, af::coset_row_prefix(plateau, rows, partial));
        require(em.size == static_cast<std::size_t>(size) &&
                    em.edge_boundary == static_cast<std::size_t>(boundary),
                "coset plateau");
    }
}

// Root gap (RestrictedRootGap.lean): a vertex x with h neighbours in S plus a
// non-neighbour forces k+(k-1)h+(k-2) roots.  Exhaustive on A(4,3) sizes <= 5.
void test_root_gap() {
    const Graph graph(4, 3);
    const auto all = graph.vertices();
    const std::vector<Word> vertices(all.begin(), all.end());
    const auto adjacent = [](const Word &u, const Word &v) {
        int differing = 0;
        for (std::size_t p = 0; p < u.size(); ++p)
            differing += u[p] != v[p] ? 1 : 0;
        return differing == 1;
    };
    std::vector<Word> chosen;
    const auto visit = [&](const auto &self, const std::size_t begin) -> void {
        if (chosen.size() >= 2) {
            const std::size_t roots =
                graph.sum_unique_roots(graph.make_set(chosen));
            for (const Word &x : chosen) {
                const auto degree = static_cast<std::size_t>(std::count_if(
                    chosen.begin(), chosen.end(),
                    [&](const Word &y) { return adjacent(x, y); }));
                if (degree + 1 < chosen.size())
                    require(3 + 2 * degree + 1 <= roots, "root gap");
            }
        }
        if (chosen.size() == 5)
            return;
        for (std::size_t i = begin; i < vertices.size(); ++i) {
            chosen.push_back(vertices[i]);
            self(self, i + 1);
            chosen.pop_back();
        }
    };
    visit(visit, 0);
}

// The h + 1 collinear words behind the restricted-connectivity upper bounds
// of Paper 3: boundary sizes, and surviving degree after each cut.
void test_restricted_witnesses() {
    for (const auto &[n, k] : {std::pair{7, 3}, {8, 3}, {8, 4}}) {
        const Graph graph(n, k);
        const auto all = graph.vertices();
        const auto m = static_cast<std::size_t>(n - k);
        const auto dim = static_cast<std::size_t>(k);
        for (std::size_t h = 0; h <= 3; ++h) {
            const Word first = *all.begin();
            std::vector<Word> line;
            std::copy_if(all.begin(), all.end(), std::back_inserter(line),
                         [&first](const Word &v) {
                             return std::equal(v.begin(), v.end() - 1,
                                               first.begin());
                         });
            if (line.size() > h + 1)
                line.resize(h + 1);
            require(line.size() == h + 1, "collinear witness");
            const auto set = graph.make_set(line);
            arrangement::finite::WordSet cut;
            for (const Word &u : set) {
                for (const Word &v : graph.neighbors(u)) {
                    if (!set.contains(v))
                        cut.insert(v);
                }
            }
            require(cut.size() == m * (dim + (dim - 1) * h) - h,
                    "restricted vertex witness size");
            std::size_t far = 0;
            for (const Word &v : all) {
                if (cut.count(v) != 0)
                    continue;
                const auto adj = graph.neighbors(v);
                const auto lost = static_cast<std::size_t>(
                    std::count_if(adj.begin(), adj.end(), [&](const Word &u) {
                        return cut.count(u) != 0;
                    }));
                require(adj.size() - lost >= h, "restricted vertex degree");
                far += set.contains(v) ? 0 : 1;
            }
            require(far > 0, "restricted vertex cut separates");
            const auto edge = edge_metrics(graph, set);
            require(edge.edge_boundary == (h + 1) * (dim * m - h),
                    "restricted edge witness size");
            require(edge.min_surviving_degree >= h, "restricted edge degree");
        }
    }
}

int run_checks() {
    test_large_alphabet_results();
    test_slice_bound_three();
    test_edge_connectivity();
    test_edge_witnesses();
    test_root_gap();
    test_restricted_witnesses();
    test_shift_projection_compression();
    test_wedge_bound();
    test_box_downsets_have_no_open_squares();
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
    test_candidate_envelope_a63_r10_folded_box();
    test_folded_cube_witnesses();
    test_coset_prefix_a54_r5();
    test_complement_closure_a43();
    test_punctured_star_collision_examples();
    test_even_permutation_set_a43();
    test_single_fiber_collision_formula();
    test_a64_r5_star_slack_tie();
    test_leaf_deleted_star();
    test_box_downset_open_square_zero();
    test_s12_open_square_refutes_popcount_rule();
    test_harper_transfer_sanity();
    test_harper_ball_candidate();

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
