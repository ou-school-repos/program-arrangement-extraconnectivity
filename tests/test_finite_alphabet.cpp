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

    const auto pair = graph.make_set({Word{1, 0}, Word{0, 1}});
    const auto repaired = graph.push_repair_b_to_a(pair, 0, 1);
    require(repaired.has_value() && repaired->size() == 2,
            "push repair preserves a transposed pair");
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
