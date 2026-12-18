// Cross-model agreement test.
//
// include/finite_alphabet.hpp is the readable reference model whose names
// match the Lean statements.  include/arrangement_core.hpp is the enumerated
// model (vertex ids, per-coordinate lines, root ids) used by the profile_dp_*
// and diagnostic tools.  The two must never drift apart, so this test checks
// that, on the same subsets, they agree on the vertex set, the per-coordinate
// unique-root counts, the external boundary and the cross-collision count.
//
// Subsets: every subset of A(3,2) (exhaustive) and seeded random subsets of
// larger small graphs.

#include "arrangement_core.hpp"
#include "finite_alphabet.hpp"

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using arrangement::Instance;
using arrangement::finite::Graph;
using arrangement::finite::Word;

void require(const bool condition, const std::string &message) {
    if (!condition)
        throw std::runtime_error(message);
}

struct CoreMetrics {
    std::size_t boundary = 0;
    std::size_t collisions = 0;
    std::vector<std::size_t> roots;
};

// Boundary, collisions and root counts computed only from the Instance's
// per-coordinate lines.  mu(w) = number of coordinates through which the
// outside vertex w is adjacent to the set.
CoreMetrics core_metrics(const Instance &instance,
                         const std::vector<int> &subset) {
    std::vector<char> in_set(instance.vertices.size(), 0);
    for (const int id : subset)
        in_set[static_cast<std::size_t>(id)] = 1;
    CoreMetrics out;
    std::vector<int> mu(instance.vertices.size(), 0);
    for (int p = 0; p < instance.k; ++p) {
        std::set<int> roots;
        std::set<int> outside;
        for (const int id : subset) {
            const int root = instance.root_id[static_cast<std::size_t>(p)]
                                             [static_cast<std::size_t>(id)];
            roots.insert(root);
            for (const int other : instance.lines[static_cast<std::size_t>(
                     p)][static_cast<std::size_t>(root)])
                if (in_set[static_cast<std::size_t>(other)] == 0)
                    outside.insert(other);
        }
        out.roots.push_back(roots.size());
        for (const int w : outside)
            ++mu[static_cast<std::size_t>(w)];
    }
    for (const int m : mu) {
        if (m > 0) {
            ++out.boundary;
            out.collisions += static_cast<std::size_t>(m - 1);
        }
    }
    return out;
}

void compare_on_subset(const Instance &instance, const Graph &graph,
                       const std::vector<int> &subset) {
    std::vector<Word> words;
    words.resize(subset.size());
    std::transform(subset.begin(), subset.end(), words.begin(),
                   [&instance](const int id) {
                       return instance.vertices[static_cast<std::size_t>(id)];
                   });
    const auto set = graph.make_set(words);
    const auto metrics = graph.metrics(set);
    const CoreMetrics core = core_metrics(instance, subset);
    require(metrics.external_boundary == core.boundary,
            "external boundary: reference model vs Instance");
    require(metrics.cross_collisions == core.collisions,
            "cross collisions: reference model vs Instance");
    for (int p = 0; p < instance.k; ++p)
        require(graph.unique_roots(set, p) ==
                    core.roots[static_cast<std::size_t>(p)],
                "unique roots per coordinate: reference model vs Instance");
}

void compare_vertices(const Instance &instance, const Graph &graph) {
    const auto reference = graph.vertices();
    std::set<Word> from_instance(instance.vertices.begin(),
                                 instance.vertices.end());
    require(from_instance.size() == instance.vertices.size(),
            "Instance vertices are distinct");
    require(std::set<Word>(reference.begin(), reference.end()) == from_instance,
            "vertex sets agree");
}
} // namespace

int main() {
    try {
        std::size_t compared = 0;
        {
            const Instance instance(3, 2);
            const Graph graph(3, 2);
            compare_vertices(instance, graph);
            const std::size_t v = instance.vertices.size();
            for (std::uint64_t mask = 1; mask < (std::uint64_t{1} << v);
                 ++mask) {
                std::vector<int> subset;
                for (std::size_t i = 0; i < v; ++i)
                    if ((mask >> i) & 1U)
                        subset.push_back(static_cast<int>(i));
                compare_on_subset(instance, graph, subset);
                ++compared;
            }
        }
        std::mt19937 rng(20261217U);
        const int cases[][2] = {{4, 2}, {5, 3}, {6, 3}, {7, 4}};
        for (const auto &nk : cases) {
            const Instance instance(nk[0], nk[1]);
            const Graph graph(nk[0], nk[1]);
            compare_vertices(instance, graph);
            const int v = static_cast<int>(instance.vertices.size());
            for (int trial = 0; trial < 300; ++trial) {
                const int size = 1 + static_cast<int>(rng() % 30U);
                std::set<int> chosen;
                while (static_cast<int>(chosen.size()) < std::min(size, v))
                    chosen.insert(
                        static_cast<int>(rng() % static_cast<unsigned>(v)));
                compare_on_subset(
                    instance, graph,
                    std::vector<int>(chosen.begin(), chosen.end()));
                ++compared;
            }
        }
        std::cout << "model agreement: " << compared
                  << " subsets compared (Instance vs finite::Graph)\n";
        return 0;
    } catch (const std::exception &error) {
        std::cerr << "test_model_agreement failed: " << error.what() << '\n';
        return 1;
    }
}
