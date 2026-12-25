// Brute-force checks of closed-form statements that Lean proves or the papers
// state.  Each check names the claim it pins.  Replaces
// scripts/check_k2_profile.py and scripts/check_punctured_box_identity.py.

#include "finite_alphabet.hpp"

#include <algorithm>
#include <cstddef>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using arrangement::finite::Graph;
using arrangement::finite::Word;

void require(const bool condition, const std::string &message) {
    if (!condition)
        throw std::runtime_error(message);
}

// Lean theorem `boundary_profile_two`: for n >= 2R,
//   Phi_{n,2}(R) = 2R(n-2) - (n-1)(2R - s) - (floor(s^2/4) - R),
// with s the least integer such that 4R <= s^2.
long long k2_formula(const long long n, const long long r) {
    long long s = 0;
    while (4 * r > s * s)
        ++s;
    return r * 2 * (n - 2) - ((n - 1) * (2 * r - s) + (s * s / 4 - r));
}

std::size_t exact_min_boundary(const int n, const int r) {
    const Graph graph(n, 2);
    const auto vertex_set = graph.vertices();
    const std::vector<Word> vertices(vertex_set.begin(), vertex_set.end());
    std::size_t best = vertices.size();
    std::vector<std::size_t> pick;
    const auto rec = [&](const auto &self, const std::size_t start) -> void {
        if (static_cast<int>(pick.size()) == r) {
            std::vector<Word> words;
            words.resize(pick.size());
            std::transform(
                pick.begin(), pick.end(), words.begin(),
                [&vertices](const std::size_t i) { return vertices[i]; });
            best = std::min(
                best, graph.external_neighbors(graph.make_set(words)).size());
            return;
        }
        for (std::size_t i = start; i < vertices.size(); ++i) {
            pick.push_back(i);
            self(self, i + 1);
            pick.pop_back();
        }
    };
    rec(rec, 0);
    return best;
}

void test_k2_profile() {
    const int cases[][2] = {{4, 2}, {5, 2}, {6, 2}, {6, 3}, {7, 3}, {8, 4}};
    for (const auto *const c : cases) {
        const int n = c[0];
        const int r = c[1];
        require(static_cast<long long>(exact_min_boundary(n, r)) ==
                    k2_formula(n, r),
                "boundary_profile_two: exact minimum vs closed form at n=" +
                    std::to_string(n) + " R=" + std::to_string(r));
    }
}

long long edge_sum(const long long n) { // E(n) = sum_{j<n} popcount(j)
    long long total = 0;
    for (long long j = 0; j < n; ++j)
        total += __builtin_popcountll(static_cast<unsigned long long>(j));
    return total;
}

// Punctured-box identity: with a1 = 2^k + u, a2 = 2^k - 1 - u,
//   d = E(2^(k+1) - 1) - (E(a1) + E(a2) + a2),
//   d + E(u) + E(u+1) = k u,   d > 0 for u >= 1,   d = 0 iff u = 0.
void test_punctured_box_identity() {
    for (int k = 2; k <= 10; ++k) {
        const long long half = 1LL << (k - 1);
        for (long long u = 0; u <= half; ++u) {
            const long long a1 = (1LL << k) + u;
            const long long a2 = (1LL << k) - 1 - u;
            const long long d = edge_sum((1LL << (k + 1)) - 1) -
                                (edge_sum(a1) + edge_sum(a2) + a2);
            require(d + edge_sum(u) + edge_sum(u + 1) == k * u,
                    "punctured box identity fails");
            require(u == 0 || d > 0, "deficit positive for u >= 1");
            require((d == 0) == (u == 0), "deficit zero iff u = 0");
        }
    }
}
} // namespace

int main() {
    try {
        test_k2_profile();
        test_punctured_box_identity();
        std::cout << "closed-form checks passed\n";
        return 0;
    } catch (const std::exception &error) {
        std::cerr << "test_closed_forms failed: " << error.what() << '\n';
        return 1;
    }
}
