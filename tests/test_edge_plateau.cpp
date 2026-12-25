// Edge plateau of A(m+3,3): lambda_g = m(m+1)(m+2) for
// m(m+1)+2 <= g+1 <= (m+1)(m+2).
//
// Upper bound: m+1 or m+2 full rows of an A(m+2,2) coset have exactly that edge
// boundary (coset_row_edge_formula).  Lower bound, for every R from m(m+1)+2 to
// half the graph N:
//  * |d_E S| >= m R (N-R) / N, since the Laplacian gap of A(n,3) is n-3 (Chen,
//    Ghorbani, Wong, Electron. J. Combin. 20(4) P22, Theorem 10).
//  * Below that, exhaustive search: a set beating the plateau at size R keeps
//  at
//    least e - floor(2e/R) edges after losing a vertex of minimum degree, so
//    only dense sets need extending, one representative per symmetry class.
#include "finite_edge.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <map>
#include <numeric>
#include <set>
#include <utility>
#include <vector>

namespace {

// Positions of the coordinates and names of the symbols may be permuted.
struct Arrangement {
    std::size_t size = 0;
    std::vector<std::vector<int>> adjacent;
    std::vector<std::vector<int>> maps;
};

Arrangement build(const int m) {
    const arrangement::finite::Graph graph(m + 3, 3);
    const auto all = graph.vertices();
    const std::vector<arrangement::finite::Word> words(all.begin(), all.end());
    std::map<arrangement::finite::Word, int> id;
    int next_id = 0;
    std::transform(words.begin(), words.end(), std::inserter(id, id.end()),
                   [&next_id](const arrangement::finite::Word &word) {
                       return std::pair<const arrangement::finite::Word, int>{
                           word, next_id++};
                   });
    Arrangement out;
    out.size = words.size();
    for (const auto &word : words) {
        out.adjacent.emplace_back();
        for (const auto &other : graph.neighbors(word))
            out.adjacent.back().push_back(id.at(other));
    }
    std::vector<int> symbols(static_cast<std::size_t>(m + 3));
    std::iota(symbols.begin(), symbols.end(), 0);
    do {
        std::vector<std::size_t> order{0, 1, 2};
        do {
            std::vector<int> map;
            for (const auto &word : words) {
                arrangement::finite::Word image;
                for (const std::size_t p : order)
                    image.push_back(symbols[static_cast<std::size_t>(word[p])]);
                map.push_back(id.at(image));
            }
            out.maps.push_back(std::move(map));
        } while (std::next_permutation(order.begin(), order.end()));
    } while (std::next_permutation(symbols.begin(), symbols.end()));
    return out;
}

using Set = std::vector<int>;

Set canonical(const Arrangement &g, const Set &set) {
    Set best;
    Set image(set.size());
    for (const auto &map : g.maps) {
        for (std::size_t i = 0; i < set.size(); ++i)
            image[i] = map[static_cast<std::size_t>(set[i])];
        std::sort(image.begin(), image.end());
        if (best.empty() || image < best)
            best = image;
    }
    return best;
}

// True when no set of size R in [first, last] has boundary below `plateau`.
bool dense_search(const Arrangement &g, const int m, const long long plateau,
                  const int first, const int last, const std::size_t limit) {
    std::vector<int> need(static_cast<std::size_t>(last) + 1, 1 << 30);
    for (int R = last; R >= 1; --R) {
        auto &here = need[static_cast<std::size_t>(R)];
        if (R >= first) // boundary 3mR - 2e < plateau
            here = std::min(here,
                            static_cast<int>((3LL * m * R - plateau) / 2 + 1));
        if (R > 1)
            need[static_cast<std::size_t>(R - 1)] =
                here - 2 * std::max(here, 0) / R;
    }
    std::map<Set, int> level{{Set{0}, 0}};
    for (int R = 2; R <= last; ++R) {
        std::map<Set, int> next;
        std::set<Set> tried;
        for (const auto &[set, edges] : level) {
            std::vector<int> inside(g.size, 0);
            for (const int v : set)
                for (const int w : g.adjacent[static_cast<std::size_t>(v)])
                    ++inside[static_cast<std::size_t>(w)];
            for (int v = 0; v < static_cast<int>(g.size); ++v) {
                const int total = edges + inside[static_cast<std::size_t>(v)];
                if (total < need[static_cast<std::size_t>(R)] ||
                    std::binary_search(set.begin(), set.end(), v))
                    continue;
                Set grown = set;
                grown.insert(std::upper_bound(grown.begin(), grown.end(), v),
                             v);
                if (!tried.insert(grown).second)
                    continue;
                if (R >= first && 3LL * m * R - 2 * total < plateau) {
                    std::cout << "counterexample at R=" << R << std::endl;
                    return false;
                }
                next.emplace(canonical(g, grown), total);
                if (next.size() > limit) {
                    std::cout << "gave up at R=" << R << std::endl;
                    return false;
                }
            }
        }
        std::cout << "  R=" << R
                  << " need=" << need[static_cast<std::size_t>(R)]
                  << " classes=" << next.size() << std::endl;
        level = std::move(next);
    }
    return true;
}

} // namespace

// Both sides connected, boundary below the plateau: m full rows and one more.
bool rises_into_plateau(const int m, const long long plateau) {
    const arrangement::finite::Graph graph(m + 3, 3);
    const auto set = arrangement::finite::coset_row_prefix(graph, m, 1);
    const auto metrics = arrangement::finite::edge_metrics(graph, set);
    const Arrangement g = build(m);
    std::map<arrangement::finite::Word, int> id;
    const auto vertices = graph.vertices();
    int next_id = 0;
    std::transform(vertices.begin(), vertices.end(),
                   std::inserter(id, id.end()),
                   [&next_id](const arrangement::finite::Word &word) {
                       return std::pair<const arrangement::finite::Word, int>{
                           word, next_id++};
                   });
    std::vector<char> inside(g.size, 0);
    for (const auto &word : set.words())
        inside[static_cast<std::size_t>(id.at(word))] = 1;
    // One search from a vertex of each side must reach all of that side.
    for (const char side : {char{0}, char{1}}) {
        const auto start = std::find(inside.begin(), inside.end(), side);
        std::vector<char> seen(g.size, 0);
        std::vector<int> queue{static_cast<int>(start - inside.begin())};
        seen[static_cast<std::size_t>(queue.front())] = 1;
        for (std::size_t head = 0; head < queue.size(); ++head)
            for (const int w :
                 g.adjacent[static_cast<std::size_t>(queue[head])])
                if (inside[static_cast<std::size_t>(w)] == side &&
                    !seen[static_cast<std::size_t>(w)]) {
                    seen[static_cast<std::size_t>(w)] = 1;
                    queue.push_back(w);
                }
        if (queue.size() != static_cast<std::size_t>(
                                std::count(inside.begin(), inside.end(), side)))
            return false;
    }
    return set.size() == static_cast<std::size_t>(m * (m + 1) + 1) &&
           static_cast<long long>(metrics.edge_boundary) < plateau;
}

int main(int argc, char **argv) {
    using arrangement::finite::coset_row_edge_formula;
    const int max_m = argc > 1 ? std::atoi(argv[1]) : 2;
    bool ok = true;
    for (int m = 1; m <= max_m; ++m) {
        const long long plateau = static_cast<long long>(m) * (m + 1) * (m + 2);
        const int total = (m + 3) * (m + 2) * (m + 1);
        ok = ok && coset_row_edge_formula(m + 3, 3, m + 1) == plateau &&
             coset_row_edge_formula(m + 3, 3, m + 2) == plateau;
        // Largest R the spectral bound leaves open.
        const int first = m * (m + 1) + 2;
        int last = first - 1;
        for (int R = first; R <= total / 2; ++R)
            if (static_cast<long long>(m) * R * (total - R) <=
                (plateau - 1) * total)
                last = R;
        std::cout << "A(" << m + 3 << ",3) plateau=" << plateau
                  << " search R=" << first << ".." << last << std::endl;
        const bool proved =
            last < first ||
            dense_search(build(m), m, plateau, first, last, 2'000'000);
        std::cout << (proved ? "  proved" : "  NOT proved") << std::endl;
        ok = ok && proved && rises_into_plateau(m, plateau);
        // Above the window every set has boundary greater than the plateau.
        const int above = (m + 1) * (m + 2) + 1;
        int top = above - 1;
        for (int R = above; R <= total / 2; ++R)
            if (static_cast<long long>(m) * R * (total - R) <= plateau * total)
                top = R;
        const bool strict =
            top < above ||
            dense_search(build(m), m, plateau + 1, above, top, 2'000'000);
        std::cout << (strict ? "  ends strict" : "  end NOT strict")
                  << std::endl;
        ok = ok && strict;
    }
    return ok ? 0 : 1;
}
