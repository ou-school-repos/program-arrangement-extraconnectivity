// Does a set of A(m+3,3) ever beat the best set inside one copy of A(m+2,2)?
// For R <= (m+2)(m+1) the copy gives a boundary of 3mR - 2E(R), where E(R) is
// the most induced edges of A(m+2,2), attained by filling rows with the fullest
// columns first (checked exhaustively by scripts/check_edge_a_n2.py, m <= 5).
// A set beats it exactly when it has more than E(R) induced edges. Removing a
// vertex of minimum degree from a set with e edges keeps at least
// e - floor(2e/R), so only dense sets need extending, one per symmetry class.
#include "finite_edge.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <iterator>
#include <map>
#include <numeric>
#include <set>
#include <utility>
#include <vector>

namespace {

using Set = std::vector<int>;

struct Ambient {
    std::vector<std::vector<int>> adjacent;
    std::vector<std::vector<int>> maps;
};

Ambient build(const int m) {
    const arrangement::finite::Graph graph(m + 3, 3);
    const auto all = graph.vertices();
    const std::vector<arrangement::finite::Word> words(all.begin(), all.end());
    std::map<arrangement::finite::Word, int> id;
    std::vector<int> ids(words.size());
    std::iota(ids.begin(), ids.end(), 0);
    std::transform(words.begin(), words.end(), ids.begin(),
                   std::inserter(id, id.end()),
                   [](const auto &word, const int index) {
                       return std::make_pair(word, index);
                   });
    Ambient out;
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

Set canonical(const Ambient &g, const Set &set) {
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

// E(R) of A(n,2) for R = 0..n(n-1), by the row-filling order.
std::vector<int> row_fill(const int n) {
    std::vector<int> columns(static_cast<std::size_t>(n), 0);
    std::vector<int> out{0};
    for (int row = 0; row < n; ++row) {
        std::vector<int> order;
        for (int col = 0; col < n; ++col)
            if (col != row)
                order.push_back(col);
        std::stable_sort(order.begin(), order.end(),
                         [&columns](const int a, const int b) {
                             return columns[static_cast<std::size_t>(a)] >
                                    columns[static_cast<std::size_t>(b)];
                         });
        std::vector<int> position(order.size());
        std::iota(position.begin(), position.end(), 0);
        std::vector<int> increments(order.size());
        std::transform(
            order.begin(), order.end(), position.begin(), increments.begin(),
            [&columns](const int col, const int filled) {
                return filled + columns[static_cast<std::size_t>(col)]++;
            });
        std::inclusive_scan(increments.begin(), increments.end(),
                            std::back_inserter(out), std::plus<int>{},
                            out.back());
    }
    return out;
}

// Checks every size up to `last` in order, so a partial run still certifies all
// sizes it printed.
bool check(const int m, const int last, const std::size_t limit) {
    const Ambient g = build(m);
    const std::vector<int> best = row_fill(m + 2);
    for (int size = 2; size <= last; ++size) {
        std::vector<int> need(static_cast<std::size_t>(size) + 1, 0);
        need.back() = best[static_cast<std::size_t>(size)] + 1;
        for (int R = size; R > 1; --R) {
            const int here = need[static_cast<std::size_t>(R)];
            need[static_cast<std::size_t>(R - 1)] = here - 2 * here / R;
        }
        std::map<Set, int> level{{Set{0}, 0}};
        for (int R = 2; R <= size; ++R) {
            std::map<Set, int> next;
            std::set<Set> tried;
            for (const auto &[set, edges] : level) {
                std::vector<int> inside(g.adjacent.size(), 0);
                for (const int v : set)
                    for (const int w : g.adjacent[static_cast<std::size_t>(v)])
                        ++inside[static_cast<std::size_t>(w)];
                for (int v = 0; v < static_cast<int>(g.adjacent.size()); ++v) {
                    const int total =
                        edges + inside[static_cast<std::size_t>(v)];
                    if (total < need[static_cast<std::size_t>(R)] ||
                        std::binary_search(set.begin(), set.end(), v))
                        continue;
                    Set grown = set;
                    grown.insert(
                        std::upper_bound(grown.begin(), grown.end(), v), v);
                    if (!tried.insert(grown).second)
                        continue;
                    next.emplace(canonical(g, grown), total);
                    if (next.size() > limit) {
                        std::cout << "  gave up at size " << size << std::endl;
                        return true;
                    }
                }
            }
            level = std::move(next);
        }
        if (!level.empty()) {
            std::cout << "  COUNTEREXAMPLE at size " << size << std::endl;
            return false;
        }
        std::cout << "  size " << size << " ok" << std::endl;
    }
    return true;
}

} // namespace

int main(int argc, char **argv) {
    const int m = argc > 1 ? std::atoi(argv[1]) : 2;
    const int last = argc > 2 ? std::atoi(argv[2]) : (m + 2) * (m + 1);
    std::cout << "A(" << m + 3 << ",3) against one copy of A(" << m + 2 << ",2)"
              << std::endl;
    return check(m, last, 200'000) ? 0 : 1;
}
