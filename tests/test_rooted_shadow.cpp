#include "finite_alphabet.hpp"

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <stdexcept>
#include <vector>

using arrangement::finite::Graph;
using arrangement::finite::Word;

namespace {
void require(bool condition, const char *message) {
    if (!condition)
        throw std::runtime_error(message);
}

std::size_t choose2(std::size_t x) { return x * (x - 1) / 2; }

// Check the exact L1-to-L2 shadow identity around the canonical root.  The
// root's L1 neighbors are cells (coordinate, replacement symbol).  Their
// second-layer degrees are (k-1)m, and two cells have a common L2 endpoint
// exactly when both row and column differ.
void check_set(const Graph &graph, const std::vector<Word> &l1,
               const std::vector<std::size_t> &selected) {
    const int k = graph.k();
    const int m = graph.n() - k;
    Word root(static_cast<std::size_t>(k));
    for (int p = 0; p < k; ++p)
        root[static_cast<std::size_t>(p)] = p;

    const auto l1Set = graph.make_set(l1);
    std::set<Word> l2;
    for (const Word &x : l1)
        for (const Word &y : graph.neighbors(x))
            if (y != root && l1Set.words().find(y) == l1Set.words().end())
                l2.insert(y);

    std::map<int, std::size_t> rowCounts, colCounts;
    std::vector<Word> chosen;
    chosen.reserve(selected.size());
    for (const std::size_t id : selected) {
        const Word &x = l1.at(id);
        int changed = -1;
        for (int p = 0; p < k; ++p)
            if (x[static_cast<std::size_t>(p)] != p)
                changed = p;
        require(changed >= 0, "L1 word has a changed coordinate");
        ++rowCounts[changed];
        ++colCounts[x[static_cast<std::size_t>(changed)]];
        chosen.push_back(x);
    }

    // Count the actual union and compare it to the incidence-minus-overlap
    // formula. A layer-two endpoint has at most two L1 predecessors, so each
    // repeated incidence is one selected pair with distinct rows and columns.
    std::map<Word, std::size_t> multiplicity;
    for (const Word &x : chosen)
        for (const Word &y : graph.neighbors(x))
            if (l2.find(y) != l2.end())
                ++multiplicity[y];
    std::size_t unionSize = 0;
    for (const auto &[word, count] : multiplicity) {
        (void)word;
        if (count > 0)
            ++unionSize;
    }
    std::size_t rowPairs = 0, colPairs = 0;
    for (const auto &[row, count] : rowCounts) {
        (void)row;
        rowPairs += choose2(count);
    }
    for (const auto &[col, count] : colCounts) {
        (void)col;
        colPairs += choose2(count);
    }
    const std::size_t d = selected.size();
    const std::size_t incidences =
        d * static_cast<std::size_t>(k - 1) * static_cast<std::size_t>(m);
    const std::size_t predicted = incidences - choose2(d) + rowPairs + colPairs;
    require(unionSize == predicted, "exact rooted L1-to-L2 shadow identity");
}

void run_case(int n, int k, bool exhaustive) {
    const Graph graph(n, k);
    Word root(static_cast<std::size_t>(k));
    for (int p = 0; p < k; ++p)
        root[static_cast<std::size_t>(p)] = p;
    const auto all = graph.neighbors(root);
    const std::vector<Word> l1(all.begin(), all.end());

    if (exhaustive) {
        const std::uint64_t count = std::uint64_t{1} << l1.size();
        for (std::uint64_t mask = 0; mask < count; ++mask) {
            std::vector<std::size_t> selected;
            for (std::size_t i = 0; i < l1.size(); ++i)
                if ((mask & (std::uint64_t{1} << i)) != 0)
                    selected.push_back(i);
            check_set(graph, l1, selected);
        }
    } else {
        // Cover all empty, singleton, pair, full, row/column-heavy, and
        // deterministic random subsets without making the release test slow.
        check_set(graph, l1, {});
        for (std::size_t i = 0; i < l1.size(); ++i) {
            check_set(graph, l1, {i});
            for (std::size_t j = i + 1; j < l1.size(); ++j)
                check_set(graph, l1, {i, j});
        }
        std::vector<std::size_t> full(l1.size());
        for (std::size_t i = 0; i < l1.size(); ++i)
            full[i] = i;
        check_set(graph, l1, full);
        std::mt19937_64 rng(0xA1054ULL + static_cast<std::uint64_t>(k));
        for (int trial = 0; trial < 5000; ++trial) {
            std::vector<std::size_t> selected;
            for (std::size_t i = 0; i < l1.size(); ++i)
                if ((rng() & 3U) == 0)
                    selected.push_back(i);
            check_set(graph, l1, selected);
        }
    }
}
} // namespace

int main() {
    try {
        run_case(5, 2, true);
        run_case(6, 3, true);
        run_case(9, 4, false);
        std::cout << "rooted L1-to-L2 shadow identity checks passed\n";
    } catch (const std::exception &error) {
        std::cerr << "test_rooted_shadow failed: " << error.what() << '\n';
        return 1;
    }
}
