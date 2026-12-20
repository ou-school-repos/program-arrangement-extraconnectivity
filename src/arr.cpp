// arr: one rerunnable tool for the finite-alphabet program.
//
//   arr shift <n> <k> <exhaustive_max_r> <random_trials> <random_max_r>
//   arr xtable <n> <k> <max_r> [--swap-stable]
//   arr star <n> <k> <a_0> ... <a_{k-1}>
//   arr coset <n> <k> <r>
//   arr common-neighbors [n k]
//   arr s11-projection <n> <k> <max_r>
//   arr split-check <n> <k> <max_r> [budget]
//
// `shift` tests the one-way symbol shift C_{b->a} (a word containing b but
// not a moves to its (a b) image unless that is occupied) on all subsets
// through exhaustive_max_r and on random larger subsets, and counts boundary
// increases, decreases and ties.
//
// `xtable` exhaustively tabulates max X(S) for each (R, Delta(S)), where
// Delta(S) = E(R) - D(S), and records whether extremal representatives are
// contained in a closed radius-one star. With --swap-stable, two extra
// columns report the largest X and open-square count over sets that are
// 1-swap local minima of |bdV S| (no single exchange S - {v} + {w} lowers it).
//
// `star` / `coset` build the closed-form candidate families, compare the brute
// force boundary with the closed form, and exit nonzero on a mismatch.
//
// `common-neighbors` reports the maximum number of common neighbors of two
// distinct vertices (any roots, both roots avoiding symbol 0, and counting
// only common neighbors that avoid symbol 0).
//
// `s11-projection` checks, over all subsets up to max_r, that whenever no word
// contains both a and b, the one-way shift never increases the root count U(S).
//
// `split-check` compares Engine::collision_split with the reference
// finite::Graph::collision_report on every subset up to max_r (capped by the
// optional budget, default 1000000), so the two independent implementations of
// the square_connected / open_square decomposition of X cannot drift apart.
//
// This is evidence/search code.  The Lean-checked definitions live in
// include/finite_alphabet.hpp and proofs/Arrangement.

#include "finite_alphabet.hpp"
#include "finite_candidates.hpp"
#include "finite_edge.hpp"
#include "finite_families.hpp"
#include "finite_slice_bound.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {

using Word = std::vector<int>;

int popcount_code(const int value) {
    int x = value;
    int count = 0;
    while (x > 0) {
        count += x & 1;
        x >>= 1;
    }
    return count;
}

int e_seq(const int size) {
    int total = 0;
    for (int i = 0; i < size; ++i)
        total += popcount_code(i);
    return total;
}

std::string word_string(const Word &word) {
    std::ostringstream out;
    for (const int symbol : word)
        out << symbol;
    return out.str();
}

class Engine {
  public:
    struct PairInfo {
        int a = 0;
        int b = 0;
        std::vector<int> swap_id;
        std::vector<bool> one_of;
    };

    Engine(const int alphabet, const int dimension)
        : n_(alphabet), k_(dimension) {
        if (n_ < 1 || k_ < 1 || k_ > n_)
            throw std::invalid_argument("require 1 <= k <= n");
        enumerate();
        const int vertices = static_cast<int>(words_.size());
        bits_ = (vertices + 63) / 64;
        lookup_.assign(static_cast<std::size_t>(power(n_, k_)), -1);
        for (int id = 0; id < vertices; ++id)
            lookup_[static_cast<std::size_t>(code_of(words_[id]))] = id;

        line_.assign(static_cast<std::size_t>(vertices * k_ * bits_), 0);
        all_neighbors_.assign(static_cast<std::size_t>(vertices * bits_), 0);
        root_code_.assign(static_cast<std::size_t>(vertices * k_), 0);
        for (int id = 0; id < vertices; ++id) {
            for (int p = 0; p < k_; ++p) {
                root_code_[static_cast<std::size_t>(id * k_ + p)] =
                    code_without(words_[id], p);
                for (int symbol = 0; symbol < n_; ++symbol) {
                    if (contains_symbol(words_[id], symbol))
                        continue;
                    Word candidate = words_[id];
                    candidate[static_cast<std::size_t>(p)] = symbol;
                    const int next =
                        lookup_[static_cast<std::size_t>(code_of(candidate))];
                    if (next < 0)
                        throw std::logic_error("neighbor not found");
                    set_bit(line_bits(id, p), next);
                    set_bit(all_bits(id), next);
                }
            }
        }

        for (int a = 0; a < n_; ++a) {
            for (int b = a + 1; b < n_; ++b) {
                PairInfo info;
                info.a = a;
                info.b = b;
                info.swap_id.resize(static_cast<std::size_t>(vertices));
                info.one_of.assign(static_cast<std::size_t>(vertices), false);
                for (int id = 0; id < vertices; ++id) {
                    Word swapped = words_[id];
                    bool has_a = false;
                    bool has_b = false;
                    for (int &symbol : swapped) {
                        if (symbol == a) {
                            symbol = b;
                            has_a = true;
                        } else if (symbol == b) {
                            symbol = a;
                            has_b = true;
                        }
                    }
                    info.one_of[static_cast<std::size_t>(id)] = has_b && !has_a;
                    info.swap_id[static_cast<std::size_t>(id)] =
                        lookup_[static_cast<std::size_t>(code_of(swapped))];
                    if (info.swap_id[static_cast<std::size_t>(id)] < 0)
                        throw std::logic_error("swapped vertex not found");
                }
                pairs_.push_back(std::move(info));
            }
        }
    }

    int n() const { return n_; }
    int k() const { return k_; }
    std::size_t vertex_count() const { return words_.size(); }
    [[maybe_unused]] int bits() const { return bits_; }
    const std::vector<Word> &words() const { return words_; }
    const std::vector<PairInfo> &pairs() const { return pairs_; }
    int vertex_id(const Word &word) const {
        const int id = lookup_.at(static_cast<std::size_t>(code_of(word)));
        if (id < 0)
            throw std::invalid_argument("word is not a vertex of this graph");
        return id;
    }

    std::size_t boundary(const std::vector<int> &selected) const {
        std::vector<std::uint64_t> mask(static_cast<std::size_t>(bits_), 0);
        for (const int id : selected)
            for (int w = 0; w < bits_; ++w)
                mask[static_cast<std::size_t>(w)] |=
                    all_neighbors_[static_cast<std::size_t>(id * bits_ + w)];
        clear_selected(mask, selected);
        return popcount(mask);
    }

    void add_neighbors_to(std::vector<std::uint64_t> &mask,
                          const int id) const {
        if (mask.size() != static_cast<std::size_t>(bits_))
            throw std::invalid_argument("neighbor mask has wrong size");
        const std::uint64_t *neighbors = all_bits(id);
        for (int w = 0; w < bits_; ++w)
            mask[static_cast<std::size_t>(w)] |=
                neighbors[static_cast<std::size_t>(w)];
    }

    static std::size_t
    boundary_from_mask(const std::vector<std::uint64_t> &mask,
                       const std::vector<int> &selected) {
        std::vector<std::uint64_t> external = mask;
        clear_selected(external, selected);
        return popcount(external);
    }

    // True iff no single exchange S - {v} + {w} has a strictly smaller
    // boundary: S is a 1-swap local minimum of |bdV S|.  The boundary is
    // maintained incrementally while each swap is tried and rolled back.
    bool swap_stable(const std::vector<int> &selected) const {
        const int vertices = static_cast<int>(words_.size());
        std::vector<int> counts(static_cast<std::size_t>(vertices), 0);
        std::vector<char> member(static_cast<std::size_t>(vertices), 0);
        for (const int id : selected)
            member[static_cast<std::size_t>(id)] = 1;
        auto each_neighbor = [&](const int id, auto &&visit) {
            for (int w = 0; w < bits_; ++w) {
                std::uint64_t word = all_bits(id)[w];
                while (word != 0) {
                    const int u = w * 64 + __builtin_ctzll(word);
                    if (u < vertices)
                        visit(u);
                    word &= word - 1;
                }
            }
        };
        for (const int id : selected)
            each_neighbor(id, [&](const int u) { ++counts[u]; });
        int current = 0;
        for (int u = 0; u < vertices; ++u)
            if (!member[static_cast<std::size_t>(u)] && counts[u] > 0)
                ++current;
        const int original = current;
        for (const int outgoing : selected) {
            each_neighbor(outgoing, [&](const int u) {
                if (--counts[u] == 0 && !member[static_cast<std::size_t>(u)])
                    --current;
            });
            member[static_cast<std::size_t>(outgoing)] = 0;
            if (counts[outgoing] > 0)
                ++current;
            auto attempt = [&](const int incoming) -> bool {
                if (counts[incoming] > 0)
                    --current;
                member[static_cast<std::size_t>(incoming)] = 1;
                each_neighbor(incoming, [&](const int u) {
                    if (counts[u]++ == 0 &&
                        !member[static_cast<std::size_t>(u)])
                        ++current;
                });
                const bool improves = current < original;
                each_neighbor(incoming, [&](const int u) {
                    if (--counts[u] == 0 &&
                        !member[static_cast<std::size_t>(u)])
                        --current;
                });
                member[static_cast<std::size_t>(incoming)] = 0;
                if (counts[incoming] > 0)
                    ++current;
                return !improves;
            };
            // Fast-fail on filling a hole: boundary vertices first, then the
            // distance-two and farther exchanges.
            for (int incoming = 0; incoming < vertices; ++incoming) {
                if (!member[static_cast<std::size_t>(incoming)] &&
                    incoming != outgoing && counts[incoming] > 0 &&
                    !attempt(incoming))
                    return false;
            }
            for (int incoming = 0; incoming < vertices; ++incoming) {
                if (!member[static_cast<std::size_t>(incoming)] &&
                    incoming != outgoing && counts[incoming] == 0 &&
                    !attempt(incoming))
                    return false;
            }
            member[static_cast<std::size_t>(outgoing)] = 1;
            if (counts[outgoing] > 0)
                --current;
            each_neighbor(outgoing, [&](const int u) {
                if (counts[u]++ == 0 && !member[static_cast<std::size_t>(u)])
                    ++current;
            });
        }
        return true;
    }

    struct Metrics {
        int defect = 0;
        int collisions = 0;
        int boundary = 0;
    };

    struct CollisionSplit {
        int square_connected = 0;
        int open_square = 0;
        int max_multiplicity = 0;
        std::string largest_fiber;
        int largest_fiber_square_connected = 0;
        int largest_fiber_open_square = 0;
    };

    Metrics metrics(const std::vector<int> &selected) const {
        std::vector<std::uint64_t> external(static_cast<std::size_t>(bits_), 0);
        int total_directional = 0;
        for (int p = 0; p < k_; ++p) {
            std::vector<std::uint64_t> part(static_cast<std::size_t>(bits_), 0);
            for (const int id : selected)
                for (int w = 0; w < bits_; ++w)
                    part[static_cast<std::size_t>(w)] |=
                        line_[static_cast<std::size_t>((id * k_ + p) * bits_ +
                                                       w)];
            clear_selected(part, selected);
            total_directional += static_cast<int>(popcount(part));
            for (int w = 0; w < bits_; ++w)
                external[static_cast<std::size_t>(w)] |=
                    part[static_cast<std::size_t>(w)];
        }
        int unique_roots = 0;
        for (int p = 0; p < k_; ++p) {
            for (std::size_t i = 0; i < selected.size(); ++i) {
                const int code =
                    root_code_[static_cast<std::size_t>(selected[i] * k_ + p)];
                const bool seen = std::any_of(
                    selected.begin(),
                    selected.begin() + static_cast<std::ptrdiff_t>(i),
                    [&](const int id) {
                        return root_code_[static_cast<std::size_t>(id * k_ +
                                                                   p)] == code;
                    });
                if (!seen)
                    ++unique_roots;
            }
        }
        Metrics result;
        result.boundary = static_cast<int>(popcount(external));
        result.collisions = total_directional - result.boundary;
        result.defect = static_cast<int>(selected.size()) * k_ - unique_roots;
        return result;
    }

    // Partition X = sum_w (mu(w)-1) by whether the alternate corner of a
    // distance-2 source pair is also selected. For each external boundary
    // vertex, choose its least incident coordinate direction as an anchor;
    // each other incident direction contributes exactly one of the mu-1
    // units. This deliberately counts X, not the larger pair sum C(mu,2).
    CollisionSplit
    collision_split(const std::vector<int> &selected,
                    const bool include_fiber_details = true) const {
        std::vector<char> present(words_.size(), 0);
        for (const int id : selected)
            present[static_cast<std::size_t>(id)] = 1;
        std::vector<char> external(words_.size(), 0);
        for (const int id : selected)
            for (int word = 0; word < static_cast<int>(words_.size()); ++word)
                if (has_bit(all_bits(id), word) &&
                    !present[static_cast<std::size_t>(word)])
                    external[static_cast<std::size_t>(word)] = 1;

        CollisionSplit result;
        std::map<std::string, std::pair<int, int>> fiber_counts;
        for (int w = 0; w < static_cast<int>(words_.size()); ++w) {
            if (!external[static_cast<std::size_t>(w)])
                continue;
            std::vector<std::vector<int>> sources(static_cast<std::size_t>(k_));
            for (int p = 0; p < k_; ++p)
                for (const int id : selected)
                    if (has_bit(line_bits_const(id, p), w))
                        sources[static_cast<std::size_t>(p)].push_back(id);
            std::vector<int> dirs;
            for (int p = 0; p < k_; ++p)
                if (!sources[static_cast<std::size_t>(p)].empty())
                    dirs.push_back(p);
            const int mu = static_cast<int>(dirs.size());
            result.max_multiplicity = std::max(result.max_multiplicity, mu);
            if (mu < 2)
                continue;
            const std::size_t direction_count = dirs.size();
            std::vector<std::vector<char>> bridge(
                direction_count, std::vector<char>(direction_count, false));
            for (std::size_t i = 0; i < direction_count; ++i)
                for (std::size_t j = i + 1; j < direction_count; ++j) {
                    for (const int u :
                         sources[static_cast<std::size_t>(dirs[i])]) {
                        for (const int v :
                             sources[static_cast<std::size_t>(dirs[j])]) {
                            Word corner = words_[w];
                            corner[static_cast<std::size_t>(dirs[i])] =
                                words_[u][static_cast<std::size_t>(dirs[i])];
                            corner[static_cast<std::size_t>(dirs[j])] =
                                words_[v][static_cast<std::size_t>(dirs[j])];
                            const int z = lookup_[static_cast<std::size_t>(
                                code_of(corner))];
                            if (z >= 0 &&
                                present[static_cast<std::size_t>(z)]) {
                                bridge[i][j] = true;
                                bridge[j][i] = true;
                                break;
                            }
                        }
                        if (bridge[i][j])
                            break;
                    }
                }
            // Select a spanning forest of the bridge graph first. Its edge
            // count is the maximum number of independent square_connected
            // units; connect the bridge components with open_square edges to
            // reach the required total mu-1 exactly.
            std::vector<std::size_t> parent(direction_count);
            std::iota(parent.begin(), parent.end(), std::size_t{0});
            auto root = [&](std::size_t x) {
                while (parent[x] != x) {
                    parent[x] = parent[parent[x]];
                    x = parent[x];
                }
                return x;
            };
            auto record_edge = [&](const std::size_t i, const std::size_t j,
                                   const bool square_connected) {
                if (include_fiber_details) {
                    std::ostringstream key;
                    key << "omit(" << dirs[i] << ',' << dirs[j] << ")=";
                    for (int p = 0; p < k_; ++p)
                        if (p != dirs[i] && p != dirs[j])
                            key << words_[w][static_cast<std::size_t>(p)];
                    auto &counts = fiber_counts[key.str()];
                    if (square_connected)
                        ++counts.first;
                    else
                        ++counts.second;
                }
                if (square_connected) {
                    ++result.square_connected;
                } else {
                    ++result.open_square;
                }
            };
            for (std::size_t i = 0; i < direction_count; ++i)
                for (std::size_t j = i + 1; j < direction_count; ++j)
                    if (bridge[i][j] && root(i) != root(j)) {
                        parent[root(i)] = root(j);
                        record_edge(i, j, true);
                    }
            for (std::size_t i = 0; i < direction_count; ++i)
                for (std::size_t j = i + 1; j < direction_count; ++j)
                    if (!bridge[i][j] && root(i) != root(j)) {
                        parent[root(i)] = root(j);
                        record_edge(i, j, false);
                    }
        }
        if (include_fiber_details) {
            int largest = -1;
            for (const auto &[fiber, counts] : fiber_counts) {
                const int total = counts.first + counts.second;
                if (total > largest) {
                    largest = total;
                    result.largest_fiber = fiber;
                    result.largest_fiber_square_connected = counts.first;
                    result.largest_fiber_open_square = counts.second;
                }
            }
        }
        return result;
    }

    // One-way shift C_{b->a}: a word containing b but not a moves to its
    // (a b) image unless that image is already selected.
    std::vector<int> shifted(const std::vector<int> &selected,
                             const std::size_t pair_index) const {
        const PairInfo &info = pairs_[pair_index];
        std::vector<char> present(words_.size(), 0);
        for (const int id : selected)
            present[static_cast<std::size_t>(id)] = 1;
        std::vector<int> result;
        result.reserve(selected.size());
        for (const int id : selected) {
            const std::size_t slot = static_cast<std::size_t>(id);
            const int image = info.swap_id[slot];
            const bool move = info.one_of[slot] &&
                              present[static_cast<std::size_t>(image)] == 0;
            result.push_back(move ? image : id);
        }
        std::sort(result.begin(), result.end());
        return result;
    }

    bool star_closed(const std::vector<int> &selected,
                     const bool anchored) const {
        for (std::size_t center = 0; center < words_.size(); ++center) {
            if (anchored &&
                std::find(selected.begin(), selected.end(),
                          static_cast<int>(center)) == selected.end())
                continue;
            bool ok = true;
            for (const int id : selected) {
                if (id == static_cast<int>(center))
                    continue;
                if (!has_bit(all_bits(static_cast<int>(center)), id)) {
                    ok = false;
                    break;
                }
            }
            if (ok)
                return true;
        }
        return false;
    }

  private:
    int n_;
    int k_;
    int bits_ = 0;
    std::vector<Word> words_;
    std::vector<int> lookup_;
    std::vector<std::uint64_t> line_;
    std::vector<std::uint64_t> all_neighbors_;
    std::vector<int> root_code_;
    std::vector<PairInfo> pairs_;

    static int power(const int base, const int exponent) {
        int result = 1;
        for (int i = 0; i < exponent; ++i)
            result *= base;
        return result;
    }

    int code_of(const Word &word) const {
        return std::accumulate(word.begin(), word.end(), 0,
                               [this](const int code, const int symbol) {
                                   return code * n_ + symbol;
                               });
    }

    int code_without(const Word &word, const int omit) const {
        int code = 0;
        for (int i = 0; i < k_; ++i)
            if (i != omit)
                code = code * n_ + word[static_cast<std::size_t>(i)];
        return code;
    }

    static bool contains_symbol(const Word &word, const int symbol) {
        return std::find(word.begin(), word.end(), symbol) != word.end();
    }

    void enumerate() {
        Word prefix;
        std::vector<bool> used(static_cast<std::size_t>(n_), false);
        enumerate_rec(prefix, used);
    }

    void enumerate_rec(Word &prefix, std::vector<bool> &used) {
        if (static_cast<int>(prefix.size()) == k_) {
            words_.push_back(prefix);
            return;
        }
        for (int symbol = 0; symbol < n_; ++symbol) {
            if (used[static_cast<std::size_t>(symbol)])
                continue;
            used[static_cast<std::size_t>(symbol)] = true;
            prefix.push_back(symbol);
            enumerate_rec(prefix, used);
            prefix.pop_back();
            used[static_cast<std::size_t>(symbol)] = false;
        }
    }

    std::uint64_t *line_bits(const int id, const int p) {
        return &line_[static_cast<std::size_t>((id * k_ + p) * bits_)];
    }

    std::uint64_t *all_bits(const int id) {
        return &all_neighbors_[static_cast<std::size_t>(id * bits_)];
    }

    const std::uint64_t *all_bits(const int id) const {
        return &all_neighbors_[static_cast<std::size_t>(id * bits_)];
    }

    const std::uint64_t *line_bits_const(const int id, const int p) const {
        return &line_[static_cast<std::size_t>((id * k_ + p) * bits_)];
    }

    static void set_bit(std::uint64_t *bits, const int index) {
        bits[index / 64] |= std::uint64_t{1}
                            << static_cast<unsigned>(index % 64);
    }

    static bool has_bit(const std::uint64_t *bits, const int index) {
        return ((bits[index / 64] >> static_cast<unsigned>(index % 64)) &
                std::uint64_t{1}) != 0;
    }

    static void clear_selected(std::vector<std::uint64_t> &mask,
                               const std::vector<int> &selected) {
        for (const int id : selected)
            mask[static_cast<std::size_t>(id / 64)] &=
                ~(std::uint64_t{1} << static_cast<unsigned>(id % 64));
    }

    static std::size_t popcount(const std::vector<std::uint64_t> &mask) {
        return std::accumulate(mask.begin(), mask.end(), std::size_t{0},
                               [](std::size_t total, const std::uint64_t word) {
                                   return total +
                                          static_cast<std::size_t>(
                                              __builtin_popcountll(word));
                               });
    }
};

void run_shift(const Engine &engine, const int exhaustive_max_r,
               const int random_trials, const int random_max_r) {
    const int vertex_count = static_cast<int>(engine.vertex_count());
    const std::size_t pair_count = engine.pairs().size();
    std::size_t total_sets = 0;
    std::size_t total_shifts = 0;
    std::size_t increases = 0;
    std::size_t decreases = 0;
    std::size_t equal = 0;
    bool found_increase = false;

    auto test_set = [&](const std::vector<int> &selected) {
        ++total_sets;
        const int before = static_cast<int>(engine.boundary(selected));
        for (std::size_t pair = 0; pair < pair_count; ++pair) {
            ++total_shifts;
            const std::vector<int> next = engine.shifted(selected, pair);
            const int after = static_cast<int>(engine.boundary(next));
            if (after > before) {
                ++increases;
                if (!found_increase) {
                    found_increase = true;
                    const auto &info = engine.pairs()[pair];
                    std::cout << "  first increase: R=" << selected.size()
                              << " pair=(" << info.a << "," << info.b
                              << ") boundary " << before << " -> " << after
                              << " set=";
                    for (const int id : selected)
                        std::cout
                            << word_string(
                                   engine.words()[static_cast<std::size_t>(id)])
                            << " ";
                    std::cout << "\n";
                }
            } else if (after < before) {
                ++decreases;
            } else {
                ++equal;
            }
        }
    };

    std::vector<int> chosen;
    for (int size = 0; size <= exhaustive_max_r && size <= vertex_count;
         ++size) {
        std::size_t before_sets = total_sets;
        auto rec = [&](auto &&self, const int begin) -> void {
            if (static_cast<int>(chosen.size()) == size) {
                test_set(chosen);
                return;
            }
            const int remaining = size - static_cast<int>(chosen.size());
            for (int id = begin; id + remaining <= vertex_count; ++id) {
                chosen.push_back(id);
                self(self, id + 1);
                chosen.pop_back();
            }
        };
        rec(rec, 0);
        std::cout << "  exhaustive R=" << size
                  << " subsets=" << (total_sets - before_sets) << "\n";
    }

    std::mt19937 rng(20261217);
    std::vector<int> all(engine.vertex_count());
    for (std::size_t i = 0; i < all.size(); ++i)
        all[i] = static_cast<int>(i);
    for (int trial = 0; trial < random_trials; ++trial) {
        const int max_size = std::min(random_max_r, vertex_count);
        const int size =
            1 + static_cast<int>(rng() % static_cast<unsigned>(max_size));
        std::shuffle(all.begin(), all.end(), rng);
        std::vector<int> selected(all.begin(), all.begin() + size);
        std::sort(selected.begin(), selected.end());
        test_set(selected);
    }
    std::cout << "shift summary A(" << engine.n() << "," << engine.k() << "): "
              << "sets=" << total_sets << " shifts=" << total_shifts
              << " increases=" << increases << " decreases=" << decreases
              << " equal=" << equal << "\n";
}

void run_xtable(const Engine &engine, const int max_r,
                const bool swap_stable_only) {
    const int vertex_count = static_cast<int>(engine.vertex_count());
    struct Entry {
        int max_x = -1;
        int square_connected_x = 0;
        int open_square_x = 0;
        int max_square_connected = 0;
        int max_open_square = 0;
        int max_mu = 0;
        std::string largest_fiber;
        int fiber_square_connected = 0;
        int fiber_open_square = 0;
        std::size_t count = 0;
        bool anchored_star = true;
        bool closed_star = true;
        int stable_max_x = -1;
        int stable_max_open = -1;
        std::vector<int> example;
    };
    std::map<std::pair<int, int>, Entry> table;
    std::size_t swap_checked = 0;
    std::size_t swap_rejected = 0;
    std::vector<int> chosen{0};
    std::vector<int> disagreement(static_cast<std::size_t>(engine.k()), 0);
    std::vector<int> outside_frequency(
        static_cast<std::size_t>(engine.n() - engine.k()), 0);
    for (int size = 1; size <= max_r && size <= vertex_count; ++size) {
        auto can_reach_canonical = [&](const int need) {
            for (int p = 0; p + 1 < engine.k(); ++p)
                if (disagreement[static_cast<std::size_t>(p)] + need <
                    disagreement[static_cast<std::size_t>(p + 1)])
                    return false;
            for (int s = 0; s + 1 < engine.n() - engine.k(); ++s)
                if (outside_frequency[static_cast<std::size_t>(s)] + need <
                    outside_frequency[static_cast<std::size_t>(s + 1)])
                    return false;
            return true;
        };
        auto rec = [&](auto &&self, const int begin) -> void {
            if (static_cast<int>(chosen.size()) == size) {
                const auto metrics = engine.metrics(chosen);
                const int delta = e_seq(size) - metrics.defect;
                if (delta < 0)
                    throw std::logic_error("negative Delta: D > E(R)");
                Entry &entry = table[{size, delta}];
                const bool new_max_x = metrics.collisions > entry.max_x;
                // The split components are each at most X, while every
                // multiplicity satisfies mu <= min(k, X + 1). Skip the
                // expensive per-vertex split unless one of those maxima can
                // improve.
                const bool inspect_split =
                    new_max_x ||
                    metrics.collisions > entry.max_square_connected ||
                    metrics.collisions > entry.max_open_square ||
                    std::min(engine.k(), metrics.collisions + 1) > entry.max_mu;
                if (inspect_split || swap_stable_only) {
                    const auto split =
                        engine.collision_split(chosen, new_max_x);
                    // Lazy filter: the 1-swap neighbourhood is only searched
                    // when a set could improve the stable columns.
                    if (swap_stable_only &&
                        (split.open_square > entry.stable_max_open ||
                         metrics.collisions > entry.stable_max_x)) {
                        ++swap_checked;
                        if (engine.swap_stable(chosen)) {
                            entry.stable_max_x = std::max(entry.stable_max_x,
                                                          metrics.collisions);
                            entry.stable_max_open = std::max(
                                entry.stable_max_open, split.open_square);
                        } else {
                            ++swap_rejected;
                        }
                    }
                    if (inspect_split) {
                        if (split.square_connected + split.open_square !=
                            metrics.collisions)
                            throw std::logic_error(
                                "square_connected/open_square "
                                "split does not sum to X");
                        entry.max_square_connected = std::max(
                            entry.max_square_connected, split.square_connected);
                        entry.max_open_square =
                            std::max(entry.max_open_square, split.open_square);
                        entry.max_mu =
                            std::max(entry.max_mu, split.max_multiplicity);
                        if (new_max_x) {
                            entry.square_connected_x = split.square_connected;
                            entry.open_square_x = split.open_square;
                            entry.largest_fiber = split.largest_fiber;
                            entry.fiber_square_connected =
                                split.largest_fiber_square_connected;
                            entry.fiber_open_square =
                                split.largest_fiber_open_square;
                            entry.count = 1;
                            entry.anchored_star =
                                engine.star_closed(chosen, true);
                            entry.closed_star =
                                engine.star_closed(chosen, false);
                            entry.example = chosen;
                        }
                    }
                }
                if (new_max_x) {
                    entry.max_x = metrics.collisions;
                } else if (metrics.collisions == entry.max_x) {
                    ++entry.count;
                    if (entry.anchored_star &&
                        !engine.star_closed(chosen, true))
                        entry.anchored_star = false;
                    if (entry.closed_star && !engine.star_closed(chosen, false))
                        entry.closed_star = false;
                }
                return;
            }
            const int remaining = size - static_cast<int>(chosen.size());
            for (int id = begin; id + remaining <= vertex_count; ++id) {
                const Word &word = engine.words()[static_cast<std::size_t>(id)];
                for (int p = 0; p < engine.k(); ++p)
                    if (word[static_cast<std::size_t>(p)] != p)
                        ++disagreement[static_cast<std::size_t>(p)];
                for (int p = 0; p < engine.k(); ++p) {
                    const int symbol = word[static_cast<std::size_t>(p)];
                    if (symbol >= engine.k())
                        ++outside_frequency[static_cast<std::size_t>(
                            symbol - engine.k())];
                }
                chosen.push_back(id);
                if (can_reach_canonical(remaining - 1))
                    self(self, id + 1);
                chosen.pop_back();
                for (int p = 0; p < engine.k(); ++p)
                    if (word[static_cast<std::size_t>(p)] != p)
                        --disagreement[static_cast<std::size_t>(p)];
                for (int p = 0; p < engine.k(); ++p) {
                    const int symbol = word[static_cast<std::size_t>(p)];
                    if (symbol >= engine.k())
                        --outside_frequency[static_cast<std::size_t>(
                            symbol - engine.k())];
                }
            }
        };
        if (size == 1) {
            const auto metrics = engine.metrics(chosen);
            const auto split = engine.collision_split(chosen);
            Entry &entry = table[{1, e_seq(1) - metrics.defect}];
            entry.max_x = metrics.collisions;
            entry.square_connected_x = split.square_connected;
            entry.open_square_x = split.open_square;
            entry.count = 1;
            entry.example = chosen;
            entry.anchored_star = true;
            entry.closed_star = true;
            entry.max_mu = split.max_multiplicity;
            entry.stable_max_x = metrics.collisions;
            entry.stable_max_open = split.open_square;
        } else {
            rec(rec, 1);
        }
        std::cout << "  enumerated R=" << size << "\n";
    }
    std::cout << "xtable A(" << engine.n() << "," << engine.k() << ")\n";
    std::cout << "R delta maxX square_connected_at_maxX open_square_at_maxX "
                 "maxSquareConnected maxOpenSquare maxMu fiber "
                 "fiberSquareConnected fiberOpenSquare canonicalCount "
                 "anchored_star closed_star ";
    if (swap_stable_only)
        std::cout << "stableMaxX stableMaxOpen ";
    std::cout << "example\n";
    for (const auto &[key, entry] : table) {
        std::cout << key.first << " " << key.second << " " << entry.max_x << " "
                  << entry.square_connected_x << " " << entry.open_square_x
                  << " " << entry.max_square_connected << " "
                  << entry.max_open_square << " " << entry.max_mu << " "
                  << entry.largest_fiber << " " << entry.fiber_square_connected
                  << " " << entry.fiber_open_square << " " << entry.count << " "
                  << (entry.anchored_star ? "yes" : "no") << " "
                  << (entry.closed_star ? "yes" : "no") << " ";
        if (swap_stable_only)
            std::cout << entry.stable_max_x << " " << entry.stable_max_open
                      << " ";
        for (const int id : entry.example)
            std::cout << word_string(
                             engine.words()[static_cast<std::size_t>(id)])
                      << ",";
        std::cout << "\n";
    }
    if (swap_stable_only)
        std::cout << "swap-stable filter: checked=" << swap_checked
                  << " rejected=" << swap_rejected << "\n";
    // Collision-defect slack: for each R, max over Delta of X - slope*Delta.
    // slope = m+1 is the boundary-lower-bound slope (|N| = base + (m+1)D - X);
    // slope = m is shown for comparison.
    const int m = engine.n() - engine.k();
    std::cout << "slack R max(X-(m+1)Delta) max(X-m*Delta)\n";
    std::map<int, std::array<int, 2>> slack;
    for (const auto &[key, entry] : table) {
        auto [it, fresh] = slack.try_emplace(
            key.first, std::array<int, 2>{std::numeric_limits<int>::min(),
                                          std::numeric_limits<int>::min()});
        it->second[0] =
            std::max(it->second[0], entry.max_x - (m + 1) * key.second);
        it->second[1] = std::max(it->second[1], entry.max_x - m * key.second);
        (void)fresh;
    }
    for (const auto &[R, v] : slack)
        std::cout << "slack " << R << " " << v[0] << " " << v[1] << "\n";
}

} // namespace

namespace {
using arrangement::finite::Graph;
using arrangement::finite::VertexSet;
using arrangement::finite::Word;

// split-check: compare the Engine's per-vertex split with the reference
// finite::Graph::collision_report on every subset of size <= max_r, up to
// `budget` subsets in lexicographic order.  Both implement the same
// square_connected / open_square decomposition of X over different data
// structures (word ids and lines vs. words), so they must agree exactly; a
// mismatch throws and exits nonzero.
void run_split_check(const Engine &engine, const int max_r,
                     const std::uint64_t budget) {
    const Graph graph(engine.n(), engine.k());
    const auto &all = engine.words();
    std::vector<int> chosen;
    std::uint64_t compared = 0;
    bool exhausted = true;
    auto rec = [&](auto &&self, const int begin) -> void {
        if (compared >= budget) {
            exhausted = false;
            return;
        }
        if (!chosen.empty()) {
            std::vector<Word> selected;
            selected.reserve(chosen.size());
            std::transform(chosen.begin(), chosen.end(),
                           std::back_inserter(selected), [&all](const int id) {
                               return all[static_cast<std::size_t>(id)];
                           });
            const auto split = engine.collision_split(chosen, false);
            const auto report =
                graph.collision_report(graph.make_set(selected));
            if (static_cast<std::size_t>(split.square_connected) !=
                    report.square_connected_collisions ||
                static_cast<std::size_t>(split.open_square) !=
                    report.open_square_collisions)
                throw std::logic_error(
                    "split mismatch at R=" + std::to_string(chosen.size()) +
                    ": engine " + std::to_string(split.square_connected) + "/" +
                    std::to_string(split.open_square) + " vs reference " +
                    std::to_string(report.square_connected_collisions) + "/" +
                    std::to_string(report.open_square_collisions));
            ++compared;
        }
        if (static_cast<int>(chosen.size()) >= max_r)
            return;
        for (int id = begin; id < static_cast<int>(all.size()); ++id) {
            chosen.push_back(id);
            self(self, id + 1);
            chosen.pop_back();
            if (!exhausted)
                return;
        }
    };
    rec(rec, 0);
    std::cout << "split-check A(" << engine.n() << "," << engine.k()
              << ") R<=" << max_r << ": compared " << compared << " subsets"
              << (exhausted ? "" : " (budget reached)") << "\n";
}

int run_star(const int n, const int k, const std::vector<int> &a) {
    const Graph graph(n, k);
    const auto built = arrangement::finite::partial_star(graph, a);
    const auto f = arrangement::finite::star_formula(n, k, a, built);
    const auto metrics = graph.metrics(built.set);
    std::cout << "star A(" << n << "," << k << ") R=" << metrics.size
              << " X=" << metrics.cross_collisions
              << " boundary=" << metrics.external_boundary
              << " | formula R=" << f.size << " X=" << f.cross_collisions
              << " boundary=" << f.boundary << "\n";
    const bool ok =
        static_cast<long long>(metrics.size) == f.size &&
        static_cast<long long>(metrics.cross_collisions) ==
            f.cross_collisions &&
        static_cast<long long>(metrics.external_boundary) == f.boundary;
    std::cout << (ok ? "OK" : "MISMATCH") << "\n";
    return ok ? 0 : 1;
}

int run_coset(const int n, const int k, const int r) {
    const Graph graph(n, k);
    const auto set = arrangement::finite::coset_family(graph, r);
    const auto metrics = graph.metrics(set);
    const std::size_t formula =
        static_cast<std::size_t>((k - r) * (n - k)) * set.size();
    std::cout << "coset A(" << n << "," << k << ") r=" << r
              << " R=" << metrics.size << " X=" << metrics.cross_collisions
              << " boundary=" << metrics.external_boundary
              << " formula=" << formula << "\n";
    const bool ok =
        metrics.cross_collisions == 0 && metrics.external_boundary == formula;
    std::cout << (ok ? "OK" : "MISMATCH") << "\n";
    return ok ? 0 : 1;
}

void run_common_neighbors(const int n, const int k) {
    const Graph graph(n, k);
    const auto all = graph.vertices();
    const auto best = [&](const bool avoid0, const bool nbr_avoid0) {
        Word u(static_cast<std::size_t>(k));
        for (int i = 0; i < k; ++i)
            u[static_cast<std::size_t>(i)] = avoid0 ? i + 1 : i;
        const auto nu = graph.neighbors(u);
        std::size_t best_count = 0;
        for (const Word &v : all) {
            if (v == u)
                continue;
            if (avoid0 && std::find(v.begin(), v.end(), 0) != v.end())
                continue;
            std::size_t count = 0;
            for (const Word &w : graph.neighbors(v)) {
                if (nu.find(w) == nu.end())
                    continue;
                if (nbr_avoid0 && std::find(w.begin(), w.end(), 0) != w.end())
                    continue;
                ++count;
            }
            best_count = std::max(best_count, count);
        }
        return best_count;
    };
    std::cout << "max common nbrs, any roots: " << best(false, false) << "\n"
              << "max common nbrs, both roots avoid 0: " << best(true, false)
              << "\n"
              << "max common nbrs avoiding 0, both roots avoid 0: "
              << best(true, true) << "\n";
}

std::size_t root_sum(const Graph &graph, const VertexSet &set) {
    std::size_t total = 0;
    for (int p = 0; p < graph.k(); ++p)
        total += graph.unique_roots(set, p);
    return total;
}

std::vector<int> ids_of(const Engine &engine, const VertexSet &set) {
    std::vector<int> ids;
    ids.resize(set.size());
    std::transform(
        set.words().begin(), set.words().end(), ids.begin(),
        [&engine](const Word &word) { return engine.vertex_id(word); });
    std::sort(ids.begin(), ids.end());
    return ids;
}

// Candidate-only upper bounds (no exhaustive scan, so no subset cap): the
// least boundary of each remaining family per volume.
void run_candidate_upper(const int n, const int k, const int max_r) {
    if (max_r < 1)
        throw std::invalid_argument("upper max_r must be positive");
    // No Engine here: it preallocates O(|V|^2 k / 64) words (tens of GB for
    // A(11,6)); candidate sets are tiny, so count their boundary directly.
    const Graph graph(n, k);
    int symbol_bits = 1;
    while ((1 << symbol_bits) < n && symbol_bits < 31)
        ++symbol_bits;
    const bool packed = n <= 64 && symbol_bits * k <= 64;
    const auto direct_boundary = [&](const std::vector<Word> &words) {
        if (!packed)
            return graph.external_neighbors(graph.make_set(words)).size();
        const unsigned int width = static_cast<unsigned int>(symbol_bits);
        const std::uint64_t field = (std::uint64_t{1} << width) - 1;
        std::vector<std::uint64_t> inside;
        inside.reserve(words.size());
        std::vector<std::uint64_t> neighbors;
        neighbors.reserve(words.size() * static_cast<std::size_t>(k) *
                          static_cast<std::size_t>(n - k));
        for (const Word &word : words) {
            std::uint64_t code = 0;
            std::vector<bool> used(static_cast<std::size_t>(n), false);
            for (int p = 0; p < k; ++p) {
                const unsigned int shift =
                    static_cast<unsigned int>(p * symbol_bits);
                const int symbol = word[static_cast<std::size_t>(p)];
                code |= static_cast<std::uint64_t>(symbol) << shift;
                used[static_cast<std::size_t>(symbol)] = true;
            }
            inside.push_back(code);
            for (int p = 0; p < k; ++p) {
                const unsigned int shift =
                    static_cast<unsigned int>(p * symbol_bits);
                const std::uint64_t clear = ~(field << shift);
                for (int symbol = 0; symbol < n; ++symbol) {
                    if (used[static_cast<std::size_t>(symbol)])
                        continue;
                    neighbors.push_back(
                        (code & clear) |
                        (static_cast<std::uint64_t>(symbol) << shift));
                }
            }
        }
        std::sort(inside.begin(), inside.end());
        std::sort(neighbors.begin(), neighbors.end());
        const auto end = std::unique(neighbors.begin(), neighbors.end());
        const auto count = static_cast<std::size_t>(std::count_if(
            neighbors.begin(), end, [&](const std::uint64_t value) {
                return !std::binary_search(inside.begin(), inside.end(), value);
            }));
        return count;
    };
    constexpr int kInf = std::numeric_limits<int>::max();
    std::array<std::vector<int>, arrangement::finite::kFamilyCount> best;
    for (auto &row : best)
        row.assign(static_cast<std::size_t>(max_r) + 1, kInf);
    // Progress goes to stderr so the table on stdout stays machine-readable.
    constexpr std::uint64_t kProgressEvery = 20'000;
    std::uint64_t seen = 0;
    const auto started = std::chrono::steady_clock::now();
    arrangement::finite::enumerate_candidates(
        graph, max_r,
        [&](const arrangement::finite::Family family,
            const std::vector<Word> &words) {
            if (++seen % kProgressEvery == 0) {
                const auto secs =
                    std::chrono::duration_cast<std::chrono::seconds>(
                        std::chrono::steady_clock::now() - started)
                        .count();
                std::cerr << "upper A(" << n << "," << k << "): " << seen
                          << " candidates, family="
                          << arrangement::finite::family_name(family)
                          << ", last R=" << words.size() << ", " << secs
                          << "s\n";
            }
            const int R = static_cast<int>(words.size());
            if (R < 1 || R > max_r)
                return;
            auto &cell = best[static_cast<std::size_t>(family)]
                             [static_cast<std::size_t>(R)];
            cell = std::min(cell, static_cast<int>(direct_boundary(words)));
        });
    const auto show = [](const int x) {
        return x == kInf ? std::string("-") : std::to_string(x);
    };
    std::cout << "candidate upper bounds A(" << n << "," << k << ")\nR";
    for (std::size_t f = 0; f < best.size(); ++f)
        std::cout << " "
                  << arrangement::finite::family_name(
                         static_cast<arrangement::finite::Family>(f));
    std::cout << " best folded_vs_rest\n";
    using arrangement::finite::Family;
    for (int R = 1; R <= max_r; ++R) {
        int overall = kInf;
        int rest = kInf;
        std::cout << R;
        for (std::size_t f = 0; f < best.size(); ++f) {
            const int value = best[f][static_cast<std::size_t>(R)];
            std::cout << " " << show(value);
            overall = std::min(overall, value);
            if (f != static_cast<std::size_t>(Family::Folded) &&
                f != static_cast<std::size_t>(Family::FoldedCube))
                rest = std::min(rest, value);
        }
        const int folded =
            std::min(best[static_cast<std::size_t>(Family::Folded)]
                         [static_cast<std::size_t>(R)],
                     best[static_cast<std::size_t>(Family::FoldedCube)]
                         [static_cast<std::size_t>(R)]);
        std::cout << " " << show(overall) << " "
                  << (folded == kInf   ? "n/a"
                      : folded < rest  ? "better"
                      : folded == rest ? "equal"
                                       : "worse")
                  << "\n";
    }
}

// Slice lower bound against the best explicit candidate, for k = 3.
void run_slice_three(const int n, const int max_r) {
    const Graph graph(n, 3);
    std::vector<std::size_t> upper(static_cast<std::size_t>(max_r) + 1,
                                   std::numeric_limits<std::size_t>::max());
    arrangement::finite::enumerate_candidates(
        graph, max_r,
        [&](const arrangement::finite::Family, const std::vector<Word> &words) {
            const std::size_t R = words.size();
            if (R < 1 || R > static_cast<std::size_t>(max_r))
                return;
            upper[R] = std::min(
                upper[R],
                graph.external_neighbors(graph.make_set(words)).size());
        });
    std::cout << "A(" << n << ",3)\nR lower upper gap\n";
    for (int R = 1; R <= max_r; ++R) {
        const long long lower =
            arrangement::finite::slice_bound_three_projected(n, R);
        const auto best =
            static_cast<long long>(upper[static_cast<std::size_t>(R)]);
        std::cout << R << " " << lower << " " << best << " " << best - lower
                  << "\n";
    }
}

// lines: every set S is a line (m+1)U - KR - X in m = n - k, usable once the
// alphabet holds the symbols S uses (X does not change when unused symbols are
// added).  For each volume, print which candidate shape is least on each range
// of m.  This is a candidate envelope, an upper bound on the true profile.
void run_lines(const int n, const int k, const int max_r) {
    if (max_r < 1)
        throw std::invalid_argument("lines max_r must be positive");
    const Graph graph(n, k);
    const Engine engine(n, k);
    struct Shape {
        int X = -1;
        int square_connected = 0;
        int open_square = 0;
        std::string family;
    };
    // Keyed by (m from which the shape exists, U): keep the largest X.
    std::vector<std::map<std::pair<int, int>, Shape>> shapes(
        static_cast<std::size_t>(max_r) + 1);
    arrangement::finite::enumerate_candidates(
        graph, max_r,
        [&](const arrangement::finite::Family family,
            const std::vector<Word> &words) {
            const int R = static_cast<int>(words.size());
            if (R < 1 || R > max_r)
                return;
            std::vector<char> used(static_cast<std::size_t>(n), 0);
            for (const Word &word : words)
                for (const auto symbol : word)
                    used[static_cast<std::size_t>(symbol)] = 1;
            const int symbols =
                static_cast<int>(std::count(used.begin(), used.end(), 1));
            const auto ids = ids_of(engine, graph.make_set(words));
            const auto metrics = engine.metrics(ids);
            const int U = k * R - metrics.defect;
            Shape &shape = shapes[static_cast<std::size_t>(R)]
                                 [{std::max(1, symbols - k), U}];
            if (metrics.collisions <= shape.X)
                return;
            const auto boundary = static_cast<long long>(engine.boundary(ids));
            if (boundary != static_cast<long long>(n - k + 1) * U -
                                static_cast<long long>(k) * R -
                                metrics.collisions)
                throw std::logic_error("lines: score identity failed");
            const auto split = engine.collision_split(ids);
            shape = {metrics.collisions, split.square_connected,
                     split.open_square,
                     arrangement::finite::family_name(family)};
        });

    std::cout << "candidate lines from A(" << n << "," << k
              << "): boundary = (m+1)U - " << k
              << "R - X\nR m_from m_to U X square open family\n";
    for (int R = 1; R <= max_r; ++R) {
        const auto &row = shapes[static_cast<std::size_t>(R)];
        if (row.empty())
            continue;
        // Past every crossing and every activation the winner has least U.
        int last = 1;
        for (const auto &[key, shape] : row)
            last = std::max(
                {last, key.first, static_cast<int>(k * R) + shape.X + 1});
        int from = 0;
        std::pair<int, int> held{0, 0};
        const Shape *winner = nullptr;
        const auto flush = [&](const int to) {
            if (winner == nullptr)
                return;
            std::cout << R << " " << from << " "
                      << (to < 0 ? std::string("inf") : std::to_string(to))
                      << " " << held.second << " " << winner->X << " "
                      << winner->square_connected << " " << winner->open_square
                      << " " << winner->family << "\n";
        };
        for (int m = 1; m <= last; ++m) {
            const Shape *best = nullptr;
            std::pair<int, int> at{0, 0};
            long long value = 0;
            for (const auto &[key, shape] : row) {
                if (key.first > m)
                    continue;
                const long long line =
                    static_cast<long long>(m + 1) * key.second - shape.X;
                // Ties go to the smaller slope, which wins later.
                if (best == nullptr || line < value ||
                    (line == value && key.second < at.second)) {
                    best = &shape;
                    at = key;
                    value = line;
                }
            }
            if (best == nullptr)
                continue;
            if (winner != nullptr && at.second == held.second &&
                best->X == winner->X)
                continue;
            flush(m - 1);
            winner = best;
            held = at;
            from = m;
        }
        flush(-1);
    }
}

void run_regime_scan(const int n, const int k, const int max_r) {
    if (max_r < 1)
        throw std::invalid_argument("regime max_r must be positive");
    const Graph graph(n, k);
    const Engine engine(n, k);
    const auto vertex_set = graph.vertices();
    const std::vector<Word> vertices(vertex_set.begin(), vertex_set.end());
    long double total_subsets = 0;
    long double choose = 1;
    for (int r = 1; r <= max_r && r <= static_cast<int>(vertices.size()); ++r) {
        if (r > 1)
            choose *=
                static_cast<long double>(vertices.size() - r + 1) / (r - 1);
        total_subsets += choose;
    }
    constexpr std::uint64_t kLeafCap = 60'000'000;
    std::uint64_t evaluated_leaves = 0;

    // best[f][R]: least boundary over the candidates of family f and size R.
    constexpr int kInf = std::numeric_limits<int>::max();
    std::array<std::vector<int>, arrangement::finite::kFamilyCount> best;
    for (auto &row : best)
        row.assign(static_cast<std::size_t>(max_r) + 1, kInf);
    arrangement::finite::enumerate_candidates(
        graph, max_r,
        [&](const arrangement::finite::Family family,
            const std::vector<Word> &words) {
            const int R = static_cast<int>(words.size());
            if (R < 1 || R > max_r)
                return;
            auto &cell = best[static_cast<std::size_t>(family)]
                             [static_cast<std::size_t>(R)];
            const auto candidate = graph.make_set(words);
            const int boundary =
                static_cast<int>(engine.boundary(ids_of(engine, candidate)));
            cell = std::min(cell, boundary);
            // Complement closure: S = V - T - N(T) has |N(S)| <= |N(T)|.
            const int rest = static_cast<int>(vertices.size()) - R - boundary;
            if (rest < 1 || rest > max_r)
                return;
            const std::vector<Word> remaining =
                arrangement::finite::complement_closure(graph, vertices, words);
            auto &comp = best[static_cast<std::size_t>(
                arrangement::finite::Family::Complement)][remaining.size()];
            comp = std::min(comp, static_cast<int>(engine.boundary(ids_of(
                                      engine, graph.make_set(remaining)))));
        });
    using arrangement::finite::Family;
    const auto family_best = [&](const Family family, const int R) {
        return best[static_cast<std::size_t>(family)]
                   [static_cast<std::size_t>(R)];
    };

    const auto show = [](const int x) {
        return x == std::numeric_limits<int>::max() ? std::string("-")
                                                    : std::to_string(x);
    };

    std::cout << "exact candidate-envelope scan A(" << n << "," << k
              << "), raw vertex-pinned subset upper bound="
              << static_cast<std::uint64_t>(total_subsets)
              << "\nR exact Hamming box folded star hybrid coset harperball "
                 "envelope gap\n";
    for (int R = 1; R <= max_r && R <= static_cast<int>(vertices.size()); ++R) {
        const int hamming = family_best(Family::Hamming, R);
        const int box = family_best(Family::Box, R);
        const int folded = std::min(family_best(Family::Folded, R),
                                    family_best(Family::FoldedCube, R));
        const int star = family_best(Family::Star, R);
        const int hybrid = family_best(Family::Hybrid, R);
        const int coset = std::min(family_best(Family::Coset, R),
                                   family_best(Family::CosetPrefix, R));
        const int harperball = family_best(Family::HarperBall, R);
        const int complement = family_best(Family::Complement, R);
        const int envelope = std::min({hamming, box, folded, star, hybrid,
                                       coset, harperball, complement});
        int exact = envelope < kInf ? envelope + 1 : kInf;
        // Symbol relabelling acts transitively on vertices, so every nonempty
        // R-set has an isomorphic representative containing vertex id 0.
        std::vector<int> witness{0};
        std::vector<int> chosen{0};
        const std::size_t bit_words = static_cast<std::size_t>(engine.bits());
        std::vector<std::vector<std::uint64_t>> neighbors_by_depth(
            static_cast<std::size_t>(R) + 1,
            std::vector<std::uint64_t>(bit_words, 0));
        engine.add_neighbors_to(neighbors_by_depth[1], 0);
        std::vector<int> disagreement(static_cast<std::size_t>(k), 0);
        std::vector<int> outside_frequency(static_cast<std::size_t>(n - k), 0);
        const auto can_reach_canonical = [&](const int need) {
            for (int p = 0; p + 1 < k; ++p)
                if (disagreement[static_cast<std::size_t>(p)] + need <
                    disagreement[static_cast<std::size_t>(p + 1)])
                    return false;
            for (int s = 0; s + 1 < n - k; ++s)
                if (outside_frequency[static_cast<std::size_t>(s)] + need <
                    outside_frequency[static_cast<std::size_t>(s + 1)])
                    return false;
            return true;
        };
        auto rec = [&](auto &&self, const int begin) -> void {
            const int depth = static_cast<int>(chosen.size());
            const int need = R - depth;
            const int current_boundary =
                static_cast<int>(engine.boundary_from_mask(
                    neighbors_by_depth[static_cast<std::size_t>(depth)],
                    chosen));
            if (need == 0) {
                if (++evaluated_leaves > kLeafCap)
                    throw std::invalid_argument(
                        "exact regime scan exceeded 60 million canonical "
                        "leaves; lower max_r");
                if (current_boundary < exact) {
                    exact = current_boundary;
                    witness = chosen;
                }
                return;
            }
            if (exact < kInf && current_boundary >= need &&
                current_boundary - need >= exact)
                return;
            for (int id = begin; id + need <= static_cast<int>(vertices.size());
                 ++id) {
                const Word &selected_word =
                    engine.words()[static_cast<std::size_t>(id)];
                for (int p = 0; p < k; ++p)
                    if (selected_word[static_cast<std::size_t>(p)] != p)
                        ++disagreement[static_cast<std::size_t>(p)];
                for (int p = 0; p < k; ++p) {
                    const int symbol =
                        selected_word[static_cast<std::size_t>(p)];
                    if (symbol >= k)
                        ++outside_frequency[static_cast<std::size_t>(symbol -
                                                                     k)];
                }
                chosen.push_back(id);
                const int child_depth = depth + 1;
                auto &child_neighbors =
                    neighbors_by_depth[static_cast<std::size_t>(child_depth)];
                child_neighbors =
                    neighbors_by_depth[static_cast<std::size_t>(depth)];
                engine.add_neighbors_to(child_neighbors, id);
                if (can_reach_canonical(need - 1))
                    self(self, id + 1);
                chosen.pop_back();
                for (int p = 0; p < k; ++p)
                    if (selected_word[static_cast<std::size_t>(p)] != p)
                        --disagreement[static_cast<std::size_t>(p)];
                for (int p = 0; p < k; ++p) {
                    const int symbol =
                        selected_word[static_cast<std::size_t>(p)];
                    if (symbol >= k)
                        --outside_frequency[static_cast<std::size_t>(symbol -
                                                                     k)];
                }
            }
        };
        rec(rec, 1);

        std::cout << R << " " << exact << " " << show(hamming) << " "
                  << show(box) << " " << show(folded) << " " << show(star)
                  << " " << show(hybrid) << " " << show(coset) << " "
                  << show(harperball) << " " << show(envelope) << " ";
        if (envelope == std::numeric_limits<int>::max())
            std::cout << "-\n";
        else {
            const int gap = envelope - exact;
            std::cout << gap;
            if (gap > 0) {
                std::cout << " witness=";
                for (const int id : witness)
                    std::cout
                        << word_string(
                               engine.words()[static_cast<std::size_t>(id)])
                        << ",";
            }
            std::cout << "\n";
        }
    }
    std::cout << "canonical exact leaves evaluated=" << evaluated_leaves
              << "\n";
}

int run_s11_projection(const int n, const int k, const int max_r) {
    const Graph graph(n, k);
    const auto vertex_set = graph.vertices();
    const std::vector<Word> vertices(vertex_set.begin(), vertex_set.end());
    std::size_t checked = 0;
    std::size_t s11_free = 0;
    std::size_t u_increases = 0;
    std::size_t boundary_increases = 0;
    std::vector<std::size_t> pick;
    const std::size_t v = vertices.size();
    const auto examine = [&]() {
        std::vector<Word> words;
        words.reserve(pick.size());
        std::transform(
            pick.begin(), pick.end(), std::back_inserter(words),
            [&vertices](const std::size_t i) { return vertices[i]; });
        const auto set = graph.make_set(words);
        ++checked;
        for (int a = 0; a < n; ++a) {
            for (int b = 0; b < n; ++b) {
                if (a == b)
                    continue;
                bool both = false;
                for (const Word &w : words)
                    both =
                        both || (std::find(w.begin(), w.end(), a) != w.end() &&
                                 std::find(w.begin(), w.end(), b) != w.end());
                if (both)
                    continue;
                ++s11_free;
                const auto shifted = graph.symbol_shift(set, a, b);
                if (root_sum(graph, shifted) > root_sum(graph, set))
                    ++u_increases;
                if (graph.external_neighbors(shifted).size() >
                    graph.external_neighbors(set).size())
                    ++boundary_increases;
            }
        }
    };
    std::function<void(std::size_t)> rec = [&](const std::size_t start) {
        if (!pick.empty())
            examine();
        if (static_cast<int>(pick.size()) == max_r)
            return;
        for (std::size_t i = start; i < v; ++i) {
            pick.push_back(i);
            rec(i + 1);
            pick.pop_back();
        }
    };
    rec(0);
    std::cout << "s11-projection A(" << n << "," << k << ") subsets<=" << max_r
              << ": checked=" << checked << " s11-free shifts=" << s11_free
              << " U-increases=" << u_increases
              << " boundary-increases=" << boundary_increases << "\n";
    return u_increases == 0 ? 0 : 1;
}
} // namespace

// Exact edge profile Theta, lambda_h and lambda^(h) on a small A(n,k).
// Fibers of the Young-subgroup quotient A(n,k) -> {0,1}^k, x_p = 1 iff the
// symbol in position p is at least j.  Each fiber is A(j,k-i) x A(n-j,i).
void run_quotient(const int n, const int k, const int j) {
    if (k < 1 || k > 20 || n <= k || j < 0 || j > n)
        throw std::invalid_argument("quotient expects 1 <= k < n, 0 <= j <= n");
    const arrangement::finite::Graph graph(n, k);
    std::vector<long long> size(std::size_t{1} << k, 0);
    for (const auto &word : graph.vertices()) {
        std::size_t x = 0;
        for (std::size_t p = 0; p < static_cast<std::size_t>(k); ++p)
            x |= static_cast<std::size_t>(word[p] >= j) << p;
        ++size[x];
    }
    const auto falling = [](const int a, const int b) {
        long long value = 1;
        for (int t = 0; t < b; ++t)
            value *= std::max(a - t, 0);
        return value;
    };
    std::cout << "x weight fiber\n";
    for (std::size_t x = 0; x < size.size(); ++x) {
        int weight = 0;
        for (std::size_t p = 0; p < static_cast<std::size_t>(k); ++p)
            weight += static_cast<int>((x >> p) & 1U);
        if (size[x] != falling(j, k - weight) * falling(n - j, weight))
            throw std::logic_error("quotient fiber size mismatch");
        std::cout << x << ' ' << weight << ' ' << size[x] << '\n';
    }
}

void run_edge_regime(const int n, const int k, const int max_r) {
    const auto res = arrangement::finite::scan_edge_connectivity(n, k, max_r);
    std::cout << "A(" << n << ',' << k << ")\nR Theta\n";
    for (int R = 1; R <= res.max_r; ++R)
        std::cout << R << ' '
                  << res.min_edge_boundary[static_cast<std::size_t>(R)] << '\n';
    const auto show = [](const int value) {
        return value == arrangement::finite::EdgeScanResult::kInf
                   ? std::string("-")
                   : std::to_string(value);
    };
    // Values are global only when max_r reaches half the vertex count.
    std::cout << (2 * res.max_r >= res.vertex_count ? "exact" : "upper")
              << "\nh lambda_h lambda^(h) (h+1)(km-h)\n";
    for (std::size_t h = 0; h < res.lambda_extra.size(); ++h)
        std::cout << h << ' ' << show(res.lambda_extra[h]) << ' '
                  << show(res.lambda_restricted[h]) << ' '
                  << (static_cast<int>(h) <= n - k
                          ? std::to_string((static_cast<int>(h) + 1) *
                                           (k * (n - k) - static_cast<int>(h)))
                          : std::string("-"))
                  << '\n';
}

// Smallest h-restricted vertex cut N(S) over the candidate families, against
// the h + 1 clique value (h+1)(k-1)m + m - h. Upper bounds only: it can
// refute the clique value, never prove it.
void run_restricted(const int n, const int k, const int max_r) {
    const Graph graph(n, k);
    const auto all = graph.vertices();
    const int m = n - k;
    const int degree = k * m;
    constexpr int kNone = std::numeric_limits<int>::max();
    std::vector<int> best(static_cast<std::size_t>(m) + 1, kNone);
    std::vector<int> best_r(static_cast<std::size_t>(m) + 1, 0);

    const auto examine = [&](const std::vector<Word> &words) {
        const int size = static_cast<int>(words.size());
        if (size < 1 || size > max_r)
            return;
        const auto set = graph.make_set(words);
        const auto cut = graph.external_neighbors(set);
        if (set.size() + cut.size() >= all.size())
            return;
        int surviving = degree;
        for (const Word &u : set) {
            const auto nbrs = graph.neighbors(u);
            const int inside = static_cast<int>(
                std::count_if(nbrs.begin(), nbrs.end(), [&set](const Word &v) {
                    return set.contains(v);
                }));
            surviving = std::min(surviving, inside);
        }
        // Only words next to the cut lose degree on the far side.
        std::map<Word, int> lost;
        for (const Word &u : cut)
            for (const Word &v : graph.neighbors(u))
                if (!set.contains(v) && cut.count(v) == 0)
                    ++lost[v];
        surviving =
            std::accumulate(lost.begin(), lost.end(), surviving,
                            [degree](const int current, const auto &entry) {
                                return std::min(current, degree - entry.second);
                            });
        const int boundary = static_cast<int>(cut.size());
        for (int h = 0; h <= std::min(m, surviving); ++h) {
            const auto at = static_cast<std::size_t>(h);
            if (size >= h + 1 && boundary < best[at]) {
                best[at] = boundary;
                best_r[at] = size;
            }
        }
    };

    arrangement::finite::enumerate_candidates(
        graph, max_r,
        [&](const arrangement::finite::Family, const std::vector<Word> &words) {
            examine(words);
        });
    for (int h = 0; h <= std::min(m, max_r - 1); ++h) {
        const auto clique = arrangement::finite::fiber_clique(graph, h).words();
        examine(std::vector<Word>(clique.begin(), clique.end()));
    }

    std::cout << "A(" << n << ',' << k << ") candidate restricted vertex cuts, "
              << "|S| <= " << max_r << "\nh best |S| clique\n";
    for (int h = 0; h <= m; ++h) {
        const auto at = static_cast<std::size_t>(h);
        std::cout << h << ' '
                  << (best[at] == kNone ? std::string("-")
                                        : std::to_string(best[at]))
                  << ' ' << best_r[at] << ' ' << (h + 1) * (k - 1) * m + m - h
                  << '\n';
    }
}

int main(int argc, char **argv) {
    try {
        if (argc < 2) {
            std::cerr << "usage: arr shift n k ex_r random "
                         "random_max_r | xtable n k max_r [--swap-stable] | "
                         "regime n k max_r | "
                         "upper n k max_r | lines n k max_r | slice3 n max_r | "
                         "restricted n k max_r | "
                         "split-check n k "
                         "max_r [budget]\n";
            return 2;
        }
        const std::string command = argv[1];
        if (command == "shift") {
            if (argc != 7)
                throw std::invalid_argument(
                    "shift expects n k exhaustive_max_r random_trials "
                    "random_max_r");
            const Engine engine(std::atoi(argv[2]), std::atoi(argv[3]));
            run_shift(engine, std::atoi(argv[4]), std::atoi(argv[5]),
                      std::atoi(argv[6]));
            return 0;
        }
        if (command == "xtable") {
            bool swap_stable = false;
            if (argc == 6 && std::string(argv[5]) == "--swap-stable")
                swap_stable = true;
            else if (argc != 5)
                throw std::invalid_argument(
                    "xtable expects n k max_r [--swap-stable]");
            const Engine engine(std::atoi(argv[2]), std::atoi(argv[3]));
            run_xtable(engine, std::atoi(argv[4]), swap_stable);
            return 0;
        }
        if (command == "upper") {
            if (argc != 5)
                throw std::invalid_argument("upper expects n k max_r");
            run_candidate_upper(std::atoi(argv[2]), std::atoi(argv[3]),
                                std::atoi(argv[4]));
            return 0;
        }
        if (command == "slice3") {
            if (argc != 4)
                throw std::invalid_argument("slice3 expects n max_r");
            run_slice_three(std::atoi(argv[2]), std::atoi(argv[3]));
            return 0;
        }
        if (command == "edge-regime") {
            if (argc != 5) {
                std::cerr << "usage: arr edge-regime n k max_r\n";
                return 1;
            }
            run_edge_regime(std::atoi(argv[2]), std::atoi(argv[3]),
                            std::atoi(argv[4]));
            return 0;
        }
        if (command == "quotient") {
            if (argc != 5)
                throw std::invalid_argument("quotient expects n k j");
            run_quotient(std::atoi(argv[2]), std::atoi(argv[3]),
                         std::atoi(argv[4]));
            return 0;
        }
        if (command == "restricted") {
            if (argc != 5)
                throw std::invalid_argument("restricted expects n k max_r");
            run_restricted(std::atoi(argv[2]), std::atoi(argv[3]),
                           std::atoi(argv[4]));
            return 0;
        }
        if (command == "lines") {
            if (argc != 5)
                throw std::invalid_argument("lines expects n k max_r");
            run_lines(std::atoi(argv[2]), std::atoi(argv[3]),
                      std::atoi(argv[4]));
            return 0;
        }
        if (command == "regime") {
            if (argc != 5)
                throw std::invalid_argument("regime expects n k max_r");
            run_regime_scan(std::atoi(argv[2]), std::atoi(argv[3]),
                            std::atoi(argv[4]));
            return 0;
        }
        if (command == "split-check") {
            if (argc != 5 && argc != 6)
                throw std::invalid_argument(
                    "split-check expects n k max_r [budget]");
            const Engine engine(std::atoi(argv[2]), std::atoi(argv[3]));
            const std::uint64_t budget =
                argc == 6 ? std::strtoull(argv[5], nullptr, 10) : 1000000;
            run_split_check(engine, std::atoi(argv[4]), budget);
            return 0;
        }
        if (command == "star") {
            if (argc < 4)
                throw std::invalid_argument("star expects n k a_0..a_{k-1}");
            const int n = std::atoi(argv[2]);
            const int k = std::atoi(argv[3]);
            if (argc != 4 + k)
                throw std::invalid_argument(
                    "star expects exactly k leaf counts");
            std::vector<int> a;
            for (int i = 0; i < k; ++i)
                a.push_back(std::atoi(argv[4 + i]));
            return run_star(n, k, a);
        }
        if (command == "coset") {
            if (argc != 5)
                throw std::invalid_argument("coset expects n k r");
            return run_coset(std::atoi(argv[2]), std::atoi(argv[3]),
                             std::atoi(argv[4]));
        }
        if (command == "common-neighbors") {
            const int n = argc == 4 ? std::atoi(argv[2]) : 10;
            const int k = argc == 4 ? std::atoi(argv[3]) : 4;
            run_common_neighbors(n, k);
            return 0;
        }
        if (command == "s11-projection") {
            if (argc != 5)
                throw std::invalid_argument("s11-projection expects n k max_r");
            return run_s11_projection(std::atoi(argv[2]), std::atoi(argv[3]),
                                      std::atoi(argv[4]));
        }
        throw std::invalid_argument("unknown command: " + command);
    } catch (const std::exception &error) {
        std::cerr << error.what() << "\n";
        return 1;
    }
}
