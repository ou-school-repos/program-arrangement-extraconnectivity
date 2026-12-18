// arr: one rerunnable tool for the finite-alphabet program.
//
//   arr shift <n> <k> <exhaustive_max_r> <random_trials> <random_max_r>
//   arr xtable <n> <k> <max_r>
//   arr star <n> <k> <a_0> ... <a_{k-1}>
//   arr coset <n> <k> <r>
//   arr common-neighbors [n k]
//   arr s11-projection <n> <k> <max_r>
//
// `shift` tests the one-way symbol shift C_{b->a} (a word containing b but
// not a moves to its (a b) image unless that is occupied) on all subsets
// through exhaustive_max_r and on random larger subsets, and counts boundary
// increases, decreases and ties.
//
// `xtable` exhaustively tabulates max X(S) for each (R, Delta(S)), where
// Delta(S) = E(R) - D(S), and records whether extremal representatives are
// contained in a closed radius-one star.
//
// `star` / `coset` build the closed-form candidate families, compare the brute
// force boundary with the closed form, and exit nonzero on a mismatch.
//
// `common-neighbors` reports the maximum number of common neighbours of two
// distinct vertices (any roots, both roots avoiding symbol 0, and counting
// only common neighbours that avoid symbol 0).
//
// `s11-projection` checks, over all subsets up to max_r, that whenever no word
// contains both a and b, the one-way shift never increases the root count U(S).
//
// This is evidence/search code.  The Lean-checked definitions live in
// include/finite_alphabet.hpp and proofs/Arrangement.

#include "finite_alphabet.hpp"
#include "finite_families.hpp"

#include <algorithm>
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

    struct Metrics {
        int defect = 0;
        int collisions = 0;
        int boundary = 0;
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

void run_xtable(const Engine &engine, const int max_r) {
    const int vertex_count = static_cast<int>(engine.vertex_count());
    struct Entry {
        int max_x = -1;
        std::size_t count = 0;
        bool anchored_star = true;
        bool closed_star = true;
        std::vector<int> example;
    };
    std::map<std::pair<int, int>, Entry> table;
    std::vector<int> chosen;
    for (int size = 1; size <= max_r && size <= vertex_count; ++size) {
        auto rec = [&](auto &&self, const int begin) -> void {
            if (static_cast<int>(chosen.size()) == size) {
                const auto metrics = engine.metrics(chosen);
                const int delta = e_seq(size) - metrics.defect;
                if (delta < 0)
                    throw std::logic_error("negative Delta: D > E(R)");
                Entry &entry = table[{size, delta}];
                if (metrics.collisions > entry.max_x) {
                    entry.max_x = metrics.collisions;
                    entry.count = 1;
                    entry.anchored_star = engine.star_closed(chosen, true);
                    entry.closed_star = engine.star_closed(chosen, false);
                    entry.example = chosen;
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
                chosen.push_back(id);
                self(self, id + 1);
                chosen.pop_back();
            }
        };
        rec(rec, 0);
        std::cout << "  enumerated R=" << size << "\n";
    }
    std::cout << "xtable A(" << engine.n() << "," << engine.k() << ")\n";
    std::cout << "R delta maxX count anchored_star closed_star example\n";
    for (const auto &[key, entry] : table) {
        std::cout << key.first << " " << key.second << " " << entry.max_x << " "
                  << entry.count << " " << (entry.anchored_star ? "yes" : "no")
                  << " " << (entry.closed_star ? "yes" : "no") << " ";
        for (const int id : entry.example)
            std::cout << word_string(
                             engine.words()[static_cast<std::size_t>(id)])
                      << ",";
        std::cout << "\n";
    }
}

} // namespace

namespace {
using arrangement::finite::Graph;
using arrangement::finite::VertexSet;
using arrangement::finite::Word;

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
        choose *= static_cast<long double>(vertices.size() - r + 1) / r;
        total_subsets += choose;
    }
    if (total_subsets > 50'000'000)
        throw std::invalid_argument(
            "exact regime scan exceeds 50 million subsets; lower max_r");

    std::vector<int> box_by_r(static_cast<std::size_t>(max_r) + 1,
                              std::numeric_limits<int>::max());
    std::vector<int> hybrid_by_r(static_cast<std::size_t>(max_r) + 1,
                                 std::numeric_limits<int>::max());
    // One-vertex extensions of box prefixes: the best box set of size R-1 plus
    // any single further vertex (reuses symbols across pools, unlike boxes).
    std::vector<int> extend_by_r(static_cast<std::size_t>(max_r) + 1,
                                 std::numeric_limits<int>::max());
    // Scan mixed boxes on pairwise-disjoint coordinate pools.  Rank-sum
    // initial segments give the cube, ternary and semi-cube candidates.
    std::vector<int> capacities(static_cast<std::size_t>(k), 1);
    auto enumerate_boxes = [&](auto &&self, const int p,
                               const int used) -> void {
        if (p == k) {
            struct RankedWord {
                int rank = 0;
                Word word;
            };
            std::vector<RankedWord> ordered;
            Word word(static_cast<std::size_t>(k));
            auto build = [&](auto &&build_self, const int q, const int rank,
                             const int start) -> void {
                if (q == k) {
                    ordered.push_back({rank, word});
                    return;
                }
                for (int j = 0; j < capacities[static_cast<std::size_t>(q)];
                     ++j) {
                    word[static_cast<std::size_t>(q)] = start + j;
                    build_self(build_self, q + 1, rank + j,
                               start + capacities[static_cast<std::size_t>(q)]);
                }
            };
            build(build, 0, 0, 0);
            std::sort(ordered.begin(), ordered.end(),
                      [](const RankedWord &lhs, const RankedWord &rhs) {
                          return std::tie(lhs.rank, lhs.word) <
                                 std::tie(rhs.rank, rhs.word);
                      });
            std::vector<Word> words;
            words.reserve(ordered.size());
            for (const auto &entry : ordered) {
                words.push_back(entry.word);
                const int R = static_cast<int>(words.size());
                if (R > max_r)
                    break;
                const auto family = graph.make_set(words);
                const int boundary =
                    static_cast<int>(engine.boundary(ids_of(engine, family)));
                box_by_r[static_cast<std::size_t>(R)] =
                    std::min(box_by_r[static_cast<std::size_t>(R)], boundary);
                if (R + 1 <= max_r) {
                    const std::vector<int> base = ids_of(engine, family);
                    for (int id = 0; id < static_cast<int>(vertices.size());
                         ++id) {
                        if (std::binary_search(base.begin(), base.end(), id))
                            continue;
                        std::vector<int> grown = base;
                        grown.push_back(id);
                        const int value =
                            static_cast<int>(engine.boundary(grown));
                        extend_by_r[static_cast<std::size_t>(R) + 1] = std::min(
                            extend_by_r[static_cast<std::size_t>(R) + 1],
                            value);
                    }
                }
            }
            return;
        }
        for (int c = 1; used + c + (k - p - 1) <= n; ++c) {
            capacities[static_cast<std::size_t>(p)] = c;
            self(self, p + 1, used + c);
        }
    };
    enumerate_boxes(enumerate_boxes, 0, 0);

    // For k=2, also scan every folded rectangle A×B, omitting the diagonal
    // cells forced out by injectivity.  This includes the folded 2×3 example
    // in A(4,2).
    if (k == 2 && n <= 8) {
        const int mask_limit = 1 << n;
        for (int row_mask = 1; row_mask < mask_limit; ++row_mask) {
            for (int col_mask = 1; col_mask < mask_limit; ++col_mask) {
                std::vector<std::tuple<int, int, int, Word>> ordered;
                std::vector<int> rows;
                std::vector<int> cols;
                for (int s = 0; s < n; ++s) {
                    if ((row_mask >> s) & 1)
                        rows.push_back(s);
                    if ((col_mask >> s) & 1)
                        cols.push_back(s);
                }
                for (int i = 0; i < static_cast<int>(rows.size()); ++i)
                    for (int j = 0; j < static_cast<int>(cols.size()); ++j)
                        if (rows[static_cast<std::size_t>(i)] !=
                            cols[static_cast<std::size_t>(j)])
                            ordered.emplace_back(
                                i + j, i, j,
                                Word{rows[static_cast<std::size_t>(i)],
                                     cols[static_cast<std::size_t>(j)]});
                std::sort(
                    ordered.begin(), ordered.end(),
                    [](const auto &lhs, const auto &rhs) {
                        return std::tie(std::get<0>(lhs), std::get<1>(lhs),
                                        std::get<2>(lhs)) <
                               std::tie(std::get<0>(rhs), std::get<1>(rhs),
                                        std::get<2>(rhs));
                    });
                std::vector<Word> words;
                words.reserve(ordered.size());
                for (const auto &entry : ordered) {
                    words.push_back(std::get<3>(entry));
                    const int R = static_cast<int>(words.size());
                    if (R > max_r)
                        break;
                    const auto family = graph.make_set(words);
                    const int boundary = static_cast<int>(
                        engine.boundary(ids_of(engine, family)));
                    box_by_r[static_cast<std::size_t>(R)] = std::min(
                        box_by_r[static_cast<std::size_t>(R)], boundary);
                }
            }
        }
    }

    // Product candidates Q_d × partial-star_{k-d}, with disjoint symbol pools
    // for the binary coordinates and the residual arrangement graph.
    const int m = n - k;
    for (int d = 1; d <= std::min(k - 2, m - 1); ++d) {
        const int residual_k = k - d;
        const int residual_m = m - d;
        std::vector<int> leaves(static_cast<std::size_t>(residual_k), 0);
        auto enumerate_hybrids = [&](auto &&self, const int p,
                                     const int leaf_total) -> void {
            if (p < residual_k) {
                for (int count = 0; count <= residual_m &&
                                    1 + leaf_total + count <= max_r / (1 << d);
                     ++count) {
                    leaves[static_cast<std::size_t>(p)] = count;
                    self(self, p + 1, leaf_total + count);
                }
                return;
            }
            const int R = (1 << d) * (1 + leaf_total);
            std::vector<Word> residual{
                Word(static_cast<std::size_t>(residual_k))};
            for (int q = 0; q < residual_k; ++q)
                residual.front()[static_cast<std::size_t>(q)] = 2 * d + q;
            int next_symbol = 0;
            for (int q = 0; q < residual_k; ++q)
                for (int j = 0; j < leaves[static_cast<std::size_t>(q)]; ++j) {
                    Word leaf = residual.front();
                    leaf[static_cast<std::size_t>(q)] =
                        2 * d + residual_k + next_symbol++ % residual_m;
                    residual.push_back(std::move(leaf));
                }
            std::vector<Word> words;
            words.reserve(static_cast<std::size_t>(R));
            for (int mask = 0; mask < (1 << d); ++mask)
                for (const Word &tail : residual) {
                    Word word(static_cast<std::size_t>(k));
                    for (int q = 0; q < d; ++q)
                        word[static_cast<std::size_t>(q)] =
                            2 * q + ((mask >> q) & 1);
                    for (int q = 0; q < residual_k; ++q)
                        word[static_cast<std::size_t>(d + q)] =
                            tail[static_cast<std::size_t>(q)];
                    words.push_back(std::move(word));
                }
            const auto family = graph.make_set(words);
            const int boundary =
                static_cast<int>(engine.boundary(ids_of(engine, family)));
            hybrid_by_r[static_cast<std::size_t>(R)] =
                std::min(hybrid_by_r[static_cast<std::size_t>(R)], boundary);
        };
        enumerate_hybrids(enumerate_hybrids, 0, 0);
    }

    std::cout
        << "exact candidate-envelope scan A(" << n << "," << k
        << "), subsets=" << static_cast<std::uint64_t>(total_subsets)
        << "\nR exact Hamming box star hybrid coset extend envelope gap\n";
    for (int R = 1; R <= max_r && R <= static_cast<int>(vertices.size()); ++R) {
        int exact = std::numeric_limits<int>::max();
        std::vector<int> witness;
        std::vector<int> chosen;
        auto rec = [&](auto &&self, const int begin) -> void {
            if (static_cast<int>(chosen.size()) == R) {
                const int value = static_cast<int>(engine.boundary(chosen));
                if (value < exact) {
                    exact = value;
                    witness = chosen;
                }
                return;
            }
            const int need = R - static_cast<int>(chosen.size());
            for (int id = begin; id + need <= static_cast<int>(vertices.size());
                 ++id) {
                chosen.push_back(id);
                self(self, id + 1);
                chosen.pop_back();
            }
        };
        rec(rec, 0);

        int hamming = std::numeric_limits<int>::max();
        const int d = std::min(k, n - k);
        if (d < 30 && R <= (1 << d)) {
            std::vector<Word> words;
            words.reserve(static_cast<std::size_t>(R));
            for (int mask = 0; mask < R; ++mask) {
                Word word(static_cast<std::size_t>(k));
                for (int p = 0; p < k; ++p)
                    if (p < d)
                        word[static_cast<std::size_t>(p)] =
                            k - d + 2 * p + ((mask >> p) & 1);
                    else
                        word[static_cast<std::size_t>(p)] = p - d;
                words.push_back(std::move(word));
            }
            hamming = static_cast<int>(
                engine.boundary(ids_of(engine, graph.make_set(words))));
        }

        int star = std::numeric_limits<int>::max();
        if (R <= 1 + k * (n - k)) {
            std::vector<int> a(static_cast<std::size_t>(k), 0);
            auto stars = [&](auto &&self, const int p,
                             const int remaining) -> void {
                if (p == k) {
                    if (remaining != 0)
                        return;
                    const auto built =
                        arrangement::finite::partial_star(graph, a);
                    star = std::min(star, static_cast<int>(engine.boundary(
                                              ids_of(engine, built.set))));
                    return;
                }
                for (int leaves = 0; leaves <= n - k && leaves <= remaining;
                     ++leaves) {
                    a[static_cast<std::size_t>(p)] = leaves;
                    self(self, p + 1, remaining - leaves);
                }
            };
            stars(stars, 0, R - 1);
        }

        int coset = std::numeric_limits<int>::max();
        for (int r = 0; r <= k; ++r) {
            const auto family = arrangement::finite::coset_family(graph, r);
            if (static_cast<int>(family.size()) == R)
                coset = std::min(coset, static_cast<int>(engine.boundary(
                                            ids_of(engine, family))));
        }
        const int box = box_by_r[static_cast<std::size_t>(R)];
        const int hybrid = hybrid_by_r[static_cast<std::size_t>(R)];
        const int extend = extend_by_r[static_cast<std::size_t>(R)];
        const int envelope =
            std::min({hamming, box, star, hybrid, coset, extend});
        auto show = [](const int x) {
            return x == std::numeric_limits<int>::max() ? std::string("-")
                                                        : std::to_string(x);
        };
        std::cout << R << " " << exact << " " << show(hamming) << " "
                  << show(box) << " " << show(star) << " " << show(hybrid)
                  << " " << show(coset) << " " << show(extend) << " "
                  << show(envelope) << " ";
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

int main(int argc, char **argv) {
    try {
        if (argc < 2) {
            std::cerr << "usage: arr shift n k ex_r random "
                         "random_max_r | xtable n k max_r | regime n k max_r\n";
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
            if (argc != 5)
                throw std::invalid_argument("xtable expects n k max_r");
            const Engine engine(std::atoi(argv[2]), std::atoi(argv[3]));
            run_xtable(engine, std::atoi(argv[4]));
            return 0;
        }
        if (command == "regime") {
            if (argc != 5)
                throw std::invalid_argument("regime expects n k max_r");
            run_regime_scan(std::atoi(argv[2]), std::atoi(argv[3]),
                            std::atoi(argv[4]));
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
