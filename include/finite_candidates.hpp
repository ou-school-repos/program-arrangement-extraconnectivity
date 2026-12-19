#ifndef FINITE_CANDIDATES_HPP
#define FINITE_CANDIDATES_HPP

// Typed candidate-extremizer families for small arrangement graphs A(n,k).
//
// `enumerate_candidates` streams every candidate vertex set of size <= max_r,
// tagged by family.  It only constructs sets; the caller evaluates boundaries
// (the packed engine in bin/arr, or Graph::external_neighbors in the tests),
// so the generators stay independent of how a boundary is computed.
//
// Families:
//   Hamming : binary cube prefix on d = min(k, n-k) flip coordinates.
//   Box     : rank-sum initial segments of boxes on pairwise-disjoint symbol
//             pools (cube, ternary, semi-cube, ...), plus, for k=2, every
//             folded rectangle with the injectivity diagonal removed.
//   Star    : partial stars (all leaf vectors), balanced symbol assignment.
//   Hybrid  : Q_d x partial-star_{k-d} on disjoint symbol pools.
//   Coset   : freeze k-r coordinates, free r (finite_families.hpp).
//   HarperBall : thickened Hamming balls with a common low-symbol pool.
//   Complement : V minus (T and its neighbourhood) for any candidate T; since
//             N(V - T - N(T)) is contained in N(T), it is at least as good as
//             T. Added by the consumer (needs the neighbourhood), not
//             enumerated here.

#include "finite_alphabet.hpp"
#include "finite_families.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <numeric>
#include <tuple>
#include <utility>
#include <vector>

namespace arrangement::finite {

enum class Family {
    Hamming,
    Box,
    Star,
    Hybrid,
    Coset,
    Folded,
    FoldedCube,
    CosetPrefix,
    Complement,
    HarperBall,
    Stacked
};

inline constexpr std::size_t kFamilyCount = 11;

[[nodiscard]] inline const char *family_name(const Family family) {
    switch (family) {
    case Family::Hamming:
        return "hamming";
    case Family::Box:
        return "box";
    case Family::Star:
        return "star";
    case Family::Hybrid:
        return "hybrid";
    case Family::Coset:
        return "coset";
    case Family::Folded:
        return "folded";
    case Family::FoldedCube:
        return "foldedcube";
    case Family::CosetPrefix:
        return "cosetprefix";
    case Family::Complement:
        return "complement";
    case Family::HarperBall:
        return "harperball";
    case Family::Stacked:
        return "stacked";
    }
    return "?";
}

// Recursive cube order on pool-index tuples: compare the largest index, then
// which coordinates attain it, then recurse on the remaining coordinates.  It
// completes each semi-cube face before opening the next (binary colex on
// {0,1}^k, ternary and semi-cube shells on mixed boxes).
[[nodiscard]] inline bool cube_prec(const std::vector<int> &a,
                                    const std::vector<int> &b) {
    int ma = 0;
    int mb = 0;
    for (std::size_t p = 0; p < a.size(); ++p) {
        ma = std::max(ma, a[p]);
        mb = std::max(mb, b[p]);
    }
    if (ma != mb)
        return ma < mb;
    if (ma == 0)
        return false;
    std::uint64_t mask_a = 0;
    std::uint64_t mask_b = 0;
    std::vector<int> sub_a;
    std::vector<int> sub_b;
    for (std::size_t p = 0; p < a.size(); ++p) {
        if (a[p] == ma)
            mask_a |= std::uint64_t{1} << p;
        else
            sub_a.push_back(a[p]);
        if (b[p] == ma)
            mask_b |= std::uint64_t{1} << p;
        else
            sub_b.push_back(b[p]);
    }
    if (mask_a != mask_b)
        return mask_a < mask_b;
    return cube_prec(sub_a, sub_b);
}

namespace detail {

// Words over [n] with at most `radius` entries outside the symbols
// {0..pool_size-1}.  The size is sum_i C(k,i) (j)_{k-i} (n-j)_i, so oversized
// balls are skipped without generating anything.
template <class Sink>
void emit_harper_balls(const Graph &graph, const int max_r, Sink &sink) {
    const int n = graph.n();
    const int k = graph.k();
    const auto capped_product = [max_r](std::size_t a, const std::size_t b) {
        const auto cap = static_cast<std::size_t>(max_r);
        if (a > cap || b > cap || (b != 0 && a > cap / b))
            return cap + 1;
        return a * b;
    };
    const auto falling = [&capped_product](const int from, const int length) {
        if (length > from)
            return std::size_t{0};
        std::size_t value = 1;
        for (int i = 0; i < length; ++i)
            value = capped_product(value, static_cast<std::size_t>(from - i));
        return value;
    };
    const auto choose_capped = [max_r](const int top, const int bottom) {
        const auto cap = static_cast<std::size_t>(max_r);
        const int r = std::min(bottom, top - bottom);
        std::size_t value = 1;
        for (int i = 1; i <= r; ++i) {
            // Reduce before multiplying, keeping the intermediate exact.
            auto numerator = static_cast<std::size_t>(top - r + i);
            auto denominator = static_cast<std::size_t>(i);
            const auto from_numerator = std::gcd(numerator, denominator);
            numerator /= from_numerator;
            denominator /= from_numerator;
            const auto from_value = std::gcd(value, denominator);
            const auto reduced_value = value / from_value;
            denominator /= from_value;
            if (denominator != 1 ||
                (numerator != 0 && reduced_value > cap / numerator))
                return cap + 1;
            value = reduced_value * numerator;
        }
        return value;
    };
    for (int pool_size = 0; pool_size <= n; ++pool_size) {
        for (int radius = 0; radius <= k - 2; ++radius) {
            std::size_t size = 0;
            for (int i = 0; i <= radius; ++i) {
                const auto low = falling(pool_size, k - i);
                const auto high = falling(n - pool_size, i);
                if (low == 0 || high == 0)
                    continue;
                const auto choices = choose_capped(k, i);
                const auto term =
                    capped_product(choices, capped_product(low, high));
                if (term > static_cast<std::size_t>(max_r) ||
                    size > static_cast<std::size_t>(max_r) - term) {
                    size = static_cast<std::size_t>(max_r) + 1;
                    break;
                }
                size += term;
            }
            if (size == 0 || size > static_cast<std::size_t>(max_r))
                continue;
            std::vector<Word> words;
            Word word;
            const auto extend = [&](const auto &self,
                                    const int outside) -> void {
                if (static_cast<int>(word.size()) == k) {
                    words.push_back(word);
                    return;
                }
                for (int symbol = 0; symbol < n; ++symbol) {
                    const int next = outside + (symbol >= pool_size ? 1 : 0);
                    if (next > radius || std::find(word.begin(), word.end(),
                                                   symbol) != word.end())
                        continue;
                    word.push_back(symbol);
                    self(self, next);
                    word.pop_back();
                }
            };
            extend(extend, 0);
            sink(Family::HarperBall, words);
        }
    }
}

template <class Sink>
void emit_boxes(const Graph &graph, const int max_r, Sink &sink) {
    const int n = graph.n();
    const int k = graph.k();
    std::vector<int> capacities(static_cast<std::size_t>(k), 1);
    const auto visit = [&]() {
        struct Ranked {
            int rank = 0;
            Word word;
            std::vector<int> index;
        };
        std::vector<Ranked> ordered;
        Word word(static_cast<std::size_t>(k));
        std::vector<int> index(static_cast<std::size_t>(k));
        const auto build = [&](const auto &self, const int q, const int rank,
                               const int start) -> void {
            if (q == k) {
                ordered.push_back({rank, word, index});
                return;
            }
            for (int j = 0; j < capacities[static_cast<std::size_t>(q)]; ++j) {
                word[static_cast<std::size_t>(q)] = start + j;
                index[static_cast<std::size_t>(q)] = j;
                self(self, q + 1, rank + j,
                     start + capacities[static_cast<std::size_t>(q)]);
            }
        };
        build(build, 0, 0, 0);
        std::sort(ordered.begin(), ordered.end(),
                  [](const Ranked &lhs, const Ranked &rhs) {
                      return std::tie(lhs.rank, lhs.word) <
                             std::tie(rhs.rank, rhs.word);
                  });
        // Prefixes in rank-sum order, then in cube order: neither family of
        // prefixes contains the other's minimisers.
        const auto emit = [&]() {
            std::vector<Word> words;
            for (const auto &entry : ordered) {
                words.push_back(entry.word);
                if (static_cast<int>(words.size()) > max_r)
                    break;
                sink(Family::Box, words);
            }
        };
        emit();
        std::sort(ordered.begin(), ordered.end(),
                  [](const Ranked &lhs, const Ranked &rhs) {
                      return cube_prec(lhs.index, rhs.index);
                  });
        emit();
        // Thickened balls inside the box: at most `radius` coordinates sit at
        // the top symbol of their pool.  These are downsets, not prefixes.
        for (int radius = 1; radius < k; ++radius) {
            std::vector<Word> words;
            for (const auto &entry : ordered) {
                int tops = 0;
                for (int q = 0; q < k; ++q) {
                    const auto at = static_cast<std::size_t>(q);
                    tops += entry.index[at] + 1 == capacities[at] ? 1 : 0;
                }
                if (tops > radius)
                    continue;
                words.push_back(entry.word);
                if (static_cast<int>(words.size()) > max_r)
                    break;
            }
            if (!words.empty() && static_cast<int>(words.size()) <= max_r)
                sink(Family::Box, words);
        }
    };
    const auto rec = [&](const auto &self, const int p,
                         const int used) -> void {
        if (p == k) {
            visit();
            return;
        }
        for (int c = 1; used + c + (k - p - 1) <= n; ++c) {
            capacities[static_cast<std::size_t>(p)] = c;
            self(self, p + 1, used + c);
        }
    };
    rec(rec, 0, 0);
}

// k = 2: every folded rectangle A x B (A, B subsets of the n symbols), with
// the diagonal cells forced out by injectivity omitted.
template <class Sink>
void emit_folded_rectangles(const Graph &graph, const int max_r, Sink &sink) {
    const int n = graph.n();
    const int mask_limit = 1 << n;
    for (int row_mask = 1; row_mask < mask_limit; ++row_mask) {
        for (int col_mask = 1; col_mask < mask_limit; ++col_mask) {
            std::vector<int> rows;
            std::vector<int> cols;
            for (int s = 0; s < n; ++s) {
                if ((row_mask >> s) & 1)
                    rows.push_back(s);
                if ((col_mask >> s) & 1)
                    cols.push_back(s);
            }
            std::vector<std::tuple<int, int, int, Word>> ordered;
            for (int i = 0; i < static_cast<int>(rows.size()); ++i)
                for (int j = 0; j < static_cast<int>(cols.size()); ++j)
                    if (rows[static_cast<std::size_t>(i)] !=
                        cols[static_cast<std::size_t>(j)])
                        ordered.emplace_back(
                            i + j, i, j,
                            Word{rows[static_cast<std::size_t>(i)],
                                 cols[static_cast<std::size_t>(j)]});
            std::sort(ordered.begin(), ordered.end(),
                      [](const auto &lhs, const auto &rhs) {
                          return std::tie(std::get<0>(lhs), std::get<1>(lhs),
                                          std::get<2>(lhs)) <
                                 std::tie(std::get<0>(rhs), std::get<1>(rhs),
                                          std::get<2>(rhs));
                      });
            std::vector<Word> words;
            for (const auto &entry : ordered) {
                words.push_back(std::get<3>(entry));
                if (static_cast<int>(words.size()) > max_r)
                    break;
                sink(Family::Box, words);
            }
        }
    }
}

template <class Sink>
void emit_hybrids(const Graph &graph, const int max_r, Sink &sink) {
    const int k = graph.k();
    const int m = graph.n() - k;
    for (int d = 1; d <= std::min(k - 2, m - 1); ++d) {
        const int residual_k = k - d;
        const int residual_m = m - d;
        std::vector<int> leaves(static_cast<std::size_t>(residual_k), 0);
        const auto rec = [&](const auto &self, const int p,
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
            sink(Family::Hybrid, words);
        };
        rec(rec, 0, 0);
    }
}

// General-k folded boxes: pools P_0..P_{k-1} (arbitrary, possibly overlapping
// subsets of the symbols), the injective words of P_0 x ... x P_{k-1} ordered
// by pool-index rank-sum, and every initial segment.  Pools are enumerated up
// to the order of coordinates only through their bitmasks, so the cost is
// about (2^n)^k; callers gate on that.
template <class Sink>
void emit_folded_boxes(const Graph &graph, const int max_r, Sink &sink) {
    const int n = graph.n();
    const int k = graph.k();
    std::vector<int> masks(static_cast<std::size_t>(k), 1);
    const int limit = 1 << n;
    const auto emit = [&]() {
        std::vector<std::vector<int>> pools(static_cast<std::size_t>(k));
        for (int p = 0; p < k; ++p)
            for (int s = 0; s < n; ++s)
                if ((masks[static_cast<std::size_t>(p)] >> s) & 1)
                    pools[static_cast<std::size_t>(p)].push_back(s);
        struct Ranked {
            int rank = 0;
            Word word;
        };
        std::vector<Ranked> ordered;
        Word word(static_cast<std::size_t>(k));
        const auto build = [&](const auto &self, const int q,
                               const int rank) -> void {
            if (q == k) {
                ordered.push_back({rank, word});
                return;
            }
            const auto &pool = pools[static_cast<std::size_t>(q)];
            for (int j = 0; j < static_cast<int>(pool.size()); ++j) {
                const int symbol = pool[static_cast<std::size_t>(j)];
                bool fresh = true;
                for (int r = 0; r < q; ++r)
                    if (word[static_cast<std::size_t>(r)] == symbol)
                        fresh = false;
                if (!fresh)
                    continue;
                word[static_cast<std::size_t>(q)] = symbol;
                self(self, q + 1, rank + j);
            }
        };
        build(build, 0, 0);
        std::sort(ordered.begin(), ordered.end(),
                  [](const Ranked &lhs, const Ranked &rhs) {
                      return std::tie(lhs.rank, lhs.word) <
                             std::tie(rhs.rank, rhs.word);
                  });
        std::vector<Word> words;
        for (const auto &entry : ordered) {
            words.push_back(entry.word);
            if (static_cast<int>(words.size()) > max_r)
                break;
            sink(Family::Folded, words);
        }
    };
    const auto rec = [&](const auto &self, const int p) -> void {
        if (p == k) {
            emit();
            return;
        }
        for (int mask = 1; mask < limit; ++mask) {
            masks[static_cast<std::size_t>(p)] = mask;
            self(self, p + 1);
        }
    };
    rec(rec, 0);
}

// Breadth-first prefixes of each coset family (the sub-arrangement A(m+r, r)
// with k-r coordinates frozen).  Adjacency is "differ in one coordinate"; the
// BFS from the first word visits neighbours in lexicographic order, so in a
// 6-cycle it yields the 5-path that attains A(5,4)'s exact R=5 profile.
template <class Sink>
void emit_coset_prefixes(const Graph &graph, const int max_r, Sink &sink) {
    const int k = graph.k();
    for (int r = 1; r <= k; ++r) {
        const WordSet coset_set = coset_family(graph, r).words();
        const std::vector<Word> coset(coset_set.begin(), coset_set.end());
        if (coset.empty())
            continue;
        std::vector<bool> seen(coset.size(), false);
        std::vector<std::size_t> order{0};
        seen[0] = true;
        // Only the first max_r vertices of the BFS order are requested. Stop
        // once that prefix is complete rather than traversing the full coset;
        // large sub-arrangements (for example A(11,6)) otherwise turn this
        // candidate-only scan into a quadratic whole-graph traversal.
        for (std::size_t head = 0;
             head < order.size() &&
             order.size() < static_cast<std::size_t>(max_r);
             ++head) {
            const Word &at = coset[order[head]];
            for (std::size_t j = 0; j < coset.size(); ++j) {
                if (seen[j])
                    continue;
                int differ = 0;
                for (std::size_t p = 0; p < at.size(); ++p)
                    differ += at[p] != coset[j][p] ? 1 : 0;
                if (differ == 1) {
                    seen[j] = true;
                    order.push_back(j);
                }
            }
        }
        std::vector<Word> prefix;
        for (const std::size_t id : order) {
            prefix.push_back(coset[id]);
            if (static_cast<int>(prefix.size()) > max_r)
                break;
            sink(Family::CosetPrefix, prefix);
        }
    }
}

} // namespace detail

namespace detail {

// Canonical folded boxes anchored at the base word: P_p[0] = p, each pool then
// holds up to `max_extra` further symbols (base symbols other than p, or
// outside symbols introduced in order of first use).  Within a pool, symbols
// used by fewer pools come first, so excised diagonal cells sit at the back of
// the cube order.  Emits every cube-order prefix as Family::FoldedCube.
template <class Sink>
void emit_folded_cube_boxes(const Graph &graph, const int max_r, Sink &sink) {
    const int n = graph.n();
    const int k = graph.k();
    // At most two extra symbols per pool, and for k >= 4 at most five in total
    // (enough for the pinned witnesses and the A(3,2) coset inside A(5,4)).
    const int max_extra = std::min(n - 1, 2);
    const int total_budget = k <= 3 ? 2 * k : 5;
    std::vector<std::vector<int>> pools(static_cast<std::size_t>(k));
    for (int p = 0; p < k; ++p)
        pools[static_cast<std::size_t>(p)] = {p};

    const auto emit_current = [&]() {
        std::vector<int> freq(static_cast<std::size_t>(n), 0);
        for (const auto &pool : pools)
            for (const int symbol : pool)
                ++freq[static_cast<std::size_t>(symbol)];
        auto ordered = pools;
        for (auto &pool : ordered)
            std::stable_sort(pool.begin() + 1, pool.end(),
                             [&](const int x, const int y) {
                                 return freq[static_cast<std::size_t>(x)] <
                                        freq[static_cast<std::size_t>(y)];
                             });
        struct Entry {
            std::vector<int> index;
            Word word;
        };
        std::vector<Entry> entries;
        std::vector<int> index(static_cast<std::size_t>(k), 0);
        Word word(static_cast<std::size_t>(k), 0);
        std::uint64_t used = 0;
        const auto build = [&](const auto &self, const int p) -> void {
            if (p == k) {
                entries.push_back({index, word});
                return;
            }
            const auto &pool = ordered[static_cast<std::size_t>(p)];
            for (int j = 0; j < static_cast<int>(pool.size()); ++j) {
                const int symbol = pool[static_cast<std::size_t>(j)];
                if ((used >> symbol) & 1U)
                    continue;
                index[static_cast<std::size_t>(p)] = j;
                word[static_cast<std::size_t>(p)] = symbol;
                used |= std::uint64_t{1} << symbol;
                self(self, p + 1);
                used ^= std::uint64_t{1} << symbol;
            }
        };
        build(build, 0);
        std::sort(entries.begin(), entries.end(),
                  [](const Entry &lhs, const Entry &rhs) {
                      return cube_prec(lhs.index, rhs.index);
                  });
        std::vector<Word> prefix;
        for (const Entry &entry : entries) {
            prefix.push_back(entry.word);
            if (static_cast<int>(prefix.size()) > max_r)
                break;
            sink(Family::FoldedCube, prefix);
        }
    };

    const auto choose = [&](const auto &self, const int p, const int min_symbol,
                            const int next_outside) -> void {
        if (p == k) {
            emit_current();
            return;
        }
        self(self, p + 1, 0, next_outside);
        auto &pool = pools[static_cast<std::size_t>(p)];
        const int total_extra = std::accumulate(
            pools.begin(), pools.end(), 0, [](const int total, const auto &q) {
                return total + static_cast<int>(q.size()) - 1;
            });
        if (static_cast<int>(pool.size()) - 1 >= max_extra ||
            total_extra >= total_budget)
            return;
        const int limit = std::min(n - 1, next_outside);
        for (int symbol = min_symbol; symbol <= limit; ++symbol) {
            if (symbol == p)
                continue;
            pool.push_back(symbol);
            self(self, p, symbol + 1,
                 symbol == next_outside ? next_outside + 1 : next_outside);
            pool.pop_back();
        }
    };
    choose(choose, 0, 0, k);
}

} // namespace detail

// Three-coordinate stacked Young downsets: words (i, j, s) over three disjoint
// symbol pools whose index set is a downset of [side]^3, side <= 4, visited
// once for each such set of at most max_r words.  Needs n >= 3 * side.
template <class Visitor>
void visit_stacked_young_downsets(const int requested_side, const int max_r,
                                  Visitor &&visit) {
    const int side = std::clamp(requested_side, 0, 4);
    using Shape = std::array<int, 4>;
    std::vector<Shape> shapes;
    const auto rows = [&](const auto &self, const int i, const int cap,
                          Shape shape) -> void {
        if (i >= side || i >= 4) {
            shapes.push_back(shape);
            return;
        }
        for (int x = 0; x <= cap; ++x) {
            shape[static_cast<std::size_t>(i)] = x;
            self(self, i + 1, x, shape);
        }
    };
    rows(rows, 0, side, {});
    std::vector<Word> words;
    const auto extend = [&](const auto &self, const int layer,
                            const Shape &upper) -> void {
        if (layer == side)
            return;
        for (const Shape &shape : shapes) {
            int added = 0;
            bool contained = true;
            for (std::size_t i = 0; i < 4; ++i) {
                contained = contained && shape[i] <= upper[i];
                added += shape[i];
            }
            const auto before = words.size();
            if (!contained || added == 0 ||
                static_cast<int>(before) + added > max_r)
                continue;
            for (int i = 0; i < side; ++i)
                for (int j = 0; j < shape[static_cast<std::size_t>(i)]; ++j)
                    words.push_back({3 * i, 3 * j + 1, 3 * layer + 2});
            visit(std::as_const(words));
            self(self, layer + 1, shape);
            words.resize(before);
        }
    };
    Shape full{};
    for (std::size_t i = 0; i < full.size(); ++i)
        full[i] = static_cast<int>(i) < side ? side : 0;
    extend(extend, 0, full);
}

// V minus (T and its external neighbourhood).  Every neighbour of the result
// lies in N(T), so |N(closure)| <= |N(T)|: a candidate T of size R and boundary
// b yields a candidate of size |V| - R - b with boundary at most b.
[[nodiscard]] inline std::vector<Word>
complement_closure(const Graph &graph, const std::vector<Word> &vertices,
                   const std::vector<Word> &words) {
    const VertexSet inside = graph.make_set(words);
    const WordSet neighbours = graph.external_neighbors(inside);
    std::vector<Word> remaining;
    std::copy_if(vertices.begin(), vertices.end(),
                 std::back_inserter(remaining), [&](const Word &v) {
                     return !inside.contains(v) && neighbours.count(v) == 0;
                 });
    return remaining;
}

// Only the canonical cube-order folded boxes.
template <class Sink>
void enumerate_folded_cube_candidates(const Graph &graph, const int max_r,
                                      Sink &&sink) {
    detail::emit_folded_cube_boxes(graph, max_r, sink);
}

// Only the BFS coset prefixes.
template <class Sink>
void enumerate_coset_prefix_candidates(const Graph &graph, const int max_r,
                                       Sink &&sink) {
    detail::emit_coset_prefixes(graph, max_r, sink);
}

template <class Sink>
void enumerate_candidates(const Graph &graph, const int max_r, Sink &&sink) {
    const int n = graph.n();
    const int k = graph.k();

    // Hamming prefixes of the d-cube.
    const int d = std::min(k, n - k);
    if (d < 30) {
        for (int R = 1; R <= max_r && R <= (1 << d); ++R) {
            std::vector<Word> words;
            for (int mask = 0; mask < R; ++mask) {
                Word word(static_cast<std::size_t>(k));
                for (int p = 0; p < k; ++p)
                    word[static_cast<std::size_t>(p)] =
                        p < d ? k - d + 2 * p + ((mask >> p) & 1) : p - d;
                words.push_back(std::move(word));
            }
            sink(Family::Hamming, words);
        }
    }

    detail::emit_boxes(graph, max_r, sink);
    detail::emit_harper_balls(graph, max_r, sink);
    if (k == 2 && n <= 8)
        detail::emit_folded_rectangles(graph, max_r, sink);
    detail::emit_hybrids(graph, max_r, sink);
    // The canonical pool search is useful on small instances but grows
    // quickly in (n,k). Keep the general candidate scan bounded; large-
    // alphabet upper-bound runs still include Hamming, stars and cosets.
    if (static_cast<long long>(n) * k <= 32)
        detail::emit_folded_cube_boxes(graph, max_r, sink);
    detail::emit_coset_prefixes(graph, max_r, sink);
    if (k == 3 && n >= 6)
        visit_stacked_young_downsets(std::min(4, n / 3), max_r,
                                     [&](const std::vector<Word> &words) {
                                         sink(Family::Stacked, words);
                                     });
    if (static_cast<long long>(n) * k <= 18)
        detail::emit_folded_boxes(graph, max_r, sink);

    // Partial stars with every leaf vector, balanced symbol assignment.
    std::vector<int> a(static_cast<std::size_t>(k), 0);
    const int m = n - k;
    const auto stars = [&](const auto &self, const int p,
                           const int total) -> void {
        if (p == k) {
            const WordSet star_words = partial_star(graph, a).set.words();
            sink(Family::Star,
                 std::vector<Word>(star_words.begin(), star_words.end()));
            return;
        }
        for (int leaves = 0; leaves <= m && 1 + total + leaves <= max_r;
             ++leaves) {
            a[static_cast<std::size_t>(p)] = leaves;
            self(self, p + 1, total + leaves);
        }
    };
    stars(stars, 0, 0);

    for (int r = 0; r <= k; ++r) {
        const VertexSet family = coset_family(graph, r);
        if (static_cast<int>(family.size()) <= max_r) {
            const WordSet coset_words = family.words();
            sink(Family::Coset,
                 std::vector<Word>(coset_words.begin(), coset_words.end()));
        }
    }
}

} // namespace arrangement::finite

#endif
