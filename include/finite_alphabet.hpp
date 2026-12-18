#ifndef FINITE_ALPHABET_HPP
#define FINITE_ALPHABET_HPP

// Exact, deliberately simple C++ specification layer for finite-alphabet
// arrangement graphs A(n,k).  This is not a performance-oriented graph
// representation: it is a reference implementation whose definitions mirror
// the Lean declarations in proofs/Arrangement.
//
// Lean bindings (exact definitions):
//   ArrVertex n k              -> arrangement::finite::Word
//   arr_adjacent               -> Graph::adjacent
//   drop_pos / unique_roots    -> Graph::project / Graph::roots
//   external_neighbors         -> Graph::external_neighbors
//   total_coord_edges          -> Graph::total_coord_edges
//   cross_collisions           -> Graph::cross_collisions
//   projectionPool             -> Graph::projection_pool
//   sliceAt                    -> Graph::slice_at
//   sliceBoundary              -> Graph::slice_boundary
//   sliceBdryOutside           -> Graph::slice_boundary_outside
//
// The check_* methods return named identity checks so a test, tool, or visual
// audit can pin each C++ computation to its Lean theorem.

#include <algorithm>
#include <cstddef>
#include <initializer_list>
#include <iterator>
#include <map>
#include <numeric>
#include <optional>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace arrangement::finite {

using Symbol = int;
using Word = std::vector<Symbol>;
using WordSet = std::set<Word>;

class Graph;

// A validated subset of A(n,k).  Construction goes through Graph::make_set,
// so every word has the right length, uses symbols in [0,n), and is injective.
class VertexSet {
  public:
    [[maybe_unused]] [[nodiscard]] const Graph &graph() const noexcept {
        return *graph_;
    }
    [[nodiscard]] std::size_t size() const noexcept { return words_.size(); }
    [[nodiscard]] bool empty() const noexcept { return words_.empty(); }
    [[nodiscard]] bool contains(const Word &word) const {
        return words_.find(word) != words_.end();
    }
    [[maybe_unused]] [[nodiscard]] const WordSet &words() const noexcept {
        return words_;
    }
    [[nodiscard]] WordSet::const_iterator begin() const noexcept {
        return words_.begin();
    }
    [[nodiscard]] WordSet::const_iterator end() const noexcept {
        return words_.end();
    }

  private:
    friend class Graph;
    VertexSet(const Graph *graph, WordSet words)
        : graph_(graph), words_(std::move(words)) {}

    const Graph *graph_;
    WordSet words_;
};

struct Metrics {
    std::size_t size = 0;
    std::size_t unique_root_sum = 0;
    std::size_t defect = 0;
    std::size_t total_coord_edges = 0;
    std::size_t external_boundary = 0;
    std::size_t cross_collisions = 0;
    std::size_t potential = 0; // cross_collisions + (n-k+1)*defect
};

struct SpecCheck {
    [[maybe_unused]] std::string identity;
    [[maybe_unused]] std::string lean_declaration;
    bool holds = false;
    [[maybe_unused]] std::string detail;
};

struct SliceReport {
    std::size_t size = 0;
    std::size_t pool_size = 0;
    std::size_t max_slice_size = 0;
    std::vector<std::size_t> slice_sizes;
    std::size_t slice_boundary_outside_sum = 0;
    std::size_t unoccupied_pool_ext = 0;
};

struct CollisionReport {
    std::size_t cross_collisions = 0;
    std::size_t distance_two_pairs = 0;
    std::size_t external_distance_two_incidences = 0;
    std::size_t max_distance_two_common_neighbors = 0;
    std::map<Word, std::size_t> multiplicities;
    // X = square_connected_collisions + open_square_collisions, the spanning
    // forest / open-square decomposition computed in collision_report.
    std::size_t square_connected_collisions = 0;
    std::size_t open_square_collisions = 0;
};

// One-line bindings for manual inspection or generated spec tables.
struct SpecBinding {
    [[maybe_unused]] const char *cpp_api;
    [[maybe_unused]] const char *lean_declaration;
    [[maybe_unused]] const char *equation;
};

inline constexpr const char *kCoreScoreEquation =
    "|N(V)| + (n-k+1)*(|V|*k - sum_p |pi_p V|) + X(V) = |V|*k*(n-k)";

inline const std::vector<SpecBinding> &spec_bindings() {
    static const std::vector<SpecBinding> bindings = {
        {"Graph::adjacent",
         "Arrangement.arr_adjacent (Arrangement/ArrDefs.lean)",
         "Hamming distance equals 1"},
        {"Graph::roots / Graph::sum_unique_roots",
         "Arrangement.unique_roots / Arrangement.sum_unique_roots "
         "(ArrangementExtraconnectivity.lean)",
         "U(V) = sum_p |{drop_pos v p : v in V}|"},
        {"Graph::total_coord_edges",
         "Arrangement.total_coord_edges_eq (ArrangementExtraconnectivity.lean)",
         "total_coord_edges + |V|*k = U(V)*(n-k+1)"},
        {"Graph::cross_collisions",
         "Arrangement.external_neighbors_decomp "
         "(ArrangementExtraconnectivity.lean)",
         "X(V) = total_coord_edges(V) - |N(V)|"},
        {"Graph::metrics", "Arrangement.score_identity (Claims.lean)",
         kCoreScoreEquation},
        {"Graph::projection_pool / Graph::slice_at",
         "Arrangement.projectionPool / Arrangement.sliceAt (SliceBasic.lean)",
         "last-coordinate projection image and symbol slice"},
        {"Graph::slice_boundary_outside",
         "Arrangement.slice_identity (SliceIdentityResearch.lean)",
         "|N(S)| = (n-k+1)*|P| - |S| + sum_s |sliceBdryOutside S s|"},
        {"Graph::core_checks(defect recurrence)",
         "Arrangement.defect_slice_recurrence (HullSliceRecurrence.lean)",
         "D(S) = (|S|-|P|) + sum_s D(Q_s)"},
        {"Graph::slice_checks(symbol exclusion)",
         "Arrangement.symbol_exclusion (A105SymbolExclusion.lean)",
         "(k-1) + |Q_{s0}| <= |sliceBdryOutside S s| + |P|"},
        {"Graph::collision_report",
         "Arrangement.cross_collisions (ArrangementExtraconnectivity.lean)",
         "X(V) = sum_{w in N(V)} (multiplicity(w) - 1)"},
    };
    return bindings;
}

class Graph {
  public:
    Graph(const int alphabet, const int dimension)
        : n_(alphabet), k_(dimension) {
        if (n_ < 0 || k_ < 0)
            throw std::invalid_argument("A(n,k) requires n,k >= 0");
        if (k_ > n_)
            throw std::invalid_argument("A(n,k) requires k <= n");
    }

    [[nodiscard]] int n() const noexcept { return n_; }
    [[nodiscard]] int k() const noexcept { return k_; }

    [[maybe_unused]] [[nodiscard]] std::size_t vertex_count() const {
        std::size_t count = 1;
        for (int i = 0; i < k_; ++i)
            count *= static_cast<std::size_t>(n_ - i);
        return count;
    }

    void require_valid_word(const Word &word) const {
        if (static_cast<int>(word.size()) != k_) {
            std::ostringstream message;
            message << "expected word of length " << k_ << ", got "
                    << word.size();
            throw std::invalid_argument(message.str());
        }
        std::vector<bool> used(static_cast<std::size_t>(n_), false);
        for (const Symbol symbol : word) {
            if (symbol < 0 || symbol >= n_)
                throw std::invalid_argument("symbol outside [0,n)");
            if (used[static_cast<std::size_t>(symbol)])
                throw std::invalid_argument("word is not injective");
            used[static_cast<std::size_t>(symbol)] = true;
        }
    }

    [[maybe_unused]] [[nodiscard]] bool is_valid_word(const Word &word) const {
        try {
            require_valid_word(word);
            return true;
        } catch (const std::invalid_argument &) {
            return false;
        }
    }

    [[nodiscard]] bool is_valid_projection(const Word &word, const bool avoid,
                                           const Symbol forbidden) const {
        if (k_ == 0 || static_cast<int>(word.size()) != k_ - 1)
            return false;
        std::vector<bool> used(static_cast<std::size_t>(n_), false);
        for (const Symbol symbol : word) {
            if (symbol < 0 || symbol >= n_)
                return false;
            if (used[static_cast<std::size_t>(symbol)])
                return false;
            if (avoid && symbol == forbidden)
                return false;
            used[static_cast<std::size_t>(symbol)] = true;
        }
        return true;
    }

    [[nodiscard]] VertexSet make_set(const std::vector<Word> &words) const {
        WordSet set;
        for (const Word &word : words) {
            require_valid_word(word);
            set.insert(word);
        }
        return VertexSet(this, std::move(set));
    }

    [[nodiscard]] VertexSet
    make_set(const std::initializer_list<Word> words) const {
        return make_set(std::vector<Word>(words));
    }

    [[nodiscard]] WordSet vertices() const {
        WordSet result;
        Word prefix;
        std::vector<bool> used(static_cast<std::size_t>(n_), false);
        enumerate(prefix, used, result);
        return result;
    }

    [[maybe_unused]] [[nodiscard]] bool adjacent(const Word &lhs,
                                                 const Word &rhs) const {
        require_valid_word(lhs);
        require_valid_word(rhs);
        return hamming_distance(lhs, rhs) == 1;
    }

    [[nodiscard]] static std::size_t hamming_distance(const Word &lhs,
                                                      const Word &rhs) {
        if (lhs.size() != rhs.size())
            throw std::invalid_argument(
                "hamming_distance requires equal-length words");
        std::size_t distance = 0;
        for (std::size_t i = 0; i < lhs.size(); ++i)
            if (lhs[i] != rhs[i])
                ++distance;
        return distance;
    }

    [[nodiscard]] WordSet neighbors(const Word &word) const {
        require_valid_word(word);
        WordSet result;
        std::vector<bool> used(static_cast<std::size_t>(n_), false);
        for (const Symbol symbol : word)
            used[static_cast<std::size_t>(symbol)] = true;
        for (int position = 0; position < k_; ++position) {
            Word candidate = word;
            for (Symbol symbol = 0; symbol < n_; ++symbol) {
                if (used[static_cast<std::size_t>(symbol)])
                    continue;
                candidate[static_cast<std::size_t>(position)] = symbol;
                result.insert(candidate);
            }
        }
        return result;
    }

    [[nodiscard]] Word project(const Word &word, const int coordinate) const {
        require_valid_word(word);
        if (coordinate < 0 || coordinate >= k_)
            throw std::invalid_argument("coordinate outside [0,k)");
        Word result;
        result.reserve(static_cast<std::size_t>(k_ - 1));
        for (int position = 0; position < k_; ++position)
            if (position != coordinate)
                result.push_back(word[static_cast<std::size_t>(position)]);
        return result;
    }

    [[nodiscard]] Word project_last(const Word &word) const {
        return project(word, k_ - 1);
    }

    [[nodiscard]] Symbol last_symbol(const Word &word) const {
        require_valid_word(word);
        if (k_ == 0)
            throw std::invalid_argument("last_symbol requires k >= 1");
        return word.back();
    }

    [[nodiscard]] Word append_last(const Word &prefix,
                                   const Symbol symbol) const {
        if (k_ == 0 || !is_valid_projection(prefix, true, symbol))
            throw std::invalid_argument(
                "append_last requires an injective length-(k-1) word avoiding "
                "the appended symbol");
        Word result = prefix;
        result.push_back(symbol);
        return result;
    }

    [[nodiscard]] WordSet roots(const VertexSet &set,
                                const int coordinate) const {
        if (coordinate < 0 || coordinate >= k_)
            throw std::invalid_argument("coordinate outside [0,k)");
        WordSet result;
        std::transform(
            set.begin(), set.end(), std::inserter(result, result.end()),
            [&](const Word &word) { return project(word, coordinate); });
        return result;
    }

    [[nodiscard]] std::size_t unique_roots(const VertexSet &set,
                                           const int coordinate) const {
        return roots(set, coordinate).size();
    }

    [[nodiscard]] std::size_t sum_unique_roots(const VertexSet &set) const {
        std::size_t total = 0;
        for (int coordinate = 0; coordinate < k_; ++coordinate)
            total += unique_roots(set, coordinate);
        return total;
    }

    [[nodiscard]] std::size_t defect(const VertexSet &set) const {
        const std::size_t total = set.size() * static_cast<std::size_t>(k_);
        const std::size_t roots_total = sum_unique_roots(set);
        if (roots_total > total)
            throw std::logic_error("defect underflow");
        return total - roots_total;
    }

    // Lean: coord_boundary V p.
    [[nodiscard]] WordSet coordinate_boundary(const VertexSet &set,
                                              const int coordinate) const {
        require_coordinate(coordinate);
        WordSet boundary;
        for (const Word &word : set) {
            std::vector<bool> used(static_cast<std::size_t>(n_), false);
            for (const Symbol symbol : word)
                used[static_cast<std::size_t>(symbol)] = true;
            Word candidate = word;
            for (Symbol symbol = 0; symbol < n_; ++symbol) {
                if (used[static_cast<std::size_t>(symbol)])
                    continue;
                candidate[static_cast<std::size_t>(coordinate)] = symbol;
                if (!set.contains(candidate))
                    boundary.insert(candidate);
            }
        }
        return boundary;
    }

    [[nodiscard]] WordSet external_neighbors(const VertexSet &set) const {
        WordSet result;
        for (int coordinate = 0; coordinate < k_; ++coordinate) {
            const WordSet part = coordinate_boundary(set, coordinate);
            result.insert(part.begin(), part.end());
        }
        return result;
    }

    [[nodiscard]] std::size_t total_coord_edges(const VertexSet &set) const {
        std::size_t total = 0;
        for (int coordinate = 0; coordinate < k_; ++coordinate)
            total += coordinate_boundary(set, coordinate).size();
        return total;
    }

    [[nodiscard]] std::size_t cross_collisions(const VertexSet &set) const {
        const std::size_t total = total_coord_edges(set);
        const std::size_t boundary = external_neighbors(set).size();
        if (boundary > total)
            throw std::logic_error("cross_collisions underflow");
        return total - boundary;
    }

    [[nodiscard]] Metrics metrics(const VertexSet &set) const {
        Metrics result;
        result.size = set.size();
        result.unique_root_sum = sum_unique_roots(set);
        const std::size_t total = set.size() * static_cast<std::size_t>(k_);
        if (result.unique_root_sum > total)
            throw std::logic_error("defect underflow");
        result.defect = total - result.unique_root_sum;
        result.total_coord_edges = total_coord_edges(set);
        result.external_boundary = external_neighbors(set).size();
        if (result.external_boundary > result.total_coord_edges)
            throw std::logic_error("cross_collisions underflow");
        result.cross_collisions =
            result.total_coord_edges - result.external_boundary;
        result.potential =
            result.cross_collisions +
            static_cast<std::size_t>(n_ - k_ + 1) * result.defect;
        return result;
    }

    [[nodiscard]] std::map<Word, std::size_t>
    collision_multiplicities(const VertexSet &set) const {
        std::map<Word, std::size_t> counts;
        for (int coordinate = 0; coordinate < k_; ++coordinate)
            for (const Word &word : coordinate_boundary(set, coordinate))
                ++counts[word];
        return counts;
    }

    // Slice definitions (outer graph A(n,k), last coordinate removed leaves
    // A(n,k-1)).  See SliceBasic.lean and SliceIdentityResearch.lean.
    [[nodiscard]] WordSet projection_pool(const VertexSet &set) const {
        require_slice_dimension();
        WordSet pool;
        std::transform(set.begin(), set.end(), std::inserter(pool, pool.end()),
                       [&](const Word &word) { return project_last(word); });
        return pool;
    }

    [[nodiscard]] WordSet slice_at(const VertexSet &set,
                                   const Symbol symbol) const {
        require_slice_dimension();
        require_symbol(symbol);
        WordSet slice;
        for (const Word &word : set)
            if (last_symbol(word) == symbol)
                slice.insert(project_last(word));
        return slice;
    }

    // Lean: sliceBoundary s Q in A(n,k-1), with Q a set of projections that
    // avoid s.
    [[nodiscard]] WordSet slice_boundary(const Symbol symbol,
                                         const WordSet &slice) const {
        require_slice_dimension();
        require_symbol(symbol);
        if (std::any_of(slice.begin(), slice.end(), [&](const Word &word) {
                return !is_valid_projection(word, false, symbol);
            }))
            throw std::invalid_argument(
                "slice_boundary received an invalid projection");
        Graph inner(n_, k_ - 1);
        WordSet result;
        for (const Word &word : slice) {
            std::vector<bool> used(static_cast<std::size_t>(n_), false);
            for (const Symbol entry : word)
                used[static_cast<std::size_t>(entry)] = true;
            for (int position = 0; position < k_ - 1; ++position) {
                for (Symbol replacement = 0; replacement < n_; ++replacement) {
                    if (used[static_cast<std::size_t>(replacement)])
                        continue;
                    Word candidate = word;
                    candidate[static_cast<std::size_t>(position)] = replacement;
                    if (slice.find(candidate) != slice.end())
                        continue;
                    if (std::none_of(candidate.begin(), candidate.end(),
                                     [symbol](const Symbol entry) {
                                         return entry == symbol;
                                     }))
                        result.insert(candidate);
                }
            }
        }
        return result;
    }

    [[nodiscard]] WordSet slice_boundary_outside(const VertexSet &set,
                                                 const Symbol symbol) const {
        const WordSet pool = projection_pool(set);
        WordSet result = slice_boundary(symbol, slice_at(set, symbol));
        for (const Word &word : pool)
            result.erase(word);
        return result;
    }

    [[nodiscard]] std::size_t
    unoccupied_pool_ext_count(const VertexSet &set) const {
        require_slice_dimension();
        std::vector<bool> occupied(static_cast<std::size_t>(n_), false);
        for (const Word &word : set)
            occupied[static_cast<std::size_t>(word.back())] = true;
        const WordSet pool = projection_pool(set);
        std::size_t total = 0;
        for (const Word &word : pool) {
            std::vector<bool> used(static_cast<std::size_t>(n_), false);
            for (const Symbol symbol : word)
                used[static_cast<std::size_t>(symbol)] = true;
            for (Symbol symbol = 0; symbol < n_; ++symbol) {
                if (used[static_cast<std::size_t>(symbol)] ||
                    occupied[static_cast<std::size_t>(symbol)])
                    continue;
                const Word lift = append_last(word, symbol);
                if (!set.contains(lift))
                    ++total;
            }
        }
        return total;
    }

    [[nodiscard]] SliceReport slice_report(const VertexSet &set) const {
        require_slice_dimension();
        SliceReport report;
        report.size = set.size();
        report.slice_sizes.assign(static_cast<std::size_t>(n_), 0);
        const WordSet pool = projection_pool(set);
        report.pool_size = pool.size();
        std::size_t outside_sum = 0;
        for (Symbol symbol = 0; symbol < n_; ++symbol) {
            const WordSet slice = slice_at(set, symbol);
            const std::size_t slice_size = slice.size();
            report.slice_sizes[static_cast<std::size_t>(symbol)] = slice_size;
            report.max_slice_size = std::max(report.max_slice_size, slice_size);
            outside_sum += slice_boundary_outside(set, symbol).size();
        }
        report.slice_boundary_outside_sum = outside_sum;
        report.unoccupied_pool_ext = unoccupied_pool_ext_count(set);
        return report;
    }

    [[nodiscard]] std::vector<SpecCheck>
    core_checks(const VertexSet &set) const {
        std::vector<SpecCheck> checks;
        const Metrics m = metrics(set);
        const std::size_t total_edges = m.total_coord_edges;
        const std::size_t rhs_edges =
            m.unique_root_sum * static_cast<std::size_t>(n_ - k_ + 1);
        const std::size_t lhs_edges =
            total_edges + m.size * static_cast<std::size_t>(k_);
        checks.push_back({"total_coord_edges_eq",
                          "Arrangement.total_coord_edges_eq",
                          lhs_edges == rhs_edges,
                          "left=" + std::to_string(lhs_edges) +
                              " right=" + std::to_string(rhs_edges)});

        const std::size_t score_left = m.external_boundary + m.potential;
        const std::size_t score_right = m.size * static_cast<std::size_t>(k_) *
                                        static_cast<std::size_t>(n_ - k_);
        checks.push_back({"score_identity", "Arrangement.score_identity",
                          score_left == score_right,
                          "boundary+potential=" + std::to_string(score_left) +
                              " R*k*m=" + std::to_string(score_right)});

        const std::map<Word, std::size_t> multiplicities =
            collision_multiplicities(set);
        std::size_t multiplicity_excess = 0;
        for (const auto &[word, count] : multiplicities) {
            (void)word;
            if (count > 0)
                multiplicity_excess += count - 1;
        }
        checks.push_back({"external_neighbors_decomp",
                          "Arrangement.external_neighbors_decomp",
                          multiplicity_excess == m.cross_collisions,
                          "sum(mult-1)=" + std::to_string(multiplicity_excess) +
                              " X=" + std::to_string(m.cross_collisions)});
        return checks;
    }

    [[nodiscard]] std::vector<SpecCheck>
    slice_checks(const VertexSet &set) const {
        require_slice_dimension();
        std::vector<SpecCheck> checks;
        const SliceReport report = slice_report(set);
        const Graph inner(n_, k_ - 1);

        const std::size_t slice_sum = std::accumulate(
            report.slice_sizes.begin(), report.slice_sizes.end(),
            static_cast<std::size_t>(0));
        checks.push_back({"sum_card_sliceAt", "Arrangement.sum_card_sliceAt",
                          slice_sum == set.size(),
                          "sum slices=" + std::to_string(slice_sum) +
                              " |S|=" + std::to_string(set.size())});

        const WordSet pool = projection_pool(set);
        VertexSet inner_pool =
            inner.make_set(std::vector<Word>(pool.begin(), pool.end()));
        (void)inner_pool;

        std::size_t sum_inner_roots = 0;
        std::size_t sum_inner_defects = 0;
        for (Symbol symbol = 0; symbol < n_; ++symbol) {
            const WordSet slice = slice_at(set, symbol);
            VertexSet inner_slice =
                inner.make_set(std::vector<Word>(slice.begin(), slice.end()));
            sum_inner_roots += inner.sum_unique_roots(inner_slice);
            sum_inner_defects += inner.defect(inner_slice);
        }
        const std::size_t outer_roots = sum_unique_roots(set);
        const std::size_t expected_roots = report.pool_size + sum_inner_roots;
        checks.push_back(
            {"sum_unique_roots_slice", "Arrangement.sum_unique_roots_slice",
             outer_roots == expected_roots,
             "U(S)=" + std::to_string(outer_roots) +
                 " |P|+sum U(Q_s)=" + std::to_string(expected_roots)});

        const std::size_t expected_defect =
            (set.size() - report.pool_size) + sum_inner_defects;
        const std::size_t outer_defect = defect(set);
        checks.push_back(
            {"defect_slice_recurrence", "Arrangement.defect_slice_recurrence",
             outer_defect == expected_defect,
             "D(S)=" + std::to_string(outer_defect) +
                 " (|S|-|P|)+sum D(Q_s)=" + std::to_string(expected_defect)});

        const std::size_t slice_identity_value =
            static_cast<std::size_t>(n_ - k_ + 1) * report.pool_size -
            set.size() + report.slice_boundary_outside_sum;
        const std::size_t boundary = metrics(set).external_boundary;
        checks.push_back({"slice_identity", "Arrangement.slice_identity",
                          boundary == slice_identity_value,
                          "|N(S)|=" + std::to_string(boundary) + " identity=" +
                              std::to_string(slice_identity_value)});

        bool symbol_exclusion_ok = true;
        std::string symbol_exclusion_detail;
        if (n_ >= k_ + 1) {
            for (Symbol s0 = 0; s0 < n_ && symbol_exclusion_ok; ++s0) {
                const WordSet base_slice = slice_at(set, s0);
                for (Symbol s = 0; s < n_ && symbol_exclusion_ok; ++s) {
                    if (s == s0)
                        continue;
                    const WordSet slice = slice_at(set, s);
                    if (slice.empty())
                        continue;
                    const std::size_t lhs =
                        static_cast<std::size_t>(k_ - 1) + base_slice.size();
                    const std::size_t rhs =
                        slice_boundary_outside(set, s).size() +
                        report.pool_size;
                    if (lhs > rhs) {
                        symbol_exclusion_ok = false;
                        symbol_exclusion_detail =
                            "s=" + std::to_string(s) +
                            " s0=" + std::to_string(s0) +
                            " lhs=" + std::to_string(lhs) +
                            " rhs=" + std::to_string(rhs);
                    }
                    for (const Word &q : slice) {
                        const bool avoids = std::none_of(
                            q.begin(), q.end(),
                            [s0](const Symbol entry) { return entry == s0; });
                        const std::size_t bound =
                            avoids ? lhs
                                   : static_cast<std::size_t>(k_ - 2) *
                                             static_cast<std::size_t>(n_ - k_) +
                                         1 + base_slice.size();
                        if (bound > rhs) {
                            symbol_exclusion_ok = false;
                            symbol_exclusion_detail =
                                "sharper bound failed at s=" +
                                std::to_string(s) +
                                " s0=" + std::to_string(s0) +
                                " bound=" + std::to_string(bound) +
                                " rhs=" + std::to_string(rhs);
                            break;
                        }
                    }
                }
            }
        }
        checks.push_back({"symbol_exclusion", "Arrangement.symbol_exclusion",
                          symbol_exclusion_ok,
                          symbol_exclusion_detail.empty()
                              ? "all nonempty slices checked"
                              : symbol_exclusion_detail});

        const std::size_t unoccupied_from_slices =
            static_cast<std::size_t>(n_ - k_) * report.pool_size;
        checks.push_back(
            {"card_unoccupiedPoolExt_bound",
             "Arrangement.card_unoccupiedPoolExt / "
             "unoccupied_slice_boundary_lower_bound",
             report.unoccupied_pool_ext <= boundary &&
                 report.unoccupied_pool_ext <= unoccupied_from_slices,
             "unoccupied=" + std::to_string(report.unoccupied_pool_ext) +
                 " boundary=" + std::to_string(boundary)});
        return checks;
    }

    [[nodiscard]] CollisionReport collision_report(const VertexSet &set) const {
        CollisionReport report;
        report.cross_collisions = cross_collisions(set);
        report.multiplicities = collision_multiplicities(set);
        const WordSet boundary = external_neighbors(set);
        std::vector<Word> words(set.begin(), set.end());
        for (std::size_t i = 0; i < words.size(); ++i) {
            for (std::size_t j = i + 1; j < words.size(); ++j) {
                if (hamming_distance(words[i], words[j]) != 2)
                    continue;
                ++report.distance_two_pairs;
                const WordSet left = neighbors(words[i]);
                const WordSet right = neighbors(words[j]);
                std::size_t common = 0;
                for (const Word &candidate : left) {
                    if (right.find(candidate) == right.end())
                        continue;
                    ++common;
                    if (boundary.find(candidate) != boundary.end()) {
                        ++report.external_distance_two_incidences;
                    }
                }
                report.max_distance_two_common_neighbors =
                    std::max(report.max_distance_two_common_neighbors, common);
            }
        }
        // square_connected / open_square decomposition of X, mirroring
        // Engine::collision_split in src/arr.cpp.  For an exterior vertex w
        // let D(w) be the coordinates p whose w-line meets S, so that
        // X = sum_w (|D(w)| - 1) = total_coord_edges - |boundary|.  Two
        // directions p, q in D(w) are bridged when some u in S on w's p-line
        // and v in S on w's q-line complete the fourth square corner
        // z = (u_p, v_q, w_{-pq}) into S.  A spanning forest of the bridge
        // graph on D(w) contributes |D(w)| - c units to square_connected, and
        // the remaining c - 1 units are open squares.
        for (const Word &w : boundary) {
            std::vector<int> dirs;
            std::vector<std::vector<Symbol>> sources;
            for (int coordinate = 0; coordinate < k_; ++coordinate) {
                std::vector<Symbol> src;
                Word candidate = w;
                for (Symbol symbol = 0; symbol < n_; ++symbol) {
                    if (symbol == w[static_cast<std::size_t>(coordinate)])
                        continue;
                    bool fresh = true;
                    for (int other = 0; other < k_; ++other)
                        if (other != coordinate &&
                            w[static_cast<std::size_t>(other)] == symbol) {
                            fresh = false;
                            break;
                        }
                    if (!fresh)
                        continue;
                    candidate[static_cast<std::size_t>(coordinate)] = symbol;
                    if (set.contains(candidate))
                        src.push_back(symbol);
                }
                if (!src.empty()) {
                    dirs.push_back(coordinate);
                    sources.push_back(std::move(src));
                }
            }
            const std::size_t mu = dirs.size();
            if (mu < 2)
                continue;
            std::vector<std::vector<char>> bridged(
                mu, std::vector<char>(mu, static_cast<char>(0)));
            for (std::size_t i = 0; i < mu; ++i)
                for (std::size_t j = i + 1; j < mu; ++j) {
                    for (const Symbol a : sources[i]) {
                        for (const Symbol b : sources[j]) {
                            Word corner = w;
                            corner[static_cast<std::size_t>(dirs[i])] = a;
                            corner[static_cast<std::size_t>(dirs[j])] = b;
                            if (set.contains(corner)) {
                                bridged[i][j] = bridged[j][i] = 1;
                                break;
                            }
                        }
                        if (bridged[i][j])
                            break;
                    }
                }
            std::vector<char> seen(mu, static_cast<char>(0));
            std::size_t components = 0;
            for (std::size_t i = 0; i < mu; ++i) {
                if (seen[i])
                    continue;
                ++components;
                seen[i] = 1;
                std::vector<std::size_t> stack{i};
                while (!stack.empty()) {
                    const std::size_t at = stack.back();
                    stack.pop_back();
                    for (std::size_t j = 0; j < mu; ++j)
                        if (bridged[at][j] && !seen[j]) {
                            seen[j] = 1;
                            stack.push_back(j);
                        }
                }
            }
            report.square_connected_collisions += mu - components;
            report.open_square_collisions += components - 1;
        }
        if (report.square_connected_collisions +
                report.open_square_collisions !=
            report.cross_collisions)
            throw std::logic_error(
                "square_connected/open_square split does not sum to X");
        return report;
    }

    [[nodiscard]] std::vector<SpecCheck>
    collision_checks(const VertexSet &set) const {
        std::vector<SpecCheck> checks;
        const CollisionReport report = collision_report(set);
        checks.push_back(
            {"collision_multiplicity_decomposition",
             "Arrangement.cross_collisions",
             report.cross_collisions <= report.external_distance_two_incidences,
             "X=" + std::to_string(report.cross_collisions) +
                 " distance2_external_incidences=" +
                 std::to_string(report.external_distance_two_incidences)});
        checks.push_back(
            {"distance2_common_neighbors_at_most_two",
             "grid distance-2 rectangle bound (background; not a Lean name)",
             report.max_distance_two_common_neighbors <= 2,
             "max_common_neighbors=" +
                 std::to_string(report.max_distance_two_common_neighbors)});
        checks.push_back(
            {"square_connected_open_square_split",
             "square_connected + open_square = X (background; not a Lean name)",
             report.square_connected_collisions +
                     report.open_square_collisions ==
                 report.cross_collisions,
             "X=" + std::to_string(report.cross_collisions) +
                 " square_connected=" +
                 std::to_string(report.square_connected_collisions) +
                 " open_square=" +
                 std::to_string(report.open_square_collisions)});
        return checks;
    }

    // S_n symbol transposition (a b) applied in every coordinate.  This is an
    // automorphism of A(n,k): it preserves injectivity, cardinality, boundary,
    // defect, and cross collisions.
    [[nodiscard]] VertexSet apply_symbol_transposition(const VertexSet &set,
                                                       const Symbol a,
                                                       const Symbol b) const {
        require_symbol(a);
        require_symbol(b);
        WordSet transformed;
        for (const Word &word : set) {
            Word next = word;
            for (Symbol &symbol : next) {
                if (symbol == a)
                    symbol = b;
                else if (symbol == b)
                    symbol = a;
            }
            transformed.insert(std::move(next));
        }
        return VertexSet(this, std::move(transformed));
    }

    // One-way symbol shift C_{b->a}.  Words containing both or neither of a,b
    // stay fixed, and so do words containing a but not b.  A word containing b
    // but not a moves to its image under (a b), unless that image is already in
    // the set (then the word stays, so the result has the same cardinality).
    // This is a genuine compression-style move, not the bilateral swap, which
    // is an involution and so cannot be boundary-monotone on average.
    [[maybe_unused]] [[nodiscard]] VertexSet
    symbol_shift(const VertexSet &set, const Symbol a, const Symbol b) const {
        require_symbol(a);
        require_symbol(b);
        WordSet shifted;
        for (const Word &word : set) {
            const bool has_a =
                std::find(word.begin(), word.end(), a) != word.end();
            const bool has_b =
                std::find(word.begin(), word.end(), b) != word.end();
            Word next = word;
            if (has_b && !has_a) {
                std::replace(next.begin(), next.end(), b, a);
                if (set.contains(next))
                    next = word;
            }
            shifted.insert(std::move(next));
        }
        return VertexSet(this, std::move(shifted));
    }

    // Guarded compression from scripts/dual_compression_check.py: for each
    // word containing b but not a, replace b by a; skip words containing a.
    // Returns nullopt if the replacement would create a duplicate word.
    [[nodiscard]] std::optional<VertexSet>
    guarded_b_to_a(const VertexSet &set, const Symbol a, const Symbol b) const {
        require_symbol(a);
        require_symbol(b);
        WordSet transformed;
        for (const Word &word : set) {
            const bool has_a =
                std::find(word.begin(), word.end(), a) != word.end();
            const bool has_b =
                std::find(word.begin(), word.end(), b) != word.end();
            Word next = word;
            if (has_b && !has_a)
                std::replace(next.begin(), next.end(), b, a);
            if (!transformed.insert(std::move(next)).second)
                return std::nullopt;
        }
        return VertexSet(this, std::move(transformed));
    }

    // Push-up repair from scripts/dual_compression_check.py: replace b by a
    // when a is absent; apply the full transposition (a b) when both occur.
    [[nodiscard]] std::optional<VertexSet>
    push_repair_b_to_a(const VertexSet &set, const Symbol a,
                       const Symbol b) const {
        require_symbol(a);
        require_symbol(b);
        WordSet transformed;
        for (const Word &word : set) {
            const bool has_a =
                std::find(word.begin(), word.end(), a) != word.end();
            const bool has_b =
                std::find(word.begin(), word.end(), b) != word.end();
            Word next = word;
            if (has_b && has_a) {
                for (Symbol &symbol : next) {
                    if (symbol == a)
                        symbol = b;
                    else if (symbol == b)
                        symbol = a;
                }
            } else if (has_b && !has_a) {
                std::replace(next.begin(), next.end(), b, a);
            }
            if (!transformed.insert(std::move(next)).second)
                return std::nullopt;
        }
        return VertexSet(this, std::move(transformed));
    }

  private:
    int n_;
    int k_;

    void require_symbol(const Symbol symbol) const {
        if (symbol < 0 || symbol >= n_)
            throw std::invalid_argument("symbol outside [0,n)");
    }

    void require_coordinate(const int coordinate) const {
        if (coordinate < 0 || coordinate >= k_)
            throw std::invalid_argument("coordinate outside [0,k)");
    }

    void require_slice_dimension() const {
        if (k_ < 1)
            throw std::invalid_argument(
                "last-coordinate slice definitions require k >= 1");
    }

    void enumerate(Word &prefix, std::vector<bool> &used,
                   WordSet &result) const {
        if (static_cast<int>(prefix.size()) == k_) {
            result.insert(prefix);
            return;
        }
        for (Symbol symbol = 0; symbol < n_; ++symbol) {
            if (used[static_cast<std::size_t>(symbol)])
                continue;
            used[static_cast<std::size_t>(symbol)] = true;
            prefix.push_back(symbol);
            enumerate(prefix, used, result);
            prefix.pop_back();
            used[static_cast<std::size_t>(symbol)] = false;
        }
    }
};

} // namespace arrangement::finite

#endif
