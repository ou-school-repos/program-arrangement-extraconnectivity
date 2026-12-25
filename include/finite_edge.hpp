#ifndef FINITE_EDGE_HPP
#define FINITE_EDGE_HPP

// Spec-pinned edge-isoperimetry, h-extra edge connectivity (lambda_h), and
// h-restricted edge connectivity (lambda^(h)) for arrangement graphs A(n,k).
//
// Lean bindings (proofs/Arrangement/EdgeZeroSlackBasic.lean and
// EdgeZeroSlackCuts.lean):
//   edge_metrics                  -> Arrangement.EdgeConnectivity.edgeBdry
//   edge_checks (simple bound)    -> edgeBdry_ge_simple
//   edge_checks (profile floor)   -> edge_profile_lower_bound
//   fiber_clique                  -> fiberClique / fiberCliqueCut_spec

#include "finite_alphabet.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace arrangement::finite {

struct EdgeMetrics {
    std::size_t size = 0;
    std::size_t internal_edges = 0;
    std::size_t edge_boundary = 0;
    std::size_t min_internal_degree = 0;
    std::size_t min_outside_degree = 0;
    // min(delta(G[S]), delta(G[V \ S])) when 1 <= |S| < |V|; 0 otherwise.
    // For a nonempty proper subset S, d_E(S) is an h-restricted edge cut iff
    // h <= min_surviving_degree.
    std::size_t min_surviving_degree = 0;
};

// Exact edge metrics computed directly from Graph::neighbors without
// materializing V(A(n,k)), so it scales to A(10,5), A(12,6), etc.
[[nodiscard]] inline EdgeMetrics edge_metrics(const Graph &graph,
                                              const VertexSet &set) {
    EdgeMetrics out;
    out.size = set.size();
    const std::size_t k = static_cast<std::size_t>(graph.k());
    const std::size_t m = static_cast<std::size_t>(graph.n() - graph.k());
    const std::size_t deg = k * m;
    const std::size_t total_vertices = graph.vertex_count();

    if (set.empty()) {
        out.min_outside_degree = deg;
        return out;
    }

    std::size_t twice_internal = 0;
    std::size_t min_in = deg;
    std::map<Word, std::size_t> outside_hits;
    for (const Word &u : set) {
        const WordSet adj = graph.neighbors(u);
        std::size_t in_deg = 0;
        for (const Word &v : adj) {
            if (set.contains(v)) {
                ++in_deg;
            } else {
                ++outside_hits[v];
            }
        }
        twice_internal += in_deg;
        out.edge_boundary += adj.size() - in_deg;
        min_in = std::min(min_in, in_deg);
    }
    out.internal_edges = twice_internal / 2;
    out.min_internal_degree = min_in;

    if (set.size() == total_vertices) {
        out.min_outside_degree = 0;
        out.min_surviving_degree = 0;
        return out;
    }

    // Any vertex outside N[S] retains full degree `deg`, while every vertex in
    // N(S) has surviving degree `deg - outside_hits[v] < deg`.
    std::size_t min_out = deg;
    for (const auto &[word, hits] : outside_hits) {
        (void)word;
        min_out = std::min(min_out, deg - hits);
    }
    out.min_outside_degree = min_out;
    out.min_surviving_degree = std::min(min_in, min_out);
    return out;
}

// Named identity and inequality checks pinned to the EdgeZeroSlack*.lean files.
[[nodiscard]] inline std::vector<SpecCheck> edge_checks(const Graph &graph,
                                                        const VertexSet &set) {
    std::vector<SpecCheck> checks;
    const EdgeMetrics em = edge_metrics(graph, set);
    const std::size_t k = static_cast<std::size_t>(graph.k());
    const std::size_t m = static_cast<std::size_t>(graph.n() - graph.k());
    const std::size_t R = em.size;

    const std::size_t deg_lhs = em.edge_boundary + 2 * em.internal_edges;
    const std::size_t deg_rhs = R * k * m;
    checks.push_back({"edge_degree_sum",
                      "Arrangement.EdgeConnectivity.card_nbrs",
                      deg_lhs == deg_rhs,
                      "bdry+2e=" + std::to_string(deg_lhs) +
                          " Rkm=" + std::to_string(deg_rhs)});

    std::size_t fiber_sq_sum = 0;
    for (int p = 0; p < graph.k(); ++p) {
        std::map<Word, std::size_t> counts;
        for (const Word &w : set)
            ++counts[graph.project(w, p)];
        for (const auto &[root, cnt] : counts) {
            (void)root;
            fiber_sq_sum += cnt * cnt;
        }
    }
    const std::size_t fib_lhs = em.edge_boundary + fiber_sq_sum;
    const std::size_t fib_rhs = k * (m + 1) * R;
    checks.push_back({"edge_fiber_squares",
                      "edge boundary = k(m+1)R - sum f_p(r)^2",
                      fib_lhs == fib_rhs,
                      "bdry+sum(f^2)=" + std::to_string(fib_lhs) +
                          " k(m+1)R=" + std::to_string(fib_rhs)});

    const std::size_t complete_edges = R > 0 ? R * (R - 1) : 0;
    checks.push_back({"edgeBdry_ge_simple",
                      "Arrangement.EdgeConnectivity.edgeBdry_ge_simple",
                      deg_rhs <= em.edge_boundary + complete_edges,
                      "Rkm=" + std::to_string(deg_rhs) + " bdry+R(R-1)=" +
                          std::to_string(em.edge_boundary + complete_edges)});

    const std::size_t U = graph.sum_unique_roots(set);
    checks.push_back({"edge_ge_total_coord_edges", "|d_E S| + kR >= (m+1)U(S)",
                      (m + 1) * U <= em.edge_boundary + k * R,
                      "(m+1)U=" + std::to_string((m + 1) * U) + " bdry+kR=" +
                          std::to_string(em.edge_boundary + k * R)});

    if (k >= 2 && m >= 1 && R >= 1 && 2 * R <= graph.vertex_count()) {
        const std::size_t h = std::min(m, R - 1);
        const std::size_t floor = (h + 1) * (k * m - h);
        checks.push_back(
            {"edge_profile_lower_bound",
             "Arrangement.EdgeConnectivity.edge_profile_lower_bound",
             floor <= em.edge_boundary,
             "floor=" + std::to_string(floor) +
                 " bdry=" + std::to_string(em.edge_boundary)});
    }
    return checks;
}

// ============================================================================
// Candidate Witnesses & Exact Closed Forms
// ============================================================================

[[nodiscard]] inline long long
fiber_clique_edge_formula(const int n, const int k, const int h) {
    const long long m = n - k;
    return static_cast<long long>(h + 1) * (static_cast<long long>(k) * m - h);
}

// (h + 1)-clique inside a single coordinate-0 fiber (0 <= h <= n - k).
// Lean: Arrangement.EdgeConnectivity.fiberClique.
[[nodiscard]] inline VertexSet fiber_clique(const Graph &graph, const int h) {
    const int k = graph.k();
    const int m = graph.n() - k;
    if (k < 1 || h < 0 || h > m)
        throw std::invalid_argument(
            "fiber_clique requires k >= 1 and 0 <= h <= n - k");
    Word base(static_cast<std::size_t>(k));
    for (int p = 0; p < k; ++p)
        base[static_cast<std::size_t>(p)] = p;
    std::vector<Word> words{base};
    words.reserve(static_cast<std::size_t>(h) + 1);
    for (int i = 0; i < h; ++i) {
        Word w = base;
        w[0] = k + i;
        words.push_back(std::move(w));
    }
    return graph.make_set(words);
}

[[nodiscard]] inline long long pendant_fiber_clique_edge_formula(const int n,
                                                                 const int k) {
    const long long m = n - k;
    return (m + 1) * static_cast<long long>(k - 1) * m +
           static_cast<long long>(k) * m - 2;
}

// Full fiber clique K_{m+1} plus one adjacent leaf (volume m + 2).
// Demonstrates an (m + 1)-extra edge cut that is NOT (m + 1)-restricted
// (its leaf has internal degree 1).
[[nodiscard]] inline VertexSet pendant_fiber_clique(const Graph &graph) {
    const int k = graph.k();
    const int m = graph.n() - k;
    if (k < 2 || m < 1)
        throw std::invalid_argument(
            "pendant_fiber_clique requires k >= 2 and n - k >= 1");
    const WordSet clique = fiber_clique(graph, m).words();
    std::vector<Word> words(clique.begin(), clique.end());
    Word leaf(static_cast<std::size_t>(k));
    for (int p = 0; p < k; ++p)
        leaf[static_cast<std::size_t>(p)] = p;
    leaf[1] = k;
    words.push_back(std::move(leaf));
    return graph.make_set(words);
}

// Exact edge boundary of `full_rows` full rows inside an A(m + 2, 2) coset of
// A(n, k) (k >= 2, 1 <= full_rows <= m + 2):
//   R = full_rows * (m + 1),
//   |d_E S| = m * full_rows * ((k - 2) * (m + 1) + (m + 2 - full_rows)).
// For k = 3, full_rows = m + 1 and full_rows = m + 2 tie at m(m + 1)(m + 2),
// producing a length-(2m + 1) plateau for R in [m(m + 1) + 2, (m + 1)(m + 2)].
[[nodiscard]] inline long long coset_row_edge_formula(const int n, const int k,
                                                      const int full_rows) {
    const long long m = n - k;
    const long long t = full_rows;
    return m * t * (static_cast<long long>(k - 2) * (m + 1) + (m + 2 - t));
}

// `full_rows` full rows plus `partial_size` vertices of the next row inside
// the A(m + 2, 2) coset of A(n, k) with coordinates 0..k-3 frozen to 0..k-3.
[[nodiscard]] inline VertexSet coset_row_prefix(const Graph &graph,
                                                const int full_rows,
                                                const int partial_size = 0) {
    const int n = graph.n();
    const int k = graph.k();
    const int m = n - k;
    if (k < 2 || m < 1)
        throw std::invalid_argument(
            "coset_row_prefix requires k >= 2 and n - k >= 1");
    if (full_rows < 0 || full_rows > m + 2 || partial_size < 0 ||
        partial_size > m + 1 || (full_rows == m + 2 && partial_size > 0))
        throw std::invalid_argument("coset_row_prefix parameters out of range");

    const int base = k - 2;
    Word prefix(static_cast<std::size_t>(k), 0);
    for (int p = 0; p < base; ++p)
        prefix[static_cast<std::size_t>(p)] = p;

    std::vector<Word> words;
    words.reserve(static_cast<std::size_t>(full_rows) *
                      static_cast<std::size_t>(m + 1) +
                  static_cast<std::size_t>(partial_size));
    for (int row = 0; row < full_rows; ++row) {
        const int row_sym = base + row;
        for (int col = 0; col < m + 2; ++col) {
            if (col == row)
                continue;
            Word w = prefix;
            w[static_cast<std::size_t>(base)] = row_sym;
            w[static_cast<std::size_t>(base + 1)] = base + col;
            words.push_back(std::move(w));
        }
    }
    if (partial_size > 0) {
        const int row = full_rows;
        const int row_sym = base + row;
        std::vector<int> cols;
        for (int col = row + 1; col < m + 2; ++col)
            cols.push_back(col);
        for (int col = 0; col < row; ++col)
            cols.push_back(col);
        for (int idx = 0; idx < partial_size; ++idx) {
            Word w = prefix;
            w[static_cast<std::size_t>(base)] = row_sym;
            w[static_cast<std::size_t>(base + 1)] =
                base + cols[static_cast<std::size_t>(idx)];
            words.push_back(std::move(w));
        }
    }
    return graph.make_set(words);
}

// ============================================================================
// Exact Stabilizer-Pruned Small-Graph Scanner for Theta_{n,k}(R),
// lambda_h(A(n,k)), and lambda^(h)(A(n,k)).
//
// Pass max_r = vertex_count / 2 (e.g., 6 for A(4,2), 10 for A(5,2), 12 for
// A(4,3)) to certify global lambda_h and lambda^(h), including h = m + 1
// divergence where any (m + 1)-restricted component needs size >= m + 3.
// ============================================================================

struct EdgeScanResult {
    static constexpr int kInf = std::numeric_limits<int>::max();

    int n = 0;
    int k = 0;
    int vertex_count = 0;
    int max_r = 0;
    std::uint64_t evaluated_leaves = 0;

    std::vector<int> min_edge_boundary;
    std::vector<std::vector<Word>> min_edge_witness;

    std::vector<int> lambda_extra;
    std::vector<int> lambda_extra_r;
    std::vector<int> lambda_restricted;
    std::vector<int> lambda_restricted_r;
};

[[nodiscard]] inline EdgeScanResult
scan_edge_connectivity(const int n, const int k, const int max_r,
                       const std::uint64_t leaf_cap = 60'000'000) {
    if (k < 1 || n <= k || max_r < 1)
        throw std::invalid_argument(
            "scan_edge_connectivity requires 1 <= k < n and max_r >= 1");

    const Graph graph(n, k);
    const WordSet all_set = graph.vertices();
    const std::vector<Word> vertices(all_set.begin(), all_set.end());
    const int vertex_count = static_cast<int>(vertices.size());
    const int eff_max_r = std::min(max_r, vertex_count);
    const int m = n - k;
    const int km = k * m;

    for (int p = 0; p < k; ++p)
        if (vertices.front()[static_cast<std::size_t>(p)] != p)
            throw std::logic_error(
                "expected vertices[0] to be (0, 1, ..., k-1)");

    std::map<Word, int> id_of;
    for (int id = 0; id < vertex_count; ++id)
        id_of[vertices[static_cast<std::size_t>(id)]] = id;

    std::vector<std::vector<int>> adj(static_cast<std::size_t>(vertex_count));
    for (int id = 0; id < vertex_count; ++id) {
        const WordSet nbs =
            graph.neighbors(vertices[static_cast<std::size_t>(id)]);
        adj[static_cast<std::size_t>(id)].reserve(nbs.size());
        for (const Word &nb : nbs)
            adj[static_cast<std::size_t>(id)].push_back(id_of.at(nb));
    }

    EdgeScanResult res;
    res.n = n;
    res.k = k;
    res.vertex_count = vertex_count;
    res.max_r = eff_max_r;
    res.min_edge_boundary.assign(static_cast<std::size_t>(eff_max_r) + 1,
                                 EdgeScanResult::kInf);
    res.min_edge_witness.resize(static_cast<std::size_t>(eff_max_r) + 1);

    const int h_count = std::min(eff_max_r, vertex_count / 2);
    res.lambda_extra.assign(static_cast<std::size_t>(h_count),
                            EdgeScanResult::kInf);
    res.lambda_extra_r.assign(static_cast<std::size_t>(h_count), 0);
    res.lambda_restricted.assign(static_cast<std::size_t>(h_count),
                                 EdgeScanResult::kInf);
    res.lambda_restricted_r.assign(static_cast<std::size_t>(h_count), 0);

    std::vector<char> in_set(static_cast<std::size_t>(vertex_count), 0);
    std::vector<int> deg_in_s(static_cast<std::size_t>(vertex_count), 0);
    std::vector<char> visited(static_cast<std::size_t>(vertex_count), 0);
    std::vector<int> bfs_queue;
    bfs_queue.reserve(static_cast<std::size_t>(vertex_count));

    const auto min_component_size = [&](const char flag) -> int {
        std::fill(visited.begin(), visited.end(), static_cast<char>(0));
        int smallest = vertex_count + 1;
        for (int start = 0; start < vertex_count; ++start) {
            if (in_set[static_cast<std::size_t>(start)] != flag ||
                visited[static_cast<std::size_t>(start)] != 0)
                continue;
            visited[static_cast<std::size_t>(start)] = 1;
            bfs_queue.clear();
            bfs_queue.push_back(start);
            for (std::size_t head = 0; head < bfs_queue.size(); ++head) {
                const int u = bfs_queue[head];
                for (const int nb : adj[static_cast<std::size_t>(u)]) {
                    if (in_set[static_cast<std::size_t>(nb)] == flag &&
                        visited[static_cast<std::size_t>(nb)] == 0) {
                        visited[static_cast<std::size_t>(nb)] = 1;
                        bfs_queue.push_back(nb);
                    }
                }
            }
            smallest = std::min(smallest, static_cast<int>(bfs_queue.size()));
        }
        return smallest == vertex_count + 1 ? 0 : smallest;
    };

    for (int R = 1; R <= eff_max_r; ++R) {
        std::fill(in_set.begin(), in_set.end(), static_cast<char>(0));
        std::fill(deg_in_s.begin(), deg_in_s.end(), 0);
        std::vector<int> chosen{0};
        in_set[0] = 1;
        for (const int nb : adj[0])
            ++deg_in_s[static_cast<std::size_t>(nb)];
        int internal_edges = 0;

        std::vector<int> disagreement(static_cast<std::size_t>(k), 0);
        std::vector<int> outside_freq(static_cast<std::size_t>(m), 0);
        const auto can_reach_canonical = [&](const int need) {
            for (int p = 0; p + 1 < k; ++p)
                if (disagreement[static_cast<std::size_t>(p)] + need <
                    disagreement[static_cast<std::size_t>(p + 1)])
                    return false;
            for (int s = 0; s + 1 < m; ++s)
                if (outside_freq[static_cast<std::size_t>(s)] + need <
                    outside_freq[static_cast<std::size_t>(s + 1)])
                    return false;
            return true;
        };

        const auto rec = [&](const auto &self, const int begin) -> void {
            const int depth = static_cast<int>(chosen.size());
            if (depth == R) {
                if (++res.evaluated_leaves > leaf_cap)
                    throw std::invalid_argument(
                        "exact edge scan exceeded leaf cap; lower max_r");
                const int bdry = km * R - 2 * internal_edges;
                if (bdry < res.min_edge_boundary[static_cast<std::size_t>(R)]) {
                    res.min_edge_boundary[static_cast<std::size_t>(R)] = bdry;
                    auto &wit =
                        res.min_edge_witness[static_cast<std::size_t>(R)];
                    wit.resize(chosen.size());
                    std::transform(
                        chosen.begin(), chosen.end(), wit.begin(),
                        [&vertices](const int id) {
                            return vertices[static_cast<std::size_t>(id)];
                        });
                }

                if (2 * R <= vertex_count) {
                    const int max_h = std::min(R - 1, h_count - 1);

                    const int min_in = std::accumulate(
                        chosen.begin(), chosen.end(), km,
                        [&deg_in_s](const int low, const int id) {
                            return std::min(
                                low, deg_in_s[static_cast<std::size_t>(id)]);
                        });
                    const int max_h_res = std::min(max_h, min_in);
                    bool need_out_deg = false;
                    for (int h = 0; h <= max_h_res; ++h) {
                        if (bdry <
                            res.lambda_restricted[static_cast<std::size_t>(
                                h)]) {
                            need_out_deg = true;
                            break;
                        }
                    }
                    if (need_out_deg) {
                        int min_out = km;
                        for (int v = 0; v < vertex_count; ++v)
                            if (in_set[static_cast<std::size_t>(v)] == 0)
                                min_out = std::min(
                                    min_out,
                                    km - deg_in_s[static_cast<std::size_t>(v)]);
                        const int h_cap = std::min(max_h_res, min_out);
                        for (int h = 0; h <= h_cap; ++h) {
                            const auto idx = static_cast<std::size_t>(h);
                            if (bdry < res.lambda_restricted[idx]) {
                                res.lambda_restricted[idx] = bdry;
                                res.lambda_restricted_r[idx] = R;
                            }
                        }
                    }

                    bool need_comp = false;
                    for (int h = 0; h <= max_h; ++h) {
                        if (bdry <
                            res.lambda_extra[static_cast<std::size_t>(h)]) {
                            need_comp = true;
                            break;
                        }
                    }
                    if (need_comp) {
                        const int comp_in = min_component_size(1);
                        const int comp_out = min_component_size(0);
                        const int h_cap = std::min(
                            max_h, std::min(comp_in - 1, comp_out - 1));
                        for (int h = 0; h <= h_cap; ++h) {
                            const auto idx = static_cast<std::size_t>(h);
                            if (bdry < res.lambda_extra[idx]) {
                                res.lambda_extra[idx] = bdry;
                                res.lambda_extra_r[idx] = R;
                            }
                        }
                    }
                }
                return;
            }

            const int need = R - depth;
            for (int id = begin; id + need <= vertex_count; ++id) {
                const Word &w = vertices[static_cast<std::size_t>(id)];
                for (int p = 0; p < k; ++p) {
                    const int sym = w[static_cast<std::size_t>(p)];
                    if (sym != p)
                        ++disagreement[static_cast<std::size_t>(p)];
                    if (sym >= k)
                        ++outside_freq[static_cast<std::size_t>(sym - k)];
                }
                if (can_reach_canonical(need - 1)) {
                    const int added = deg_in_s[static_cast<std::size_t>(id)];
                    in_set[static_cast<std::size_t>(id)] = 1;
                    for (const int nb : adj[static_cast<std::size_t>(id)])
                        ++deg_in_s[static_cast<std::size_t>(nb)];
                    internal_edges += added;
                    chosen.push_back(id);
                    self(self, id + 1);
                    chosen.pop_back();
                    internal_edges -= added;
                    for (const int nb : adj[static_cast<std::size_t>(id)])
                        --deg_in_s[static_cast<std::size_t>(nb)];
                    in_set[static_cast<std::size_t>(id)] = 0;
                }
                for (int p = 0; p < k; ++p) {
                    const int sym = w[static_cast<std::size_t>(p)];
                    if (sym != p)
                        --disagreement[static_cast<std::size_t>(p)];
                    if (sym >= k)
                        --outside_freq[static_cast<std::size_t>(sym - k)];
                }
            }
        };
        rec(rec, 1);
    }
    return res;
}

} // namespace arrangement::finite

#endif
