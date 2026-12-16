// Exact frozen defect-collision hull of A(k*R, k) by canonical (restricted
// growth string) enumeration.
//
// For each defect d this computes collisionMax(k, R, d) = max cross_collisions
// over R-sets of A(kR,k) with defect d = R*k - sum_p |pi_p|, then reports
//   Dmax, Cmax, slopeThreshold(k,R) = least integer mu with
//     C_d <= Cmax + mu*(Dmax-d) for all feasible d < Dmax,
//   mu_diag = ceil((R^2-R-Cmax)/Dmax)   (chord to the diagonal point d = 0).
// slopeThreshold >= mu_diag is the Lean lemma slopeThreshold_diagonal_lower.
//
// Symmetry: sequences of vertices are enumerated up to relabeling of symbols
// (symbols are numbered by first appearance).  Each set is visited once per
// admissible ordering, which costs a factor <= R! but is always sound.
//
// Components (k >= 3): two symbol-disjoint vertices differ in all k > 2
// coordinates, so they never collide, and roots of symbol-disjoint parts are
// disjoint.  Hence D and X are additive over symbol-connected components and
// the hull is the max-plus convolution of the connected hulls.  For k = 2 this
// fails (the diagonal set has X = R^2-R), so use --raw there.
//
// Usage: audit_frozen_hull K RMAX [--raw]
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iterator>
#include <unordered_map>
#include <vector>

namespace {

constexpr int MAXK = 8;
using Vertex = std::array<std::uint8_t, MAXK>;

struct Search {
    int k = 0;
    int R = 0;
    bool connected = true;
    std::vector<Vertex> vs;
    std::vector<long> best; // best[d] = max X at defect d, -1 if infeasible
    unsigned long long leaves = 0;

    static std::uint64_t key(const Vertex &v, int k) {
        std::uint64_t x = 0;
        for (int i = 0; i < k; ++i)
            x = (x << 6) | v[static_cast<std::size_t>(i)];
        return x;
    }

    void evaluate(int used) {
        ++leaves;
        std::vector<std::uint64_t> vkeys;
        vkeys.reserve(vs.size());
        std::transform(vs.begin(), vs.end(), std::back_inserter(vkeys),
                       [&](const Vertex &v) { return key(v, k); });
        std::sort(vkeys.begin(), vkeys.end());
        long roots = 0;
        std::vector<std::uint64_t> wkeys;
        for (int p = 0; p < k; ++p) {
            std::vector<Vertex> rs;
            for (const Vertex &v : vs) {
                Vertex r{};
                int j = 0;
                for (int q = 0; q < k; ++q) {
                    if (q != p)
                        r[static_cast<std::size_t>(j++)] =
                            v[static_cast<std::size_t>(q)];
                }
                rs.push_back(r);
            }
            std::sort(rs.begin(), rs.end());
            rs.erase(std::unique(rs.begin(), rs.end()), rs.end());
            roots += static_cast<long>(rs.size());
            for (const Vertex &r : rs) {
                bool inr[64] = {false};
                for (int j = 0; j < k - 1; ++j)
                    inr[r[static_cast<std::size_t>(j)]] = true;
                for (int s = 0; s < used; ++s) {
                    if (inr[s])
                        continue;
                    Vertex w{};
                    int j = 0;
                    for (int q = 0; q < k; ++q) {
                        w[static_cast<std::size_t>(q)] =
                            (q == p) ? static_cast<std::uint8_t>(s)
                                     : r[static_cast<std::size_t>(j++)];
                    }
                    const std::uint64_t wk = key(w, k);
                    if (std::binary_search(vkeys.begin(), vkeys.end(), wk))
                        continue;
                    wkeys.push_back(wk);
                }
            }
        }
        std::sort(wkeys.begin(), wkeys.end());
        long x = 0;
        for (std::size_t i = 1; i < wkeys.size(); ++i) {
            if (wkeys[i] == wkeys[i - 1])
                ++x; // each extra incidence is mult-1 in total
        }
        const long d = static_cast<long>(R) * k - roots;
        if (static_cast<std::size_t>(d) >= best.size())
            best.resize(static_cast<std::size_t>(d) + 1, -1);
        if (best[static_cast<std::size_t>(d)] < x)
            best[static_cast<std::size_t>(d)] = x;
    }
};

using VSet = std::vector<Vertex>;
using Hull = std::vector<long>;

struct VSetHash {
    std::size_t operator()(const std::vector<std::uint64_t> &v) const {
        std::uint64_t h = 1469598103934665603ULL;
        for (std::uint64_t x : v) {
            h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            h *= 1099511628211ULL;
        }
        return static_cast<std::size_t>(h);
    }
};

// Relabel symbols by first appearance when reading `order`; returns the sorted
// key list under the new labels (and the number of symbols).
std::vector<std::uint64_t> relabeledKeys(const VSet &set,
                                         const std::vector<int> &order, int k,
                                         VSet &out) {
    int map[64];
    std::fill(std::begin(map), std::end(map), -1);
    int next = 0;
    out.clear();
    for (int idx : order) {
        Vertex v = set[static_cast<std::size_t>(idx)];
        for (int i = 0; i < k; ++i) {
            const std::uint8_t c = v[static_cast<std::size_t>(i)];
            if (map[c] < 0)
                map[c] = next++;
            v[static_cast<std::size_t>(i)] = static_cast<std::uint8_t>(map[c]);
        }
        out.push_back(v);
    }
    std::vector<std::uint64_t> keys;
    keys.reserve(out.size());
    std::transform(out.begin(), out.end(), std::back_inserter(keys),
                   [&](const Vertex &v) { return Search::key(v, k); });
    std::sort(keys.begin(), keys.end());
    return keys;
}

// Sound (not necessarily complete) canonical form: every result is the set
// under some symbol relabeling, so equal forms imply isomorphic sets.
std::vector<std::uint64_t> canonical(const VSet &set, int k, VSet &canonSet) {
    const int m = static_cast<int>(set.size());
    std::vector<std::uint64_t> bestKeys;
    for (int start = 0; start < m; ++start) {
        std::vector<int> order;
        order.push_back(start);
        for (int i = 0; i < m; ++i) {
            if (i != start)
                order.push_back(i);
        }
        VSet cur;
        std::vector<std::uint64_t> keys = relabeledKeys(set, order, k, cur);
        for (int it = 0; it < 4; ++it) {
            // Re-read the vertices in sorted order and relabel again.
            std::vector<int> ord(static_cast<std::size_t>(m));
            for (int i = 0; i < m; ++i)
                ord[static_cast<std::size_t>(i)] = i;
            std::sort(ord.begin(), ord.end(), [&](int a, int b) {
                return Search::key(cur[static_cast<std::size_t>(a)], k) <
                       Search::key(cur[static_cast<std::size_t>(b)], k);
            });
            VSet next;
            keys = relabeledKeys(cur, ord, k, next);
            cur = next;
        }
        if (bestKeys.empty() || keys < bestKeys) {
            bestKeys = keys;
            canonSet = cur;
        }
    }
    return bestKeys;
}

// Level-by-level orderly generation of R-sets up to symbol relabeling.
Hull classHull(int k, int R, bool connected, unsigned long long *classesOut) {
    std::unordered_map<std::vector<std::uint64_t>, VSet, VSetHash> level;
    Vertex v0{};
    for (int i = 0; i < k; ++i)
        v0[static_cast<std::size_t>(i)] = static_cast<std::uint8_t>(i);
    {
        VSet first{v0};
        VSet c;
        level.emplace(canonical(first, k, c), c);
    }
    for (int m = 1; m < R; ++m) {
        std::unordered_map<std::vector<std::uint64_t>, VSet, VSetHash>
            nextLevel;
        for (const auto &entry : level) {
            const VSet &set = entry.second;
            int used = 0;
            for (const Vertex &v : set) {
                for (int i = 0; i < k; ++i)
                    used = std::max(used, v[static_cast<std::size_t>(i)] + 1);
            }
            std::vector<std::uint64_t> have;
            have.reserve(set.size());
            std::transform(set.begin(), set.end(), std::back_inserter(have),
                           [&](const Vertex &v) { return Search::key(v, k); });
            // Enumerate new vertices t over old symbols [0,used) plus fresh
            // ones.
            Vertex t{};
            std::vector<int> posOld(static_cast<std::size_t>(k));
            struct Rec {
                int k, used;
                bool connected;
                const std::vector<std::uint64_t> &have;
                const VSet &set;
                std::unordered_map<std::vector<std::uint64_t>, VSet, VSetHash>
                    &out;
                void go(int pos, int oldCount, int fresh, Vertex &tt) {
                    if (pos == k) {
                        if (connected && oldCount == 0)
                            return;
                        const std::uint64_t tk = Search::key(tt, k);
                        if (std::any_of(
                                have.begin(), have.end(),
                                [&](std::uint64_t h) { return h == tk; }))
                            return;
                        VSet ns = set;
                        ns.push_back(tt);
                        VSet c;
                        auto keys = canonical(ns, k, c);
                        out.emplace(std::move(keys), std::move(c));
                        return;
                    }
                    for (int c = 0; c < used; ++c) {
                        bool dup = false;
                        for (int q = 0; q < pos; ++q)
                            dup = dup || tt[static_cast<std::size_t>(q)] == c;
                        if (dup)
                            continue;
                        tt[static_cast<std::size_t>(pos)] =
                            static_cast<std::uint8_t>(c);
                        go(pos + 1, oldCount + 1, fresh, tt);
                    }
                    tt[static_cast<std::size_t>(pos)] =
                        static_cast<std::uint8_t>(used + fresh);
                    go(pos + 1, oldCount, fresh + 1, tt);
                }
            } rec{k, used, connected, have, set, nextLevel};
            rec.go(0, 0, 0, t);
        }
        level = std::move(nextLevel);
    }
    if (classesOut != nullptr)
        *classesOut += level.size();
    Search s;
    s.k = k;
    s.R = R;
    for (const auto &entry : level) {
        s.vs = entry.second;
        int used = 0;
        for (const Vertex &v : s.vs) {
            for (int i = 0; i < k; ++i)
                used = std::max(used, v[static_cast<std::size_t>(i)] + 1);
        }
        s.evaluate(used);
    }
    return s.best;
}

Hull convolve(const Hull &a, const Hull &b) {
    Hull out(a.size() + b.size() - 1, -1);
    for (std::size_t i = 0; i < a.size(); ++i) {
        if (a[i] < 0)
            continue;
        for (std::size_t j = 0; j < b.size(); ++j) {
            if (b[j] < 0)
                continue;
            out[i + j] = std::max(out[i + j], a[i] + b[j]);
        }
    }
    return out;
}

long ceilDiv(long a, long b) { return a <= 0 ? 0 : (a + b - 1) / b; }

} // namespace

int main(int argc, char **argv) {
    if (argc < 3) {
        std::fprintf(stderr, "usage: %s K RMAX [--raw]\n", argv[0]);
        return 2;
    }
    const int k = std::atoi(argv[1]);
    const int rmax = std::atoi(argv[2]);
    const bool raw = argc > 3 && std::strcmp(argv[3], "--raw") == 0;
    if (k < 2 || k > MAXK || rmax < 1)
        return 2;
    if (!raw && k == 2) {
        std::fprintf(stderr, "k=2 needs --raw (component additivity fails)\n");
        return 2;
    }

    std::vector<Hull> conn(static_cast<std::size_t>(rmax) + 1);
    std::vector<Hull> full(static_cast<std::size_t>(rmax) + 1);
    full[0] = Hull{0};
    std::printf("# k=%d  mode=%s\n", k, raw ? "raw" : "components");
    std::printf("# R Dmax Cmax slopeThreshold mu_diag leaves\n");
    for (int R = 1; R <= rmax; ++R) {
        unsigned long long leaves = 0;
        if (raw) {
            full[static_cast<std::size_t>(R)] = classHull(k, R, false, &leaves);
        } else {
            conn[static_cast<std::size_t>(R)] = classHull(k, R, true, &leaves);
            Hull best = conn[static_cast<std::size_t>(R)];
            for (int c = 1; c < R; ++c) {
                const Hull cand =
                    convolve(conn[static_cast<std::size_t>(c)],
                             full[static_cast<std::size_t>(R - c)]);
                if (cand.size() > best.size())
                    best.resize(cand.size(), -1);
                for (std::size_t i = 0; i < cand.size(); ++i)
                    best[i] = std::max(best[i], cand[i]);
            }
            full[static_cast<std::size_t>(R)] = best;
        }
        const Hull &h = full[static_cast<std::size_t>(R)];
        long dmax = 0;
        for (std::size_t d = 0; d < h.size(); ++d) {
            if (h[d] >= 0)
                dmax = static_cast<long>(d);
        }
        const long cmax = h[static_cast<std::size_t>(dmax)];
        long mu = 0;
        std::size_t argmu = 0;
        for (long d = 0; d < dmax; ++d) {
            if (h[static_cast<std::size_t>(d)] < 0)
                continue;
            const long need =
                ceilDiv(h[static_cast<std::size_t>(d)] - cmax, dmax - d);
            if (need > mu) {
                mu = need;
                argmu = static_cast<std::size_t>(d);
            }
        }
        const long rr = static_cast<long>(R) * R - R;
        const long mudiag = dmax > 0 ? ceilDiv(rr - cmax, dmax) : 0;
        const bool diagOk = h[0] == rr || R == 1;
        std::printf("%d %ld %ld %ld %ld %llu%s%s\n", R, dmax, cmax, mu, mudiag,
                    leaves, diagOk ? "" : "  !! C_0 != R^2-R",
                    mu > mudiag ? "  (interior vertex above diag chord)" : "");
        if (mu > mudiag)
            std::printf("#   argmax d=%zu C_d=%ld\n", argmu, h[argmu]);
        std::fflush(stdout);
    }
    return 0;
}
