// Do the k=3 slice bounds already give kappa^(h)(A(m+3,3)) >= T down to m=h?
//   T = (2h+3)m - h.
// S is a set of minimum internal degree >= h, not a clique. Slice along
// coordinate p: Q_s in A(m+2,2), Pi their union in Omega = A(m+3,2), P = |Pi|,
// R = |S|, c(y) = number of slices containing y. Lower bounds on |dS|, each
// maximized over p (d = vertex boundary, B_s = dQ_s):
//   exact: (m+1)P - R + sum_s max(0, |B_s| - P + |Q_s|)
//   phi:   the same with |B_s| replaced by the minimum over |Q_s|-sets, the
//          closed form of the A(n,2) profile (checked against enumeration)
//   level: sum_{t=2}^{m+1} |dL_t| + sum_{y in Pi} (m+1 - max_{N[y]} c),
//          L_t = {y : c(y) >= t}
// A set counts as "missed" by a bound when the bound is below T. The counts by
// cmax are per slicing direction (three per set), without maximizing over p;
// its last three columns repeat the count with phi in place of exact.
// Build: make bin/scan_level_sets
// Usage: bin/scan_level_sets m h limit
//   limit > 0: every connected set of at most `limit` words containing vertex 0
//   limit = 0: large sets up to |V|/2: unions of lines, initial segments, boxes
//              and h-cores of random connected sets (fixed seed)
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iterator>
#include <numeric>
#include <random>
#include <vector>

using Mask = std::uint64_t;

static Mask bit(int i) { return Mask{1} << i; }
static int popcount(Mask x) { return __builtin_popcountll(x); }

// Minimum vertex boundary of an R-set in A(n,2), 1 <= R <= n(n-1) (Claims.lean,
// boundary_profile_two_small and _large). G(s) = s^2/4, s*(r) the least s with
// r <= G(s).
static int profile_two(int n, int R) {
    const bool large = R > n * n / 4;
    const int r = large ? R + 1 - n : R;
    int s = 0;
    while (s * s / 4 < r)
        ++s;
    return (n - 1) * (s + large) - R - s * s / 4;
}

// Index of the ordered pair (a,b), a != b, in A(n,2).
static int pair_index(int n, int a, int b) { return a * (n - 1) + b - (b > a); }

struct Plane {
    std::vector<Mask> nbr;
    std::vector<int> phi; // minimum vertex boundary by size

    Plane(int n, int limit) : nbr(static_cast<std::size_t>(n * (n - 1)), 0) {
        for (int a = 0; a < n; ++a)
            for (int b = 0; b < n; ++b)
                for (int c = 0; c < n; ++c) {
                    if (a == b || c == b || c == a)
                        continue;
                    const auto u =
                        static_cast<std::size_t>(pair_index(n, a, b));
                    nbr[u] |= bit(pair_index(n, c, b)); // first letter
                    nbr[static_cast<std::size_t>(pair_index(n, b, a))] |=
                        bit(pair_index(n, b, c)); // second letter
                }
        const int size = n * (n - 1);
        const int top = std::min(limit, size);
        phi.assign(static_cast<std::size_t>(limit) + 1, size);
        phi[0] = 0;
        // Vertex transitive: fix vertex 0, extend in increasing order.
        auto rec = [&](auto &&self, int from, int count, Mask set,
                       Mask reach) -> void {
            auto &best = phi[static_cast<std::size_t>(count)];
            best = std::min(best, popcount(reach & ~set));
            if (count == top)
                return;
            for (int v = from; v < size; ++v)
                self(self, v + 1, count + 1, set | bit(v),
                     reach | nbr[static_cast<std::size_t>(v)]);
        };
        rec(rec, 1, 1, bit(0), nbr[0]);
    }
};

struct Where {
    std::array<int, 3> slice, local, global;
};

struct LevelMiss {
    long gap = 0, boundary = 0;
    int R = 0, P = 0, r = 0, cmax = 0;
    std::vector<std::size_t> set;
};

struct LevelScan {
    int m, n, h, limit;
    long target;
    bool usePhi;
    int asked = 0; // the limit given on the command line
    Plane slicePlane, projPlane;
    std::vector<std::array<int, 3>> words;
    std::vector<std::vector<std::size_t>> g;
    std::vector<Where> where;
    std::vector<int> inner;
    std::vector<char> seen;
    std::vector<std::size_t> set;
    long sets = 0, unsound = 0;
    // exact, level, max of those, phi, max(phi, level)
    std::array<long, 5> missed{};
    std::array<LevelMiss, 5> worst{};
    long tight = 0;                   // max(exact, level) equals T
    std::array<long, 2> ruleMissed{}; // exact at largest P / smallest cmax
    std::vector<LevelMiss> tightShapes;
    // per slicing direction, by cmax: exact closes, level only, neither
    std::array<std::array<long, 6>, 16> byCmax{};
    long noLinePhiMissed = 0; // no full line in any direction and phi < T
    long phiMismatch = 0;     // closed form against enumeration

    LevelScan(int m_, int h_, int limit_, bool usePhi_)
        : m(m_), n(m_ + 3), h(h_), limit(limit_),
          target((2 * h_ + 3) * m_ - h_), usePhi(usePhi_),
          slicePlane(m_ + 2, limit_), projPlane(m_ + 3, 1) {
        const int full = (m + 2) * (m + 1);
        for (int q = 1; q <= std::min(usePhi ? limit : 0, full); ++q)
            phiMismatch += slicePlane.phi[static_cast<std::size_t>(q)] !=
                           profile_two(m + 2, q);
        for (int a = 0; a < n; ++a)
            for (int b = 0; b < n; ++b)
                for (int c = 0; c < n; ++c)
                    if (a != b && a != c && b != c)
                        words.push_back({a, b, c});
        g.resize(words.size());
        where.resize(words.size());
        for (std::size_t i = 0; i < words.size(); ++i) {
            for (std::size_t j = 0; j < words.size(); ++j) {
                int diff = 0;
                for (std::size_t p = 0; p < 3; ++p)
                    diff += words[i][p] != words[j][p];
                if (diff == 1)
                    g[i].push_back(j);
            }
            for (std::size_t p = 0; p < 3; ++p) {
                const int s = words[i][p];
                const int x = words[i][p == 0 ? 1 : 0];
                const int y = words[i][p == 2 ? 1 : 2];
                where[i].slice[p] = s;
                where[i].global[p] = pair_index(n, x, y);
                where[i].local[p] = pair_index(n - 1, x - (x > s), y - (y > s));
            }
        }
        inner.assign(words.size(), 0);
        seen.assign(words.size(), 0);
    }

    void examine() {
        const int R = static_cast<int>(set.size());
        bool clique = true;
        for (std::size_t v : set) {
            if (inner[v] < h)
                return;
            clique = clique && inner[v] == R - 1;
        }
        if (clique)
            return;
        ++sets;
        long boundary = 0;
        {
            std::vector<std::size_t> out;
            for (std::size_t v : set)
                for (std::size_t u : g[v])
                    if (std::find(set.begin(), set.end(), u) == set.end() &&
                        std::find(out.begin(), out.end(), u) == out.end())
                        out.push_back(u);
            boundary = static_cast<long>(out.size());
        }
        std::array<long, 5> bound{};
        std::array<long, 2> rule{};
        int bestP = -1, leastC = 1 << 30, mostC = 0;
        LevelMiss shape;
        for (std::size_t p = 0; p < 3; ++p) {
            std::array<Mask, 16> q{};
            std::array<int, 64> c{};
            Mask proj = 0;
            for (std::size_t v : set) {
                const Where &w = where[v];
                q[static_cast<std::size_t>(w.slice[p])] |= bit(w.local[p]);
                proj |= bit(w.global[p]);
                ++c[static_cast<std::size_t>(w.global[p])];
            }
            const int P = popcount(proj);
            const long base = static_cast<long>(m + 1) * P - R;
            long exact = base, phi = base;
            int r = 0;
            for (int s = 0; s < n; ++s) {
                const Mask Q = q[static_cast<std::size_t>(s)];
                if (!Q)
                    continue;
                ++r;
                const int size = popcount(Q);
                exact +=
                    std::max(0, popcount(boundaryOf(slicePlane, Q)) - P + size);
                phi += std::max(0, profile_two(m + 2, size) - P + size);
            }
            const int cmax =
                std::accumulate(c.begin(), c.end(), 0, [](int acc, int x) {
                    return std::max(acc, x);
                });
            long level = 0;
            for (int t = 2; t <= cmax; ++t) {
                Mask L = 0;
                for (std::size_t y = 0; y < projPlane.nbr.size(); ++y)
                    if (c[y] >= t)
                        L |= bit(static_cast<int>(y));
                level += popcount(boundaryOf(projPlane, L));
            }
            for (Mask rest = proj; rest; rest &= rest - 1) {
                const auto y = static_cast<std::size_t>(__builtin_ctzll(rest));
                int top = c[y];
                for (Mask near = projPlane.nbr[y]; near; near &= near - 1)
                    top = std::max(
                        top,
                        c[static_cast<std::size_t>(__builtin_ctzll(near))]);
                level += m + 1 - top;
            }
            mostC = std::max(mostC, cmax);
            unsound += exact > boundary || level > boundary;
            ++byCmax[static_cast<std::size_t>(cmax)]
                    [exact >= target ? 0U : (level >= target ? 1U : 2U)];
            ++byCmax[static_cast<std::size_t>(cmax)]
                    [phi >= target ? 3U : (level >= target ? 4U : 5U)];
            if (p == 0 || std::max(exact, level) > bound[2])
                shape = LevelMiss{0, boundary, R, P, r, cmax, set};
            // ties between directions: keep the worse value
            if (P > bestP || (P == bestP && exact < rule[0]))
                bestP = P, rule[0] = exact;
            if (cmax < leastC || (cmax == leastC && exact < rule[1]))
                leastC = cmax, rule[1] = exact;
            bound[0] = std::max(bound[0], exact);
            bound[1] = std::max(bound[1], level);
            bound[2] = std::max({bound[2], exact, level});
            bound[3] = std::max(bound[3], phi);
            bound[4] = std::max({bound[4], phi, level});
        }
        noLinePhiMissed += bound[3] < target && mostC <= m;
        for (std::size_t i = 0; i < 2; ++i)
            ruleMissed[i] += rule[i] < target;
        if (bound[2] == target) {
            ++tight;
            if (tightShapes.size() < 4 &&
                (tightShapes.empty() || tightShapes.back().R != R))
                tightShapes.push_back(shape);
        }
        for (std::size_t i = 0; i < bound.size(); ++i) {
            const long gap = bound[i] - target;
            if (gap >= 0)
                continue;
            ++missed[i];
            if (gap < worst[i].gap) {
                worst[i] = shape;
                worst[i].gap = gap;
            }
        }
    }

    static Mask boundaryOf(const Plane &plane, Mask set_) {
        Mask reach = 0;
        for (Mask rest = set_; rest; rest &= rest - 1)
            reach |= plane.nbr[static_cast<std::size_t>(__builtin_ctzll(rest))];
        return reach & ~set_;
    }

    // Evaluate one explicit set, if it has at most half of the words.
    void check(const std::vector<std::size_t> &family) {
        if (family.empty() || 2 * family.size() > words.size())
            return;
        set = family;
        for (std::size_t v : set)
            for (std::size_t u : g[v])
                ++inner[u];
        examine();
        for (std::size_t v : set)
            for (std::size_t u : g[v])
                --inner[u];
        set.clear();
    }

    // The largest subset of minimum internal degree >= h.
    std::vector<std::size_t> core(std::vector<std::size_t> s) const {
        std::vector<char> in(words.size(), 0);
        for (std::size_t v : s)
            in[v] = 1;
        for (bool again = true; again;) {
            again = false;
            for (std::size_t v : s)
                if (in[v] &&
                    std::count_if(g[v].begin(), g[v].end(), [&](std::size_t u) {
                        return in[u] != 0;
                    }) < h)
                    in[v] = 0, again = true;
        }
        s.erase(std::remove_if(s.begin(), s.end(),
                               [&](std::size_t v) { return !in[v]; }),
                s.end());
        return s;
    }

    void families(int samples) {
        const std::size_t half = words.size() / 2;
        // Lines in each coordinate over row-filled and lexicographic roots.
        std::vector<std::array<int, 2>> roots;
        for (int a = 0; a < n; ++a)
            for (int step = 1; step < n; ++step)
                roots.push_back({a, (a + step) % n});
        std::vector<std::size_t> index(words.size());
        std::iota(index.begin(), index.end(), std::size_t{0});
        for (int order = 0; order < 2; ++order) {
            if (order == 1)
                std::sort(roots.begin(), roots.end());
            std::vector<std::size_t> lines;
            for (const auto &root : roots) {
                std::copy_if(index.begin(), index.end(),
                             std::back_inserter(lines), [&](std::size_t v) {
                                 return words[v][1] == root[0] &&
                                        words[v][2] == root[1];
                             });
                check(lines);
            }
        }
        std::vector<std::size_t> prefix;
        for (std::size_t v = 0; v < half; ++v) {
            prefix.push_back(v);
            check(prefix);
        }
        for (int a = 1; a <= n; ++a)
            for (int b = 1; a + b <= n; ++b)
                for (int c = 1; a + b + c <= n; ++c) {
                    std::vector<std::size_t> box;
                    for (std::size_t v = 0; v < words.size(); ++v) {
                        const auto &w = words[v];
                        if (w[0] < a && w[1] >= a && w[1] < a + b &&
                            w[2] >= a + b && w[2] < a + b + c)
                            box.push_back(v);
                    }
                    check(box);
                }
        std::mt19937 rng(1);
        for (int it = 0; it < samples; ++it) {
            const std::size_t want =
                static_cast<std::size_t>(h + 2) +
                rng() % (half - static_cast<std::size_t>(h + 2));
            std::vector<std::size_t> s{rng() % words.size()};
            std::vector<int> deg(words.size(), 0);
            std::vector<char> in(words.size(), 0);
            std::vector<std::size_t> front;
            auto take = [&](std::size_t v) {
                in[v] = 1;
                std::for_each(g[v].begin(), g[v].end(), [&](std::size_t u) {
                    if (deg[u]++ == 0)
                        front.push_back(u);
                });
            };
            take(s[0]);
            while (s.size() < want) {
                // best of a few random neighbors, by internal degree
                std::size_t pick = words.size();
                for (int tries = 0; tries < 1 + it % 8; ++tries) {
                    const std::size_t u = front[rng() % front.size()];
                    if (!in[u] && (pick == words.size() || deg[u] > deg[pick]))
                        pick = u;
                }
                if (pick == words.size())
                    continue;
                s.push_back(pick);
                take(pick);
            }
            check(core(s));
        }
    }

    void rec(std::vector<std::size_t> ext) {
        examine();
        if (static_cast<int>(set.size()) == limit)
            return;
        const int room = limit - static_cast<int>(set.size());
        if (std::any_of(set.begin(), set.end(),
                        [&](std::size_t v) { return inner[v] + room < h; }))
            return;
        while (!ext.empty()) {
            const std::size_t v = ext.back();
            ext.pop_back();
            std::vector<std::size_t> next = ext, added;
            for (std::size_t u : g[v])
                if (!seen[u])
                    seen[u] = 1, added.push_back(u), next.push_back(u);
            set.push_back(v);
            for (std::size_t u : g[v])
                ++inner[u];
            rec(std::move(next));
            for (std::size_t u : g[v])
                --inner[u];
            set.pop_back();
            for (std::size_t u : added)
                seen[u] = 0;
        }
    }

    void report() const;

    void run() {
        seen[0] = 1;
        set.push_back(0);
        std::vector<std::size_t> ext;
        for (std::size_t u : g[0])
            seen[u] = 1, ++inner[u], ext.push_back(u);
        rec(std::move(ext));
    }
};

void LevelScan::report() const {
    std::printf("A(%d,3) h=%d limit %d (0 = large families) T=%ld: %ld sets, "
                "%ld unsound\n",
                n, h, asked, target, sets, unsound);
    const std::array<const char *, 5> names{"exact", "level", "either", "phi",
                                            "phi|lv"};
    for (std::size_t i = 0; i < names.size(); ++i) {
        const LevelMiss &w = worst[i];
        std::printf("  %-7s missed %ld", names[i], missed[i]);
        if (missed[i]) {
            std::printf("  worst %ld: R=%d P=%d r=%d cmax=%d |dS|=%ld:", w.gap,
                        w.R, w.P, w.r, w.cmax, w.boundary);
            for (std::size_t v : w.set)
                std::printf(" %d%d%d", words[v][0], words[v][1], words[v][2]);
        }
        std::printf("\n");
    }
    for (std::size_t c = 0; c < byCmax.size(); ++c) {
        const auto &row = byCmax[c];
        if (row[0] + row[1] + row[2]) {
            std::printf("  directions with cmax=%zu: exact %ld, level only %ld,"
                        " neither %ld | phi %ld, level only %ld,"
                        " neither %ld\n",
                        c, row[0], row[1], row[2], row[3], row[4], row[5]);
        }
    }
    std::printf("  exact bound missed at: largest P %ld, smallest cmax %ld\n",
                ruleMissed[0], ruleMissed[1]);
    std::printf("  phi missed with no full line: %ld\n", noLinePhiMissed);
    std::printf("  either = T on %ld sets:", tight);
    for (const LevelMiss &w : tightShapes)
        std::printf(" [R=%d P=%d r=%d cmax=%d |dS|=%ld]", w.R, w.P, w.r, w.cmax,
                    w.boundary);
    std::printf("\n");
}

int main(int argc, char **argv) {
    const int m = argc == 4 ? std::atoi(argv[1]) : 0;
    const int h = argc == 4 ? std::atoi(argv[2]) : 0;
    const int limit = argc == 4 ? std::atoi(argv[3]) : 0;
    const bool large = argc == 4 && limit == 0;
    if (m < 2 || m > 5 || h < 2 || h > m || (!large && limit < h + 1)) {
        std::fprintf(stderr, "usage: %s m h limit  (2 <= h <= m <= 5)\n",
                     argv[0]);
        return 2;
    }
    LevelScan s(m, h, large ? 1 : limit, !large);
    if (large)
        s.families(20000);
    else
        s.run();
    s.asked = limit;
    s.report();
    if (s.phiMismatch)
        std::fprintf(stderr, "closed-form phi differs at %ld sizes\n",
                     s.phiMismatch);
    return s.unsound != 0 || s.phiMismatch != 0;
}
