// Do the k=3 slice bounds already give kappa^(h)(A(m+3,3)) >= T down to m=h?
//   T = (2h+3)m - h.
// For every connected non-clique set S of at most `limit` words with internal
// degree >= h (containing vertex 0; A(n,3) is vertex transitive), slice along
// coordinate p: Q_s in A(m+2,2), Pi their union in A(m+3,2), P = |Pi|,
// R = |S|. Then |dS| = (m+1)P - R + sum_s |B_s \ Pi| (B_s = slice boundary),
// which gives these lower bounds, each maximized over p:
//   exact: (m+1)P - R + sum_s max(0, |B_s| - P + |Q_s|)
//   phi:   the same with |B_s| replaced by the minimum over |Q_s|-sets
//   core:  floor((m+1)/2) * phi_{m+3}(|{x in Pi : c(x) >= ceil((m+3)/2)}|),
//          c(x) = number of slices containing x.
// A set counts as "missed" by a bound when the bound is below T.
// Build: make bin/scan_coupled_slicing
// Usage: bin/scan_coupled_slicing m h limit
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using Mask = std::uint64_t;

static Mask bit(int i) { return Mask{1} << i; }
static int popcount(Mask x) { return __builtin_popcountll(x); }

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

struct CoupledMiss {
    long gap = 0, boundary = 0;
    int R = 0, P = 0, r = 0, cmax = 0, core = 0;
    std::vector<std::size_t> set;
};

struct CoupledScan {
    int m, n, h, limit;
    long target;
    Plane slicePlane, projPlane;
    std::vector<std::array<int, 3>> words;
    std::vector<std::vector<std::size_t>> g;
    std::vector<Where> where;
    std::vector<int> inner;
    std::vector<char> seen;
    std::vector<std::size_t> set;
    long sets = 0, unsound = 0;
    std::array<long, 3> missed{}; // exact, phi, max(phi, core)
    std::array<CoupledMiss, 3> worst{};
    std::array<long, 3> closest_gap{};
    std::array<CoupledMiss, 3> closest{};

    CoupledScan(int m_, int h_, int limit_)
        : m(m_), n(m_ + 3), h(h_), limit(limit_),
          target((2 * h_ + 3) * m_ - h_), slicePlane(m_ + 2, limit_),
          projPlane(m_ + 3, limit_) {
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
        std::array<long, 3> bound{-1, -1, -1};
        std::array<CoupledMiss, 3> shape;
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
                Mask reach = 0;
                for (Mask rest = Q; rest; rest &= rest - 1)
                    reach |= slicePlane.nbr[static_cast<std::size_t>(
                        __builtin_ctzll(rest))];
                const int size = popcount(Q);
                exact += std::max(0, popcount(reach & ~Q) - P + size);
                phi +=
                    std::max(0, slicePlane.phi[static_cast<std::size_t>(size)] -
                                    P + size);
            }
            const int heavy = (m + 4) / 2; // ceil((m+3)/2)
            int core = 0, cmax = 0;
            for (int x : c) {
                core += x >= heavy;
                cmax = std::max(cmax, x);
            }
            const long cap = static_cast<long>((m + 1) / 2) *
                             projPlane.phi[static_cast<std::size_t>(core)];
            unsound += exact > boundary || cap > boundary;
            const long both = std::max(phi, cap);
            const std::array<long, 3> values{exact, phi, both};
            for (std::size_t i = 0; i < values.size(); ++i)
                if (values[i] > bound[i]) {
                    bound[i] = values[i];
                    shape[i] =
                        CoupledMiss{0, boundary, R, P, r, cmax, core, set};
                }
        }
        for (std::size_t i = 0; i < 3; ++i) {
            const long gap = bound[i] - target;
            if (gap < closest_gap[i] || sets == 1) {
                closest_gap[i] = gap;
                closest[i] = shape[i];
                closest[i].gap = gap;
            }
            if (gap >= 0)
                continue;
            ++missed[i];
            if (gap < worst[i].gap) {
                worst[i] = shape[i];
                worst[i].gap = gap;
            }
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

    void run() {
        seen[0] = 1;
        set.push_back(0);
        std::vector<std::size_t> ext;
        for (std::size_t u : g[0])
            seen[u] = 1, ++inner[u], ext.push_back(u);
        rec(std::move(ext));
    }
};

int main(int argc, char **argv) {
    const int m = argc == 4 ? std::atoi(argv[1]) : 0;
    const int h = argc == 4 ? std::atoi(argv[2]) : 0;
    const int limit = argc == 4 ? std::atoi(argv[3]) : 0;
    if (m < 2 || m > 5 || h < 2 || h > m || limit < h + 1) {
        std::fprintf(stderr, "usage: %s m h limit  (2 <= h <= m <= 5)\n",
                     argv[0]);
        return 2;
    }
    CoupledScan s(m, h, limit);
    s.run();
    std::printf("A(%d,3) h=%d R<=%d T=%ld: %ld sets, %ld unsound\n", s.n, h,
                limit, s.target, s.sets, s.unsound);
    const std::array<const char *, 3> names{"exact", "phi", "phi+core"};
    for (std::size_t i = 0; i < 3; ++i) {
        const CoupledMiss &w = s.worst[i];
        std::printf("  %-8s missed %ld", names[i], s.missed[i]);
        if (s.missed[i]) {
            std::printf("  worst %ld: R=%d P=%d r=%d cmax=%d core=%d |dS|=%ld:",
                        w.gap, w.R, w.P, w.r, w.cmax, w.core, w.boundary);
            for (std::size_t v : w.set)
                std::printf(" %d%d%d", s.words[v][0], s.words[v][1],
                            s.words[v][2]);
        }
        std::printf("\n");
        const CoupledMiss &near = s.closest[i];
        std::printf("           closest gap %+ld: R=%d P=%d r=%d cmax=%d "
                    "core=%d |dS|=%ld\n",
                    s.closest_gap[i], near.R, near.P, near.r, near.cmax,
                    near.core, near.boundary);
    }
    return s.unsound != 0;
}
