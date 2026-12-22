// Small-deficit products: a probe for the slope above the ternary range.
//
// Let T be a downset in N^k with U(T) = sigma_k(|T|) and V = [v]^a, K = k + a,
// R = |T| v^a.  Then X(T x V) = v^a X(T) and
// U(T x V) = v^a U(T) + a |T| v^(a-1).  T x V is optimal in dimension K only
// if this equals sigma_K(R) ("stable" sizes; checked for a = 1..4).  For such
// T, add one point over an outside cell w of T with m(w) = nu(T) neighbor
// directions (nu = largest m(w)).  The new set has R + 1 points, deficit
// Delta = K - nu(T) - (sigma_K(R+1) - sigma_K(R)) and
// X >= v^a X(T) - (nu - 1) + a (v - 1): the filled cell loses its nu - 1, and
// its a (v - 1) neighbors in the V directions gain one direction each.  Since
// C_max(K, R+1) <= tau_K(R+1) (Theorem cmax), every such set gives the lower
// bound mu*(K, R+1) >= (X - tau_K(R+1)) / Delta.  The tool prints the
// best such bound times K / (R+1); values well above 1 would contradict
// mu* = O(R / K).
//
// usage: macro_shapes k nmax slack
//   breadth-first over downsets of N^k (up to permuting coordinates) with
//   U <= sigma_k + slack; the search is complete only for shapes reachable
//   through such sets.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <set>
#include <vector>

namespace {
using Cell = std::uint32_t; // four bits per coordinate
using Shape = std::vector<Cell>;
int k;

int get(Cell c, int i) { return static_cast<int>((c >> (4 * i)) & 15U); }
Cell put(Cell c, int i, int v) {
    return (c & ~(15U << (4 * i))) | (static_cast<Cell>(v) << (4 * i));
}
bool has(const Shape &s, Cell c) {
    return std::binary_search(s.begin(), s.end(), c);
}

struct Stat {
    int u = 0, x = 0, nu = 0;
};

Stat stat(const Shape &s) {
    Stat r;
    std::array<int, 8> b{};
    for (Cell c : s)
        for (int i = 0; i < k; ++i) {
            b[i] = std::max(b[i], get(c, i) + 1);
            if (get(c, i) == 0)
                ++r.u;
        }
    r.nu = 1; // a cell beyond the bounding box
    std::set<Cell> out;
    for (Cell c : s)
        for (int i = 0; i < k; ++i)
            if (get(c, i) == 0)
                for (int v = 1; v < b[i]; ++v)
                    if (!has(s, put(c, i, v)))
                        out.insert(put(c, i, v));
    for (Cell w : out) {
        int m = 0;
        for (int i = 0; i < k; ++i)
            m += has(s, put(w, i, 0)) ? 1 : 0;
        r.x += m - 1;
        r.nu = std::max(r.nu, m);
    }
    return r;
}

Shape canon(const Shape &s) {
    std::vector<int> p(k);
    std::iota(p.begin(), p.end(), 0);
    Shape best;
    do {
        Shape t;
        t.reserve(s.size());
        for (Cell c : s) {
            Cell d = 0;
            for (int i = 0; i < k; ++i)
                d = put(d, p[i], get(c, i));
            t.push_back(d);
        }
        std::sort(t.begin(), t.end());
        if (best.empty() || t < best)
            best = t;
    } while (std::next_permutation(p.begin(), p.end()));
    return best;
}

long long sigma(int d, long long n) { // Lev's shell recursion
    if (n == 0)
        return 0;
    if (d == 0)
        return 1;
    int s = 1, i = 0;
    std::vector<int> side(d, 1);
    int box = 1;
    while (box + box / s <= n) {
        box += box / s;
        side[i] = s + 1;
        if (++i == d) {
            i = 0;
            ++s;
        }
    }
    const int u =
        std::accumulate(side.begin(), side.end(), 0,
                        [box](int acc, int c) { return acc + box / c; });
    return n == box ? u : u + sigma(d - 1, n - box);
}

long long tau(int d, long long n) { // tau_d(n) of Theorem cmax
    if (d <= 1 || n == 0)
        return 0;
    long long s = 1, box = 1;
    int i = 0;
    while (box + box / s <= n) {
        box += box / s;
        if (++i == d) {
            i = 0;
            ++s;
        }
    }
    if (n == box)
        return 0;
    return box / s - (n - box) + tau(d - 1, n - box);
}

std::uint64_t cells_seen = 0;
} // namespace

int main(int argc, char **argv) {
    if (argc < 4) {
        std::fprintf(stderr, "usage: macro_shapes k nmax slack\n");
        return 2;
    }
    k = std::atoi(argv[1]);
    const int nmax = std::atoi(argv[2]);
    const int slack = std::atoi(argv[3]);
    std::set<Shape> level{{0U}};
    int found = 0;
    for (int n = 1; n <= nmax; ++n) {
        const long long sg = sigma(k, n);
        int cnt = 0;
        std::vector<std::pair<Stat, const Shape *>> opt;
        for (const Shape &s : level) {
            const Stat st = stat(s);
            if (st.u < sg) {
                std::printf("sigma wrong at n=%d: %d < %lld\n", n, st.u, sg);
                return 1;
            }
            if (st.u == sg) {
                ++cnt;
                opt.emplace_back(st, &s);
            }
        }
        double best = -1e18;
        const Shape *arg = nullptr;
        int bv = 0, ba = 0;
        for (int v = 2; v <= 4; ++v) {
            bool stable = true;
            long long va = 1;
            for (int a = 1; a <= 4 && stable; ++a) {
                stable = sigma(k + a, n * va * v) ==
                         va * v * sg + static_cast<long long>(a) * n * va;
                va *= v;
            }
            if (!stable)
                continue;
            va = 1;
            for (int a = 1; a <= 4; ++a) {
                va *= v;
                const int kk = k + a;
                const long long r = n * va;
                const long long step = sigma(kk, r + 1) - sigma(kk, r);
                const long long tu = tau(kk, r + 1);
                for (auto &[st, s] : opt) {
                    const long long del = kk - st.nu - step;
                    const long long x0 = va * st.x - (st.nu - 1) + a * (v - 1);
                    if (del < 1) {
                        if (x0 > tu) {
                            std::printf("tau violated n=%d v=%d a=%d\n", n, v,
                                        a);
                            return 1;
                        }
                        continue;
                    }
                    const double ratio = static_cast<double>(x0 - tu) /
                                         static_cast<double>(del) * kk /
                                         static_cast<double>(r + 1);
                    if (ratio > best) {
                        best = ratio;
                        arg = s;
                        bv = v;
                        ba = a;
                    }
                }
            }
        }
        if (arg != nullptr) {
            std::printf(
                "n=%d optimal=%d best K*slope_lb/(R+1)=%.3f (v=%d a=%d)%s\n", n,
                cnt, best, bv, ba, best > 1 ? "  <== above R/K" : "");
            if (best > 1) {
                ++found;
                for (Cell c : *arg) {
                    for (int i = 0; i < k; ++i)
                        std::printf("%d", get(c, i));
                    std::printf(" ");
                }
                std::printf("\n");
            }
        } else {
            std::printf("n=%d optimal=%d not stable\n", n, cnt);
        }
        std::fflush(stdout);
        std::set<Shape> next;
        const long long lim = sigma(k, n + 1) + slack;
        for (const Shape &s : level) {
            int u = 0;
            for (Cell c : s)
                for (int i = 0; i < k; ++i)
                    u += get(c, i) == 0 ? 1 : 0;
            std::set<Cell> add;
            for (Cell c : s)
                for (int i = 0; i < k; ++i) {
                    const Cell w = put(c, i, get(c, i) + 1);
                    if (get(c, i) == 14 || has(s, w))
                        continue;
                    bool ok = true;
                    int z = 0;
                    for (int j = 0; j < k; ++j) {
                        if (get(w, j) == 0)
                            ++z;
                        else if (!has(s, put(w, j, get(w, j) - 1)))
                            ok = false;
                    }
                    if (ok && u + z <= lim)
                        add.insert(w);
                }
            for (Cell w : add) {
                Shape t = s;
                t.insert(std::lower_bound(t.begin(), t.end(), w), w);
                next.insert(canon(t));
                ++cells_seen;
            }
        }
        level.swap(next);
    }
    std::printf("above R/K: %d, extensions tried: %llu\n", found,
                static_cast<unsigned long long>(cells_seen));
    return 0;
}
