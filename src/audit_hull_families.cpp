// Targeted-family sweep of the frozen defect-collision hull.
//
// For each (k,R) this builds explicit R-sets from several constructions,
// evaluates their exact (D,X) in A(n,k) (D = R*k - sum_p |pi_p|,
// X = sum_w (mult(w)-1) over external w), pools the points into one candidate
// hull, and compares
//   mu_cand = max_{d<Dmax} ceil((X_d - Cmax)/(Dmax-d))   (pooled top point)
//   mu_diag = ceil((R^2-R-Cmax)/Dmax)                    (chord to d=0)
// Every point is evaluated, never taken from a formula.  mu_cand is a lower
// bound on slopeThreshold only if the pooled top is the true top; where an
// exact table entry exists (audit_frozen_hull) it is used to check coverage.
//
// Caveat: families use per-coordinate symbol ranges, so they cannot express
// sets that reuse one symbol across coordinates (cyclic lifts etc.).  The exact
// enumerator covers those only for tiny R.
//
// Usage: audit_hull_families KMAX RMAX [K2MAX]   (K2MAX: k=2 triple scan limit)
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <vector>

namespace {

using Vtx = std::array<std::uint32_t, 8>;
constexpr std::uint32_t PAD = 0xFFFFFFFFu;

struct Point {
    long d = -1;
    long x = -1;
    std::string name;
};

// Symbol `idx` of coordinate p; distinct coordinate tags keep tuples
// injective even when families intentionally use different per-coordinate
// symbol pools. The low 4 bits hold p (accepted k <= 8), leaving 28 bits for
// idx.
std::uint32_t sym(int p, int idx) {
    return (static_cast<std::uint32_t>(idx) << 4) |
           static_cast<std::uint32_t>(p);
}

bool contains(const std::vector<Vtx> &sorted, const Vtx &v) {
    return std::binary_search(sorted.begin(), sorted.end(), v);
}

Point evaluate(const std::vector<Vtx> &vs, int k) {
    const long R = static_cast<long>(vs.size());
    std::vector<Vtx> sorted = vs;
    std::sort(sorted.begin(), sorted.end());
    if (std::adjacent_find(sorted.begin(), sorted.end()) != sorted.end())
        return Point{}; // repeated vertex: not an R-set
    std::vector<std::uint32_t> used;
    for (const Vtx &v : vs) {
        for (int i = 0; i < k; ++i)
            used.push_back(v[static_cast<std::size_t>(i)]);
    }
    std::sort(used.begin(), used.end());
    used.erase(std::unique(used.begin(), used.end()), used.end());
    long roots = 0;
    std::vector<Vtx> ws;
    for (int p = 0; p < k; ++p) {
        std::vector<Vtx> rs;
        for (const Vtx &v : vs) {
            Vtx r;
            r.fill(PAD);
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
        for (const Vtx &r : rs) {
            for (std::uint32_t s : used) {
                bool in = false;
                for (int j = 0; j < k - 1; ++j)
                    in = in || r[static_cast<std::size_t>(j)] == s;
                if (in)
                    continue;
                Vtx w;
                w.fill(PAD);
                int j = 0;
                for (int q = 0; q < k; ++q)
                    w[static_cast<std::size_t>(q)] =
                        (q == p) ? s : r[static_cast<std::size_t>(j++)];
                if (!contains(sorted, w))
                    ws.push_back(w);
            }
        }
    }
    std::sort(ws.begin(), ws.end());
    long x = 0;
    for (std::size_t i = 1; i < ws.size(); ++i) {
        if (ws[i] == ws[i - 1])
            ++x;
    }
    return Point{R * k - roots, x, {}};
}

Vtx blank() {
    Vtx v;
    v.fill(PAD);
    return v;
}

// Binary cube vertex for integer `bits` on coordinates [0,d); coords >= d
// fixed.
Vtx cubeVertex(int k, int d, unsigned bits) {
    Vtx v = blank();
    for (int p = 0; p < k; ++p) {
        const int b = p < d ? static_cast<int>((bits >> p) & 1U) : 0;
        v[static_cast<std::size_t>(p)] = sym(p, b);
    }
    return v;
}

int ceilLog2(int r) {
    int d = 0;
    while ((1 << d) < r)
        ++d;
    return d;
}

struct Pool {
    std::map<long, Point> byD;
    void add(Point p, const std::string &name) {
        if (p.d < 0)
            return;
        auto it = byD.find(p.d);
        if (it == byD.end() || it->second.x < p.x) {
            p.name = name;
            byD[p.d] = p;
        }
    }
};

void gridFactorizations(int k, int R, int idx, int rem, std::vector<int> &cur,
                        std::vector<std::vector<int>> &out) {
    if (idx == k) {
        if (rem == 1)
            out.push_back(cur);
        return;
    }
    for (int a = 1; a <= rem; ++a) {
        if (rem % a)
            continue;
        cur.push_back(a);
        gridFactorizations(k, R, idx + 1, rem / a, cur, out);
        cur.pop_back();
    }
}

// Vertices (x_i, y_i, tail) with fresh x_i,y_i on coordinates 0,1; `tailIdx` is
// the symbol index used on every coordinate >= 2 (a fixed tail).
void addDiag(std::vector<Vtx> &vs, int k, int t, int freshBase, int tailIdx) {
    for (int i = 0; i < t; ++i) {
        Vtx v = blank();
        v[0] = sym(0, freshBase + i);
        v[1] = sym(1, freshBase + i);
        for (int p = 2; p < k; ++p)
            v[static_cast<std::size_t>(p)] = sym(p, tailIdx);
        vs.push_back(v);
    }
}

void sweep(int k, int R, Pool &pool) {
    // F0: diagonal set (fixed tail): D = 0, X = R^2-R.
    {
        std::vector<Vtx> vs;
        addDiag(vs, k, R, 10, 0);
        pool.add(evaluate(vs, k), "diag");
    }
    // F1: disjoint-petal partial stars over b petals, balanced.
    for (int b = 1; b <= k; ++b) {
        if (R - 1 < b)
            break;
        std::vector<Vtx> vs;
        Vtx center = blank();
        for (int p = 0; p < k; ++p)
            center[static_cast<std::size_t>(p)] = sym(p, 0);
        vs.push_back(center);
        for (int i = 0; i < R - 1; ++i) {
            const int p = i % b;
            Vtx v = center;
            v[static_cast<std::size_t>(p)] = sym(p, 1 + i / b);
            vs.push_back(v);
        }
        pool.add(evaluate(vs, k), "star/b=" + std::to_string(b));
    }
    // F3: cube sets inside Q_d (initial segment, and weight-ordered ball fill).
    for (int d = std::max(1, ceilLog2(R)); d <= k && d <= 14; ++d) {
        std::vector<unsigned> order(1U << d);
        for (unsigned i = 0; i < order.size(); ++i)
            order[i] = i;
        for (int mode = 0; mode < 2; ++mode) {
            if (mode == 1) {
                std::stable_sort(
                    order.begin(), order.end(), [](unsigned a, unsigned b) {
                        return __builtin_popcount(a) < __builtin_popcount(b);
                    });
            }
            std::vector<Vtx> vs;
            for (int i = 0; i < R; ++i)
                vs.push_back(
                    cubeVertex(k, d, order[static_cast<std::size_t>(i)]));
            pool.add(evaluate(vs, k), std::string(mode ? "ball" : "HB") +
                                          "/d=" + std::to_string(d));
        }
    }
    // F4: Cartesian boxes prod [a_p] with per-coordinate symbols.
    {
        std::vector<std::vector<int>> facs;
        std::vector<int> cur;
        gridFactorizations(k, R, 0, R, cur, facs);
        for (const auto &f : facs) {
            std::vector<Vtx> vs;
            std::vector<int> idx(static_cast<std::size_t>(k), 0);
            for (int i = 0; i < R; ++i) {
                Vtx v = blank();
                for (int p = 0; p < k; ++p)
                    v[static_cast<std::size_t>(p)] =
                        sym(p, idx[static_cast<std::size_t>(p)]);
                vs.push_back(v);
                for (int p = 0; p < k; ++p) {
                    if (++idx[static_cast<std::size_t>(p)] <
                        f[static_cast<std::size_t>(p)])
                        break;
                    idx[static_cast<std::size_t>(p)] = 0;
                }
            }
            std::string nm = "box";
            for (int a : f)
                nm += "/" + std::to_string(a);
            pool.add(evaluate(vs, k), nm);
        }
    }
    // F5: (2-D diagonal or p x q grid) x Q_s on coordinates 2..s+1.
    for (int s = 1; s + 2 <= k && (1 << s) <= R; ++s) {
        if (R % (1 << s))
            continue;
        const int m = R >> s;
        for (int q = 0; q <= m; ++q) { // q = 0: diagonal; else a (m/q) x q grid
            if (q != 0 && m % q)
                continue;
            std::vector<Vtx> vs;
            for (int i = 0; i < m; ++i) {
                for (unsigned b = 0; b < (1U << s); ++b) {
                    Vtx v = blank();
                    v[0] = sym(0, q == 0 ? i : i / q);
                    v[1] = sym(1, q == 0 ? i : i % q);
                    for (int p = 2; p < k; ++p) {
                        const int bit =
                            p - 2 < s ? static_cast<int>((b >> (p - 2)) & 1U)
                                      : 0;
                        v[static_cast<std::size_t>(p)] = sym(p, bit);
                    }
                    vs.push_back(v);
                }
            }
            pool.add(evaluate(vs, k),
                     "2D" +
                         std::string(q ? "grid" + std::to_string(q) : "diag") +
                         "xQ" + std::to_string(s));
        }
    }
    // F6: HB_{R-t} with t diagonal vertices, anchored to a 2x2 face or
    // disjoint.
    for (int t = 1; t <= R - 4 && t <= 24; ++t) {
        const int r0 = R - t;
        const int d = std::max(2, ceilLog2(r0));
        if (d > k)
            continue;
        for (int anchored = 0; anchored < 2; ++anchored) {
            std::vector<Vtx> vs;
            for (int i = 0; i < r0; ++i)
                vs.push_back(cubeVertex(k, d, static_cast<unsigned>(i)));
            addDiag(vs, k, t, 100, anchored ? 0 : 50);
            pool.add(evaluate(vs, k), std::string(anchored ? "anch" : "union") +
                                          "/t=" + std::to_string(t));
        }
    }
}

long ceilDiv(long a, long b) { return a <= 0 ? 0 : (a + b - 1) / b; }

// E(R) = sum_{i<R} popcount(i): the maximum defect for R <= 2^k (A000788).
long cumulativePopcount(int R) {
    long e = 0;
    for (int i = 0; i < R; ++i)
        e += __builtin_popcount(static_cast<unsigned>(i));
    return e;
}

struct Exact {
    int k, R;
    long dmax, cmax, mu;
};
const Exact EXACT[] = {
    {2, 2, 1, 0, 2}, {2, 3, 2, 1, 3}, {2, 4, 4, 0, 3}, {2, 5, 5, 1, 4},
    {2, 6, 7, 0, 5}, {2, 7, 8, 2, 5}, {3, 2, 1, 0, 2}, {3, 3, 2, 1, 3},
    {3, 4, 4, 0, 3}, {3, 5, 5, 2, 4}, {4, 2, 1, 0, 2}, {4, 3, 2, 1, 3},
};

// Exact k=2 hull by projection triples (c = 0 maximizes X for each d).
long k2Slope(int R, long &mudiag) {
    std::vector<long> best(static_cast<std::size_t>(2 * R) + 1, -1);
    for (long p = 1; p <= R; ++p) {
        for (long q = p; q <= R; ++q) {
            if (p * q < R)
                continue;
            const long d = 2L * R - p - q;
            best[static_cast<std::size_t>(d)] =
                std::max(best[static_cast<std::size_t>(d)], p * q - R);
        }
    }
    long dmax = 0;
    for (long d = 0; d <= 2L * R; ++d) {
        if (best[static_cast<std::size_t>(d)] >= 0)
            dmax = d;
    }
    const long cmax = best[static_cast<std::size_t>(dmax)];
    long mu = 0;
    for (long d = 0; d < dmax; ++d) {
        if (best[static_cast<std::size_t>(d)] >= 0)
            mu = std::max(mu, ceilDiv(best[static_cast<std::size_t>(d)] - cmax,
                                      dmax - d));
    }
    mudiag = dmax > 0 ? ceilDiv(static_cast<long>(R) * R - R - cmax, dmax) : 0;
    return mu;
}

} // namespace

int main(int argc, char **argv) {
    const int kmax = argc > 1 ? std::atoi(argv[1]) : 5;
    const int rmax = argc > 2 ? std::atoi(argv[2]) : 48;
    const int k2max = argc > 3 ? std::atoi(argv[3]) : 400;
    if (kmax < 3 || kmax > 8)
        return 2;
    int protrusions = 0;
    int cases = 0;
    int untrusted = 0;
    int trustedCases = 0;
    std::printf("# k R Dmax Cmax mu_cand mu_diag top-family%s\n", "");
    for (int k = 3; k <= kmax; ++k) {
        for (int R = 3; R <= rmax; ++R) {
            Pool pool;
            sweep(k, R, pool);
            const Point *top = nullptr;
            for (const auto &kv : pool.byD) {
                if (top == nullptr || kv.second.d > top->d)
                    top = &kv.second;
            }
            if (top == nullptr || top->d == 0)
                continue;
            long mu = 0;
            const Point *arg = nullptr;
            for (const auto &kv : pool.byD) {
                const Point &pt = kv.second;
                if (pt.d >= top->d)
                    continue;
                const long need = ceilDiv(pt.x - top->x, top->d - pt.d);
                if (need > mu) {
                    mu = need;
                    arg = &pt;
                }
            }
            const long rr = static_cast<long>(R) * R - R;
            const long mudiag = ceilDiv(rr - top->x, top->d);
            ++cases;
            // The pooled top is trusted only where Dmax = E(R) is known (R <=
            // 2^k).
            const bool trusted =
                R <= (1 << k) && top->d == cumulativePopcount(R);
            const char *flag = "";
            if (mu > mudiag) {
                flag =
                    trusted ? "  PROTRUDES" : "  (above chord; top untrusted)";
                if (trusted)
                    ++protrusions;
                else
                    ++untrusted;
            }
            if (trusted)
                ++trustedCases;
            std::string cov;
            for (const Exact &e : EXACT) {
                if (e.k == k && e.R == R)
                    cov = (e.dmax == top->d && e.cmax == top->x)
                              ? "  [top = exact]"
                              : "  [top != exact]";
            }
            std::printf("%d %d %ld %ld %ld %ld %s%s%s\n", k, R, top->d, top->x,
                        mu, mudiag, top->name.c_str(), flag, cov.c_str());
            if (arg != nullptr && mu > mudiag && trusted)
                std::printf("#   candidate d=%ld X=%ld (%s): ratio %ld/%ld\n",
                            arg->d, arg->x, arg->name.c_str(), arg->x - top->x,
                            top->d - arg->d);
        }
    }
    int k2bad = 0;
    for (int R = 2; R <= k2max; ++R) {
        long mudiag = 0;
        const long mu = k2Slope(R, mudiag);
        if (mu != mudiag)
            ++k2bad;
        for (const Exact &e : EXACT) {
            if (e.k == 2 && e.R == R && e.mu != mu)
                std::printf("# k=2 R=%d: triple scan mu=%ld but exact "
                            "enumeration says %ld\n",
                            R, mu, e.mu);
        }
    }
    std::printf("# families: %d cases (%d with trusted top D=E(R)); %d "
                "protrusions above the chord;"
                " %d above-chord cases with untrusted top\n",
                cases, trustedCases, protrusions, untrusted);
    std::printf(
        "# k=2 triple scan R=2..%d: %d values with slopeThreshold != mu_diag\n",
        k2max, k2bad);
    return 0;
}
