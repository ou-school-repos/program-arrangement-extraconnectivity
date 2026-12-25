// Tests B_q (2D-fiber line-hole sum) against L_q and the one-slice telescoping
// step
//   2 X_q <= 2 (CL(R) - sum_s CL(a_s)) + C' (Delta^2 - sum_s Delta(Q_s)^2), X_q
//   in {L_q, B_q},
// CL(a) = a ceil(log2 a), on mixed boxes, box-minus-code sets, cube+star, K=3
// hybrid, random grids. For each set it reports max_q L_q, max_q B_q, whether
// L_q <= B_q everywhere, and the C' needed at the best and worst coordinate
// (den <= 0 with positive numerator counts as a violation). Build: g++ -O2
// -std=c++17 -o lq_bq_telescope src/lq_bq_telescope.cpp ; Usage:
// lq_bq_telescope [seed]
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>
using ll = long long;
using W = std::vector<int>;
static const ll CAP = 1LL << 40;
static ll mul(ll a, ll b) { return (a && b > CAP / a) ? CAP : a * b; }
static ll ipw(ll b, int e) {
    ll r = 1;
    while (e-- > 0)
        r = mul(r, b);
    return r;
}
static ll chain(int n, ll t) {
    const int i = static_cast<int>(t % n);
    return mul(ipw(t / n + 1, i), ipw(t / n, n - i));
}
static ll sigma(int n, ll m) {
    if (m == 0)
        return 0;
    if (n == 1)
        return 1;
    ll lo = 0, hi = n * (m + 1);
    while (lo < hi) {
        ll mid = (lo + hi + 1) / 2;
        if (chain(n, mid) <= m)
            lo = mid;
        else
            hi = mid - 1;
    }
    ll s = lo / n, r = 0;
    int i = static_cast<int>(lo % n);
    if (i > 0)
        r += i * ipw(s + 1, i - 1) * ipw(s, n - i);
    r += (n - i) * ipw(s + 1, i) * ipw(s, n - i - 1);
    return r + sigma(n - 1, m - chain(n, lo));
}
static ll CL(ll a) {
    ll l = 0;
    while ((1LL << l) < a)
        ++l;
    return a * l;
}
static ll rootsum(const std::set<W> &S, int K) {
    ll U = 0;
    for (int p = 0; p < K; ++p) {
        std::set<W> r;
        for (W w : S) {
            w[p] = -1;
            r.insert(w);
        }
        U += static_cast<ll>(r.size());
    }
    return U;
}
struct Res {
    ll R = 0, D = 0, Lmax = 0, Bmax = 0;
    bool LleB = true;
    double cL_best = 1e18, cL_worst = -1e18, cB_best = 1e18, cB_worst = -1e18;
    int violL = 0, violB = 0, nq = 0;
};
static Res analyze(const std::set<W> &S, int K) {
    Res res;
    res.R = static_cast<ll>(S.size());
    res.D = rootsum(S, K) - sigma(K, res.R);
    for (int q = 0; q < K; ++q) {
        std::map<W, std::set<int>> T;
        for (const W &w : S) {
            W x = w;
            const int s = x[q];
            x.erase(x.begin() + q);
            T[x].insert(s);
        }
        std::vector<std::map<W, std::vector<const W *>>> bucket(K - 1);
        for (const auto &kv : T)
            for (int p = 0; p < K - 1; ++p) {
                W key = kv.first;
                key[p] = -1;
                bucket[p][key].push_back(&kv.first);
            }
        // L_q = #{(x,s): s not in T_x, some P-neighbor y of x has s in T_y}
        std::map<W, std::set<int>> reach;
        for (const auto &kv : T)
            for (int p = 0; p < K - 1; ++p) {
                W key = kv.first;
                key[p] = -1;
                for (const W *z : bucket[p][key])
                    if (*z != kv.first)
                        reach[kv.first].insert(T[*z].begin(), T[*z].end());
            }
        ll Lq = 0;
        for (const auto &kv : reach)
            for (int s : kv.second)
                if (!T[kv.first].count(s))
                    ++Lq;
        std::map<int, std::vector<const W *>> bySym;
        for (const auto &kv : T)
            for (int s : kv.second)
                bySym[s].push_back(&kv.first);
        ll Bq = 0, sumCL = 0, sumD2 = 0;
        for (const auto &sv : bySym) {
            const ll a = static_cast<ll>(sv.second.size());
            ll Uq = 0;
            for (int p = 0; p < K - 1; ++p) {
                std::map<W, ll> cnt;
                for (const W *z : sv.second) {
                    W key = *z;
                    key[p] = -1;
                    ++cnt[key];
                }
                Uq += static_cast<ll>(cnt.size());
                Bq += std::accumulate(
                    cnt.begin(), cnt.end(), 0LL,
                    [&bucket, p](ll acc, const auto &c) {
                        return acc +
                               static_cast<ll>(
                                   bucket[p].find(c.first)->second.size()) -
                               c.second;
                    });
            }
            const ll dq = Uq - sigma(K - 1, a);
            sumCL += CL(a);
            sumD2 += dq * dq;
        }
        const ll base = 2 * (CL(res.R) - sumCL), den = res.D * res.D - sumD2;
        auto need = [&](ll X, int &viol) {
            const ll num = 2 * X - base;
            if (num <= 0)
                return 0.0;
            if (den <= 0) {
                ++viol;
                return 1e9;
            }
            return static_cast<double>(num) / static_cast<double>(den);
        };
        const double cL = need(Lq, res.violL), cB = need(Bq, res.violB);
        res.cL_best = std::min(res.cL_best, cL);
        res.cL_worst = std::max(res.cL_worst, cL);
        res.cB_best = std::min(res.cB_best, cB);
        res.cB_worst = std::max(res.cB_worst, cB);
        res.Lmax = std::max(res.Lmax, Lq);
        res.Bmax = std::max(res.Bmax, Bq);
        if (Lq > Bq)
            res.LleB = false;
        ++res.nq;
    }
    return res;
}
static void show(const char *name, int K, const std::set<W> &S) {
    const Res r = analyze(S, K);
    std::printf("%-26s K=%2d R=%4lld D=%5lld | Lmax=%5lld Bmax=%5lld %s | C' "
                "needed L: best %.3f worst %.3f | B: best %.3f worst %.3f%s\n",
                name, K, r.R, r.D, r.Lmax, r.Bmax, r.LleB ? "L<=B" : "L>B!!",
                r.cL_best, r.cL_worst, r.cB_best, r.cB_worst,
                (r.violL || r.violB) ? "  [den<=0 violation]" : "");
    std::fflush(stdout);
}
// mixed box: coordinate i ranges over side[i] private symbols, the remaining
// coordinates are constant
static std::set<W> mixedBox(int K, const std::vector<int> &side) {
    std::set<W> S;
    const int d = static_cast<int>(side.size());
    std::vector<int> base(d);
    int b = 0;
    for (int i = 0; i < d; ++i) {
        base[i] = b;
        b += side[i];
    }
    W x(K);
    auto rec = [&](auto &&self, int q) -> void {
        if (q == d) {
            for (int p = d; p < K; ++p)
                x[p] = b + p;
            S.insert(x);
            return;
        }
        for (int t = 0; t < side[q]; ++t) {
            x[q] = base[q] + t;
            self(self, q + 1);
        }
    };
    rec(rec, 0);
    return S;
}
static std::set<W> deleteCode(const std::set<W> &S, int mode) {
    std::vector<W> v(S.begin(), S.end());
    std::set<W> out;
    if (mode == 0) {
        for (std::size_t i = 1; i < v.size(); ++i)
            out.insert(v[i]);
    } else if (mode == 1) {
        for (std::size_t i = 1; i + 1 < v.size(); ++i)
            out.insert(v[i]);
    } else {
        for (const W &w : v) {
            const int par =
                std::accumulate(w.begin(), w.end(), 0,
                                [](int acc, int c) { return acc + (c & 1); });
            if (par % 2)
                out.insert(w);
        }
    }
    return out;
}
// hill-climb: maximize the C' needed at the best coordinate (the step may pick
// q), over sets in [sym]^K
static void climb(int K, int sym, int maxR, unsigned seed, int iters) {
    std::mt19937 rng(seed);
    auto rw = [&] {
        W w(static_cast<std::size_t>(K));
        std::generate(w.begin(), w.end(), [&rng, sym]() {
            return static_cast<int>(rng() % static_cast<unsigned>(sym));
        });
        return w;
    };
    std::set<W> S;
    // Seed the search with the known K=2 obstruction, embedded in K>=3.
    // The first five words share the second-coordinate symbol; the two
    // singleton slices use fresh symbols. The added coordinates stay fixed so
    // the K=2 projection-line geometry is preserved exactly.
    if (K >= 3 && sym >= 103 + K && maxR >= 7) {
        for (int y = 1; y <= 5; ++y) {
            W w(static_cast<std::size_t>(K));
            w[0] = y;
            w[1] = 100;
            for (int j = 2; j < K; ++j)
                w[j] = 103 + j;
            S.insert(w);
        }
        for (const auto &[x, y] :
             std::vector<std::pair<int, int>>{{6, 101}, {1, 102}}) {
            W w(static_cast<std::size_t>(K));
            w[0] = x;
            w[1] = y;
            for (int j = 2; j < K; ++j)
                w[j] = 103 + j;
            S.insert(w);
        }
    } else {
        for (int i = 0; i < 6; ++i)
            S.insert(rw());
    }
    auto score = [&](const std::set<W> &T) {
        return T.size() < 2 ? 0.0 : analyze(T, K).cL_best;
    };
    double cur = score(S), best = cur;
    std::set<W> bestS = S;
    for (int it = 0; it < iters; ++it) {
        auto T = S;
        const unsigned r = rng() % 3;
        auto at = [&] {
            return std::next(T.begin(), static_cast<long>(rng() % T.size()));
        };
        if (r == 0 || T.size() < 3)
            T.insert(rw());
        else if (r == 1)
            T.erase(at());
        else {
            T.erase(at());
            T.insert(rw());
        }
        if (static_cast<int>(T.size()) > maxR)
            continue;
        const double v = score(T);
        if (v >= cur || rng() % 50 == 0) {
            S = T;
            cur = v;
            if (v > best) {
                best = v;
                bestS = T;
            }
        }
    }
    show("climb best", K, bestS);
}
int main(int argc, char **argv) {
    if (argc > 4 && std::string(argv[1]) == "climb") {
        climb(std::atoi(argv[2]), std::atoi(argv[3]), std::atoi(argv[4]),
              argc > 5 ? static_cast<unsigned>(std::atoi(argv[5])) : 1u,
              argc > 6 ? std::atoi(argv[6]) : 20000);
        return 0;
    }
    std::mt19937 rng(argc > 1 ? static_cast<unsigned>(std::atoi(argv[1])) : 1u);
    const std::vector<std::vector<int>> boxes = {
        {2, 2, 2},          {2, 2, 2, 2},
        {2, 2, 3},          {2, 3, 3},
        {3, 3, 3},          {4, 4},
        {2, 4, 8},          {3, 5},
        {2, 2, 2, 2, 2},    {5, 5},
        {4, 4, 4},          {2, 2, 2, 3, 3},
        {2, 2, 2, 2, 2, 2}, {2, 2, 2, 2, 2, 2, 2}};
    for (const auto &sd : boxes) {
        const int K = static_cast<int>(sd.size()) + 2;
        char nm[64];
        int n = std::snprintf(nm, sizeof nm, "box");
        for (int s : sd)
            n += std::snprintf(nm + n, sizeof nm - static_cast<std::size_t>(n),
                               " %d", s);
        const auto S = mixedBox(K, sd);
        if (S.size() > 300)
            continue;
        show(nm, K, S);
        for (int mode : {0, 1, 2}) {
            const auto T = deleteCode(S, mode);
            if (T.size() < 2)
                continue;
            char nm2[80];
            std::snprintf(nm2, sizeof nm2, "  %s minus mode%d", nm, mode);
            show(nm2, K, T);
        }
    }
    // cube plus star, and the K = 3 hybrid from the relay
    for (int d : {3, 4}) {
        auto S =
            mixedBox(d + 8, std::vector<int>(static_cast<std::size_t>(d), 2));
        const W c = *S.begin();
        for (int j = 0; j < 6; ++j) {
            W w = c;
            w[d + j] = 9000 + j;
            S.insert(w);
        }
        char nm[40];
        std::snprintf(nm, sizeof nm, "cube%d + star6", d);
        show(nm, d + 8, S);
    }
    for (int a : {6, 9, 12}) {
        const int tt = static_cast<int>(std::sqrt(static_cast<double>(a)));
        const int N = static_cast<int>(std::pow(static_cast<double>(a), 1.5));
        std::set<W> S;
        for (int x0 = 0; x0 < a; ++x0)
            for (int x1 = 0; x1 < a; ++x1)
                for (int k = 0; k < a; ++k)
                    S.insert(
                        W{1000 + x0, 2000 + x1, 3000 + (x0 + k) % (a + tt)});
        for (int i = 0; i < N; ++i)
            S.insert(W{1000 + (i % a), 2000 + ((i / a) % a), 6000 + i});
        char nm[40];
        std::snprintf(nm, sizeof nm, "hybrid3 a=%d", a);
        show(nm, 3, S);
    }
    // R disjoint words (2i, 2i+1) in K = 2: every pair is a boundary pair, L_q
    // = R(R-1)
    for (int R : {2, 3, 5, 7, 8, 13, 32, 100}) {
        std::set<W> S;
        for (int i = 0; i < R; ++i)
            S.insert(W{2 * i, 2 * i + 1});
        char nm[40];
        std::snprintf(nm, sizeof nm, "disjoint pairs R=%d", R);
        show(nm, 2, S);
    }
    { // slice profile (5,1,1) over |P| = 6 (found by k2_base_arith): C' = 10/9
      // > 1
        std::set<W> S;
        for (int y = 1; y <= 5; ++y)
            S.insert(W{y, 100});
        S.insert(W{6, 101});
        S.insert(W{1, 102});
        show("profile (5,1,1) over P=6", 2, S);
    }
    for (int trial = 0; trial < 6; ++trial) {
        const int a = 5 + static_cast<int>(rng() % 10),
                  b = 5 + static_cast<int>(rng() % 10);
        std::set<W> S;
        std::uniform_real_distribution<> u(0, 1);
        const double dens = 0.3 + 0.1 * static_cast<double>(rng() % 6);
        for (int i = 0; i < a; ++i)
            for (int j = 0; j < b; ++j)
                if (u(rng) < dens)
                    S.insert(W{1000 + i, 2000 + j});
        if (S.size() < 2)
            continue;
        char nm[40];
        std::snprintf(nm, sizeof nm, "grid %dx%d dens %.1f", a, b, dens);
        show(nm, 2, S);
    }
    // Cube plus half-cube over one slice: {0}x{0,1}^d  U  {1}x even({0,1}^d).
    for (int d = 3; d <= 6; ++d) {
        std::set<W> S;
        for (int x = 0; x < (1 << d); ++x) {
            W w(static_cast<std::size_t>(d + 1));
            w[0] = 0;
            for (int j = 0; j < d; ++j)
                w[static_cast<std::size_t>(j + 1)] = (x >> j) & 1;
            S.insert(w);
            if (__builtin_popcount(static_cast<unsigned>(x)) % 2 == 0) {
                w[0] = 1;
                S.insert(w);
            }
        }
        char nm[40];
        std::snprintf(nm, sizeof nm, "cube+evenhalf d=%d", d);
        show(nm, d + 1, S);
    }
    return 0;
}
