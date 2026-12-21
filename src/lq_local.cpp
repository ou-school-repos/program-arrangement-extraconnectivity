// For S in A(n,K) (alphabet unbounded) and each coordinate q: P = projection
// dropping q, T_y = symbols above y, deg(y) = neighbors of y inside P (words
// differing in one coordinate). W = sum_y |T_y| deg(y) >= L_q = #{(x,s): s not
// in T_x, some neighbor y of x in P has s in T_y}. Reports L_q, W, Delta = U -
// sigma_K(R) and ratios against R + Delta^2 and R + Delta, over families: line
// x cube, cube + star at center, clique line, random unions of such pieces.
// Build: g++ -O2 -std=c++17 -o lq_local src/lq_local.cpp ; Usage: lq_local
// [seed]
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <set>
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
struct LqLocalRow {
    double rW2 = 0, rW1 = 0,
           rL2 = 0; // worst over q of W/(R+D^2), W/(R+D), L/(R+D^2)
    double bW2 = 1e18, bL2 = 1e18; // best over q
    ll R = 0, D = 0, Wq = 0, Lq = 0, maxprod = 0;
    double ex = 0,
           V = 0; // V: max over q of the edge variation sum |T_y xor T_z|
    ll Vl = 0, Mn = 0, Pl = 0, Bl = 0,
       Lmax = 0; // Bl: max over q of the 2D-fiber line-hole sum B_q >= L_q
                 // Mn: max over q of min(V, pool envelope |P||O| - R) //
                 // max over q of sum_y |T_y| (deg(y) - log2(2R))_+
};
static LqLocalRow analyze(const std::set<W> &S, int K) {
    LqLocalRow row;
    row.R = static_cast<ll>(S.size());
    ll U = 0;
    for (int p = 0; p < K; ++p) {
        std::set<W> r;
        for (W w : S) {
            w[p] = -1;
            r.insert(w);
        }
        U += static_cast<ll>(r.size());
    }
    row.D = U - sigma(K, row.R);
    const double d2 = static_cast<double>(row.R) +
                      static_cast<double>(row.D) * static_cast<double>(row.D);
    const double d1 = static_cast<double>(row.R) + static_cast<double>(row.D);
    for (int q = 0; q < K; ++q) {
        std::map<W, std::set<int>> T;
        for (const W &w : S) {
            W x = w;
            const int s = x[q];
            x.erase(x.begin() + q);
            T[x].insert(s);
        }
        // neighbors in P: bucket by dropping each coordinate
        std::vector<std::map<W, std::vector<const W *>>> bucket(K - 1);
        for (const auto &kv : T)
            for (int p = 0; p < K - 1; ++p) {
                W key = kv.first;
                key[p] = -1;
                bucket[p][key].push_back(&kv.first);
            }
        ll Wq = 0, maxprod = 0;
        double exq = 0;
        ll Vq = 0;
        const double lg = std::log2(2.0 * static_cast<double>(row.R));
        std::map<W, std::set<int>> reach; // x -> symbols seen on neighbors
        for (const auto &kv : T) {
            ll deg = 0;
            for (int p = 0; p < K - 1; ++p) {
                W key = kv.first;
                key[p] = -1;
                for (const W *z : bucket[p][key])
                    if (*z != kv.first) {
                        ++deg;
                        {
                            const auto &A = kv.second;
                            const auto &B = T[*z];
                            ll common = 0;
                            for (int s : A)
                                common += B.count(s) ? 1 : 0;
                            Vq += static_cast<ll>(A.size() + B.size()) -
                                  2 * common;
                        }
                        reach[kv.first].insert(T[*z].begin(), T[*z].end());
                    }
            }
            const ll t = static_cast<ll>(kv.second.size());
            Wq += t * deg;
            exq += static_cast<double>(t) *
                   std::max(0.0, static_cast<double>(deg) - lg);
            maxprod = std::max(maxprod, t * deg);
        }
        ll Lq = 0;
        for (const auto &kv : reach)
            for (int s : kv.second)
                if (!T[kv.first].count(s))
                    ++Lq;
        {
            // B_q = sum_s sum_{p != q} sum_{lines l of direction p meeting Q_s}
            // (|P cap l| - |Q_s cap l|)
            std::map<int, std::vector<const W *>> bySym;
            for (const auto &kv : T)
                for (int s : kv.second)
                    bySym[s].push_back(&kv.first);
            ll Bq = 0;
            for (int p = 0; p < K - 1; ++p)
                for (const auto &sv : bySym) {
                    std::map<W, ll> cnt;
                    for (const W *z : sv.second) {
                        W key = *z;
                        key[p] = -1;
                        ++cnt[key];
                    }
                    for (const auto &c : cnt) {
                        const auto it = bucket[p].find(c.first);
                        Bq += static_cast<ll>(it->second.size()) - c.second;
                    }
                }
            row.Bl = std::max(row.Bl, Bq);
            row.Lmax = std::max(row.Lmax, Lq);
        }
        row.ex = std::max(row.ex, exq);
        if (Vq / 2 > row.Vl)
            row.Vl = Vq / 2;
        {
            std::set<int> syms;
            std::for_each(T.begin(), T.end(), [&syms](const auto &kv) {
                syms.insert(kv.second.begin(), kv.second.end());
            });
            const ll pool =
                static_cast<ll>(T.size()) * static_cast<ll>(syms.size()) -
                row.R;
            row.Mn = std::max(row.Mn, std::min(Vq / 2, pool));
            row.Pl = std::max(row.Pl, pool);
        }
        const double w2 = static_cast<double>(Wq) / d2,
                     l2 = static_cast<double>(Lq) / d2;
        if (w2 > row.rW2) {
            row.rW2 = w2;
            row.rW1 = static_cast<double>(Wq) / d1;
            row.Wq = Wq;
            row.maxprod = maxprod;
        }
        if (l2 > row.rL2) {
            row.rL2 = l2;
            row.Lq = Lq;
        }
        row.bW2 = std::min(row.bW2, w2);
        row.bL2 = std::min(row.bL2, l2);
    }
    return row;
}
static void show(const char *name, int K, const std::set<W> &S) {
    const LqLocalRow r = analyze(S, K);
    const double lg = std::log2(2.0 * static_cast<double>(r.R));
    std::printf(
        "%-22s K=%2d R=%4lld Delta=%6lld | W/(R+D^2) worst %.3f best %.3f | "
        "W/(R log2(2R)+D^2) %.3f | "
        "L/(R+D^2) worst %.3f (L=%lld) | excess %.1f | V=%lld V/(R lg+D^2) "
        "%.3f | min(V,pool)/(R lg+D^2) %.3f\n",
        name, K, r.R, r.D, r.rW2, r.bW2,
        static_cast<double>(r.Wq) /
            (static_cast<double>(r.R) * lg +
             static_cast<double>(r.D) * static_cast<double>(r.D)),
        r.rL2, r.Lq, r.ex, r.Vl,
        static_cast<double>(r.Vl) /
            (static_cast<double>(r.R) * lg +
             static_cast<double>(r.D) * static_cast<double>(r.D)),
        static_cast<double>(r.Mn) /
            (static_cast<double>(r.R) * lg +
             static_cast<double>(r.D) * static_cast<double>(r.D)));
    std::printf("   B=%lld Lmax=%lld %s  B/(R lg+D^2) %.3f\n", r.Bl, r.Lmax,
                r.Lmax <= r.Bl ? "L<=B ok" : "L>B VIOLATION",
                static_cast<double>(r.Bl) /
                    (static_cast<double>(r.R) * lg +
                     static_cast<double>(r.D) * static_cast<double>(r.D)));
    std::fflush(stdout);
}
// line (t symbols in coordinate 0) x cube (d binary coordinates 1..d)
static std::set<W> lineCube(int K, int t, int d) {
    std::set<W> S;
    for (int i = 0; i < t; ++i)
        for (int x = 0; x < (1 << d); ++x) {
            W w(K);
            w[0] = 1000 + i;
            for (int p = 1; p < K; ++p)
                w[p] = 2 * p + ((p <= d ? (x >> (p - 1)) : 0) & 1);
            S.insert(w);
        }
    return S;
}
// cube on coordinates 0..d-1 plus D leaves at the all-zero point in coordinates
// d..d+D-1
static std::set<W> cubeStar(int K, int d, int D) {
    std::set<W> S;
    for (int x = 0; x < (1 << d); ++x) {
        W w(K);
        for (int p = 0; p < K; ++p)
            w[p] = 2 * p + ((p < d ? (x >> p) : 0) & 1);
        S.insert(w);
    }
    for (int j = 0; j < D && d + j < K; ++j) {
        W w(K);
        for (int p = 0; p < K; ++p)
            w[p] = 2 * p;
        w[d + j] = 5000 + j;
        S.insert(w);
    }
    return S;
}
// full product of two disjoint symbol blocks of size a in coordinates 0 and 1
// (Delta = 0)
static std::set<W> product2(int K, int a) {
    std::set<W> S;
    for (int i = 0; i < a; ++i)
        for (int j = 0; j < a; ++j) {
            W w(K);
            w[0] = 1000 + i;
            w[1] = 2000 + j;
            for (int p = 2; p < K; ++p)
                w[p] = 2 * p;
            S.insert(w);
        }
    return S;
}
// random subset of an a x b (x c) grid with block symbols, ambient K
// coordinates (rest constant)
static std::set<W> randGrid(int K, int a, int b, int c, double dens,
                            std::mt19937 &rng) {
    std::set<W> S;
    std::uniform_real_distribution<> u(0, 1);
    for (int i = 0; i < a; ++i)
        for (int j = 0; j < b; ++j)
            for (int l = 0; l < c; ++l)
                if (u(rng) < dens) {
                    W w(K);
                    for (int p = 0; p < K; ++p)
                        w[p] = 2 * p;
                    w[0] = 1000 + i;
                    w[1] = 2000 + j;
                    if (K > 2)
                        w[2] = 3000 + l;
                    S.insert(w);
                }
    return S;
}
// cube of size 2^j above one symbol (coordinate 0) plus N singleton slices: the
// point (x_i, fresh symbol i) sits over cube word x_i, so P = the cube and
// there are N+1 slices.
static std::set<W> cubeSingles(int K, int j, int N) {
    std::set<W> S;
    for (int x = 0; x < (1 << j); ++x) {
        W w(K);
        w[0] = 1000;
        for (int p = 1; p < K; ++p)
            w[p] = 2 * p + ((p <= j ? (x >> (p - 1)) : 0) & 1);
        S.insert(w);
        if (x < N) {
            w[0] = 2000 + x;
            S.insert(w);
        }
    }
    return S;
}
// prints pool and L_q for cubeSingles; shows the pool envelope alone is not O(R
// log R + D^2)
static void poolFamily(int K) {
    for (int j : {4, 6, 8, 10}) {
        const int m = 1 << j;
        const int N = static_cast<int>(std::sqrt(static_cast<double>(m)));
        const LqLocalRow r = analyze(cubeSingles(K, j, N), K);
        const double lg = std::log2(2.0 * static_cast<double>(r.R));
        const double den = static_cast<double>(r.R) * lg +
                           static_cast<double>(r.D) * static_cast<double>(r.D);
        std::printf("cubeSingles j=%d m=%d N=%d R=%lld Delta=%lld  L=%lld  "
                    "V=%lld  pool=%lld  pool/(R lg+D^2)=%.2f  L/(..)=%.3f\n",
                    j, m, N, r.R, r.D, r.Lq, r.Vl, r.Pl,
                    static_cast<double>(r.Pl) / den,
                    static_cast<double>(r.Lq) / den);
    }
}
// K = 3 hybrid: S_shift = {(x0, x1, s): s in x0..x0+a-1 mod (a+t)} plus N
// singleton words (x0, x1, fresh u)
static std::set<W> hybrid3(int a, int tt, int N) {
    std::set<W> S;
    for (int x0 = 0; x0 < a; ++x0)
        for (int x1 = 0; x1 < a; ++x1)
            for (int k = 0; k < a; ++k)
                S.insert(W{1000 + x0, 2000 + x1, 3000 + (x0 + k) % (a + tt)});
    for (int i = 0; i < N; ++i)
        S.insert(W{1000 + (i % a), 2000 + ((i / a) % a), 6000 + i});
    return S;
}
int main(int argc, char **argv) {
    for (int a : {6, 9, 12, 16}) {
        const int tt = static_cast<int>(std::sqrt(static_cast<double>(a)));
        const int N = static_cast<int>(std::pow(static_cast<double>(a), 1.5));
        char nm[40];
        std::snprintf(nm, sizeof nm, "hybrid3 a=%d t=%d N=%d", a, tt, N);
        show(nm, 3, hybrid3(a, tt, N));
    }
    poolFamily(24);
    const int K = 24; // every family below fits in 24 coordinates
    std::mt19937 rng(argc > 1 ? static_cast<unsigned>(std::atoi(argv[1])) : 1u);
    for (int a : {2, 4, 8, 16}) {
        char nm[40];
        std::snprintf(nm, sizeof nm, "product %d x %d", a, a);
        show(nm, K, product2(K, a));
        std::snprintf(nm, sizeof nm, "product %d x %d, K=2", a, a);
        show(nm, 2, product2(2, a));
    }
    for (int t : {2, 4, 8, 16, 32, 64})
        for (int d : {0, 2, 4, 6}) {
            if (t * (1 << d) > 260)
                continue;
            char nm[40];
            std::snprintf(nm, sizeof nm, "line%d x cube%d", t, d);
            show(nm, K, lineCube(K, t, d));
        }
    for (int d : {2, 3, 4, 6})
        for (int D : {1, 4, 8, 16}) {
            char nm[40];
            std::snprintf(nm, sizeof nm, "cube%d + star%d", d, D);
            show(nm, K, cubeStar(K, d, D));
        }
    for (int K2 : {2, 3})
        for (int trial = 0; trial < 6; ++trial) {
            const int a = 4 + static_cast<int>(rng() % 12),
                      b = 4 + static_cast<int>(rng() % 12);
            const int c = K2 == 3 ? 3 + static_cast<int>(rng() % 5) : 1;
            auto S = randGrid(K2, a, b, c,
                              0.3 + 0.1 * static_cast<double>(rng() % 7), rng);
            if (S.size() < 2)
                continue;
            char nm[40];
            std::snprintf(nm, sizeof nm, "grid%dx%dx%d K=%d", a, b, c, K2);
            show(nm, K2, S);
        }
    // dense grid + m extra words with fresh symbols in both grid coordinates
    // (large V and large pool)
    {
        double worst = 0;
        int wa = 0, wm = 0;
        for (int a : {10, 20, 40, 80})
            for (int m : {0, 1, 2, 4, 8, 16, 32, 64, 128, 256}) {
                for (double dens : {0.3, 0.5, 0.8}) {
                    auto S = randGrid(2, a, a, 1, dens, rng);
                    for (int e = 0; e < m; ++e) {
                        W w(2);
                        w[0] = 50000 + e;
                        w[1] = 60000 + e;
                        S.insert(w);
                    }
                    const LqLocalRow r = analyze(S, 2);
                    const double lg2 =
                        std::log2(2.0 * static_cast<double>(r.R));
                    const double den =
                        static_cast<double>(r.R) * lg2 +
                        static_cast<double>(r.D) * static_cast<double>(r.D);
                    const double ratio = static_cast<double>(r.Mn) / den;
                    if (ratio > worst) {
                        worst = ratio;
                        wa = a;
                        wm = m;
                    }
                }
            }
        std::printf("mixed grid+fresh K=2: worst min(V,pool)/(R lg+D^2) %.3f "
                    "at a=%d m=%d\n",
                    worst, wa, wm);
    }
    for (int a : {10, 20, 40, 80, 160}) {
        char nm[40];
        std::snprintf(nm, sizeof nm, "biggrid %dx%d K=2", a, a);
        show(nm, 2, randGrid(2, a, a, 1, 0.5, rng));
    }
    // random unions of cube/star/line pieces on shared coordinates
    for (int trial = 0; trial < 12; ++trial) {
        std::set<W> S = cubeStar(K, 2 + static_cast<int>(rng() % 3),
                                 static_cast<int>(rng() % 10));
        const int extra = 1 + static_cast<int>(rng() % 6);
        for (int e = 0; e < extra; ++e) {
            auto it = S.begin();
            std::advance(it, static_cast<long>(rng() % S.size()));
            W w = *it;
            w[rng() % K] = 9000 + static_cast<int>(rng() % 40);
            S.insert(w);
        }
        char nm[40];
        std::snprintf(nm, sizeof nm, "mix%d", trial);
        show(nm, K, S);
    }
    return 0;
}
