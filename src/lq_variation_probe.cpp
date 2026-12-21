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
struct Row {
    double rW2 = 0, rW1 = 0,
           rL2 = 0; // worst over q of W/(R+D^2), W/(R+D), L/(R+D^2)
    double rVar = 0;
    double rHole = 0;
    double rLRHole = 0;
    double bW2 = 1e18, bL2 = 1e18; // best over q
    ll R = 0, D = 0, Wq = 0, Lq = 0, maxprod = 0, variation = 0;
    ll holes = 0;
    ll lrGap = 0;
    double ex = 0; // max over q of sum_y |T_y| (deg(y) - log2(2R))_+
};
static Row analyze(const std::set<W> &S, int K) {
    Row row;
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
        std::set<int> allSymbols;
        std::map<int, ll> symbolCounts;
        std::for_each(T.begin(), T.end(), [&allSymbols](const auto &kv) {
            allSymbols.insert(kv.second.begin(), kv.second.end());
        });
        for (const auto &kv : T)
            for (int s : kv.second)
                ++symbolCounts[s];
        const ll holes =
            static_cast<ll>(T.size()) * static_cast<ll>(allSymbols.size()) -
            row.R;
        const double holeRatio =
            static_cast<double>(holes) /
            (static_cast<double>(row.R) *
                 std::log2(2.0 * static_cast<double>(row.R)) +
             static_cast<double>(row.D) * static_cast<double>(row.D));
        if (holeRatio > row.rHole) {
            row.rHole = holeRatio;
            row.holes = holes;
        }
        ll maxFiber = 0, childSigma = 0;
        for (const auto &[_, count] : symbolCounts) {
            maxFiber = std::max(maxFiber, count);
            childSigma += sigma(K - 1, count);
        }
        const ll lrGap = maxFiber + childSigma - sigma(K, row.R);
        const double lrHoleRatio =
            static_cast<double>(holes) /
            (static_cast<double>(row.R) *
                 std::log2(2.0 * static_cast<double>(row.R)) +
             static_cast<double>(lrGap) * static_cast<double>(lrGap));
        if (lrHoleRatio > row.rLRHole) {
            row.rLRHole = lrHoleRatio;
            row.lrGap = lrGap;
        }
        ll variation = 0;
        for (auto it = T.begin(); it != T.end(); ++it) {
            auto jt = it;
            ++jt;
            for (; jt != T.end(); ++jt) {
                int distance = 0;
                for (int p = 0; p < K - 1; ++p)
                    distance += it->first[p] != jt->first[p];
                if (distance != 1)
                    continue;
                std::vector<int> symdiff;
                std::set_symmetric_difference(
                    it->second.begin(), it->second.end(), jt->second.begin(),
                    jt->second.end(), std::back_inserter(symdiff));
                variation += static_cast<ll>(symdiff.size());
            }
        }
        if (variation > row.variation) {
            row.variation = variation;
            row.rVar =
                static_cast<double>(variation) /
                (static_cast<double>(row.R) *
                     std::log2(2.0 * static_cast<double>(row.R)) +
                 static_cast<double>(row.D) * static_cast<double>(row.D));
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
        row.ex = std::max(row.ex, exq);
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
    const Row r = analyze(S, K);
    const double lg = std::log2(2.0 * static_cast<double>(r.R));
    std::printf(
        "%-22s K=%2d R=%4lld Delta=%6lld | W/(R+D^2) worst %.3f best %.3f | "
        "W/(R log2(2R)+D^2) %.3f | "
        "L/(R+D^2) worst %.3f (L=%lld) | holes/(Rlog+D^2) %.3f (H=%lld) | "
        "holes/(Rlog+LR^2) %.3f (LR=%lld) | edge-var/(Rlog+D^2) %.3f (V=%lld) "
        "| "
        "excess %.1f (E/D^2 %.3f, E/D %.2f)\n",
        name, K, r.R, r.D, r.rW2, r.bW2,
        static_cast<double>(r.Wq) /
            (static_cast<double>(r.R) * lg +
             static_cast<double>(r.D) * static_cast<double>(r.D)),
        r.rL2, r.Lq, r.rHole, r.holes, r.rLRHole, r.lrGap, r.rVar, r.variation,
        r.ex,
        r.D ? r.ex / (static_cast<double>(r.D) * static_cast<double>(r.D))
            : 0.0,
        r.D ? r.ex / static_cast<double>(r.D) : 0.0);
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
// Each of a first-coordinate symbols uses a cyclic half of a disjoint
// 2a-symbol pool in coordinate 1. For even a, every pool symbol occurs in
// exactly a/2 fibers, making the edge variation cubic while L_q is quadratic.
static std::set<W> balancedFibers(int a) {
    std::set<W> S;
    const int pool = 2 * a;
    for (int y = 0; y < a; ++y)
        for (int j = 0; j < a; ++j)
            S.insert(W{y, a + ((2 * y + j) % pool)});
    return S;
}
int main(int argc, char **argv) {
    const int K = 24; // every family below fits in 24 coordinates
    std::mt19937 rng(argc > 1 ? static_cast<unsigned>(std::atoi(argv[1])) : 1u);
    for (int a : {2, 4, 8, 16}) {
        char nm[40];
        std::snprintf(nm, sizeof nm, "product %d x %d", a, a);
        show(nm, K, product2(K, a));
        std::snprintf(nm, sizeof nm, "product %d x %d, K=2", a, a);
        show(nm, 2, product2(2, a));
    }
    for (int a : {4, 8, 16, 32}) {
        char nm[40];
        std::snprintf(nm, sizeof nm, "balanced fibers %d", a);
        show(nm, 2, balancedFibers(a));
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
