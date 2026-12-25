// K=3, t singleton light slices at distinct points (symbols 1..t), heavy planar
// Q0. Exact: delta = |P| + 2t + sigma2(a0) - sigma3(a0+t), |P| = a0 + t - o (o
// = #x_i in Q0). Bound: L <= (t-o) + t*u0 - o + t(t-1), u0 = Delta0 +
// sigma2(a0); drop = t*d, d = ceil(log2(a0+t)). Needed c =
// max((base-drop)^+/delta^2, t/(2 delta)) over a0 in [2,maxA], 1<=t, case B (a0
// > 2^(d-1)), 0<=o<=min(t,a0), delta>=1. Also verifies delta formula and bound
// on random sets. Usage: k3_tsingle_check [loA maxA]
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iterator>
#include <map>
#include <numeric>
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
[[maybe_unused]] static ll CL(ll a) {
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
#include <random>
static void verify(int iters) {
    std::mt19937 rng(9);
    long badF = 0, badL = 0;
    for (int it = 0; it < iters; ++it) {
        std::set<std::pair<int, int>> Q0;
        const int n0 = 3 + static_cast<int>(rng() % 12),
                  m = 2 + static_cast<int>(rng() % 6);
        auto rp = [&](int mm) {
            return std::pair<int, int>{
                static_cast<int>(rng() % static_cast<unsigned>(mm)),
                static_cast<int>(rng() % static_cast<unsigned>(mm))};
        };
        for (int i = 0; i < n0; ++i)
            Q0.insert(rp(m));
        std::set<std::pair<int, int>> X;
        const int t = 1 + static_cast<int>(rng() % 4);
        while (static_cast<int>(X.size()) < t)
            X.insert(rp(m + 1));
        std::set<W> S;
        std::transform(Q0.begin(), Q0.end(), std::inserter(S, S.end()),
                       [](const std::pair<int, int> &y) {
                           return W{y.first, y.second, 0};
                       });
        int sym = 1;
        std::transform(X.begin(), X.end(), std::inserter(S, S.end()),
                       [&sym](const std::pair<int, int> &x) {
                           return W{x.first, x.second, sym++};
                       });
        const ll a0 = static_cast<ll>(Q0.size());
        const ll o =
            std::accumulate(X.begin(), X.end(), 0LL,
                            [&Q0](ll acc, const std::pair<int, int> &x) {
                                return acc + (Q0.count(x) ? 1 : 0);
                            });
        std::set<int> ra, cb;
        for (const auto &y : Q0) {
            ra.insert(y.first);
            cb.insert(y.second);
        }
        const ll D = rootsum(S, 3) - sigma(3, a0 + t);
        const ll D0 = static_cast<ll>(ra.size() + cb.size()) - sigma(2, a0);
        const ll P = a0 + t - o;
        if (D - D0 != P + 2 * t + sigma(2, a0) - sigma(3, a0 + t))
            ++badF;
        std::set<std::pair<int, int>> Pset = Q0;
        Pset.insert(X.begin(), X.end());
        auto share = [](const std::pair<int, int> &u,
                        const std::pair<int, int> &v) {
            return u != v && (u.first == v.first || u.second == v.second);
        };
        ll L = 0;
        for (const auto &y : Pset)
            if (!Q0.count(y))
                L += std::any_of(
                    Q0.begin(), Q0.end(),
                    [&y, &share](const auto &u) { return share(u, y); });
        for (const auto &x : X)
            L += static_cast<ll>(std::count_if(
                Pset.begin(), Pset.end(),
                [&x, &share](const auto &y) { return share(x, y); }));
        // (singleton slices are mutually non-overlapping; Q0 slice boundary
        // counted above)
        const ll u0 = D0 + sigma(2, a0);
        if (L > (t - o) + t * u0 - o + static_cast<ll>(t) * (t - 1))
            ++badL;
    }
    std::printf("formula bad %ld, L-bound bad %ld\n", badF, badL);
}
int main(int argc, char **argv) {
    const ll lo = argc > 1 ? atoll(argv[1]) : 2;
    const ll maxA = argc > 2 ? atoll(argv[2]) : 1500;
    if (lo == 2)
        verify(20000);
    std::vector<ll> s2(static_cast<std::size_t>(2 * maxA + 2)), s3(s2.size());
    for (ll m = 0; m < static_cast<ll>(s2.size()); ++m) {
        s2[static_cast<std::size_t>(m)] = sigma(2, m);
        s3[static_cast<std::size_t>(m)] = sigma(3, m);
    }
    double worstC = 0;
    ll wa = 0, wt = 0, wo = 0, zero = 0;
    for (ll a = lo; a <= maxA; ++a)
        for (ll t = 1; t < a; ++t) {
            ll d = 0;
            while ((1LL << d) < a + t)
                ++d;
            if (a <= (1LL << (d - 1)))
                continue;
            for (ll o = 0; o <= std::min(t, a); ++o) {
                const ll P = a + t - o;
                const ll delta = P + 2 * t + s2[static_cast<std::size_t>(a)] -
                                 s3[static_cast<std::size_t>(a + t)];
                const ll base = (t - o) + t * s2[static_cast<std::size_t>(a)] -
                                o + t * (t - 1);
                const ll drop = t * d;
                if (delta <= 0) {
                    if (base > drop)
                        ++zero;
                    continue;
                }
                const double c1 = base > drop
                                      ? static_cast<double>(base - drop) /
                                            static_cast<double>(delta * delta)
                                      : 0.0;
                const double c2 =
                    static_cast<double>(t) / (2.0 * static_cast<double>(delta));
                const double c = std::max(c1, c2);
                if (c > worstC) {
                    worstC = c;
                    wa = a;
                    wt = t;
                    wo = o;
                }
            }
        }
    std::printf("max c %.3f at a0=%lld t=%lld o=%lld; delta=0 rows needing "
                "argument: %lld\n",
                worstC, wa, wt, wo, zero);
    return 0;
}
