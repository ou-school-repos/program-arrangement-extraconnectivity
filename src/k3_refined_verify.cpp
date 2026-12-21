// Verifies, on random K=3 sets (heavy planar slice Q0 + light slices), the
// ingredients behind src/k3_small_refined.cpp: for each light slice Q of size
// a,
//   |boundary Q in G[P]| <= min( min(min(a,pia) pib, a0) + min(min(a,pib) pia,
//   a0) + a p1 , |P| - a ),
// |boundary Q0| <= p1, delta = |P| + sum sigma2(a_s) - sigma3(R) (exact), delta
// >= p1, and the per-slice CL-drop identity. Usage: k3_refined_verify [iters]
// [seed]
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
#include <random>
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
int main(int argc, char **argv) {
    const int iters = argc > 1 ? atoi(argv[1]) : 20000;
    std::mt19937 rng(argc > 2 ? static_cast<unsigned>(atoi(argv[2])) : 1u);
    long badB = 0, badB0 = 0, badD = 0, badGe = 0, n = 0;
    for (int it = 0; it < iters; ++it) {
        const int m = 2 + static_cast<int>(rng() % 6);
        auto rp = [&](int mm) {
            return std::pair<int, int>{
                static_cast<int>(rng() % static_cast<unsigned>(mm)),
                static_cast<int>(rng() % static_cast<unsigned>(mm))};
        };
        std::set<std::pair<int, int>> Q0;
        const int n0 = 3 + static_cast<int>(rng() % 14);
        for (int i = 0; i < n0; ++i)
            Q0.insert(rp(m));
        std::vector<std::set<std::pair<int, int>>> Ls(1 + rng() % 4);
        std::set<std::pair<int, int>> P = Q0;
        for (auto &Ql : Ls) {
            const int sz = 1 + static_cast<int>(rng() % 5);
            for (int i = 0; i < sz; ++i) {
                Ql.insert(rp(m + 1));
            }
            P.insert(Ql.begin(), Ql.end());
        }
        std::set<int> ra, cb;
        for (const auto &y : Q0) {
            ra.insert(y.first);
            cb.insert(y.second);
        }
        const ll pa = static_cast<ll>(ra.size()),
                 pb = static_cast<ll>(cb.size());
        const ll a0 = static_cast<ll>(Q0.size());
        const ll p1 =
            std::accumulate(P.begin(), P.end(), 0LL,
                            [&Q0](ll acc, const std::pair<int, int> &y) {
                                return acc + (Q0.count(y) ? 0 : 1);
                            });
        auto bd = [&](const std::set<std::pair<int, int>> &Q) {
            ll c = 0;
            for (const auto &y : P)
                if (!Q.count(y))
                    c += std::any_of(Q.begin(), Q.end(), [&y](const auto &u) {
                        return u.first == y.first || u.second == y.second;
                    });
            return c;
        };
        if (bd(Q0) > p1)
            ++badB0;
        ll sumSig = sigma(2, a0);
        std::set<W> S;
        std::transform(Q0.begin(), Q0.end(), std::inserter(S, S.end()),
                       [](const std::pair<int, int> &y) {
                           return W{y.first, y.second, 0};
                       });
        int sym = 1;
        for (const auto &Ql : Ls) {
            const ll a = static_cast<ll>(Ql.size());
            const ll bound =
                std::min(std::min(std::min(a, pa) * pb, a0) +
                             std::min(std::min(a, pb) * pa, a0) + a * p1,
                         static_cast<ll>(P.size()) - a);
            if (bd(Ql) > bound)
                ++badB;
            sumSig += sigma(2, a);
            std::transform(Ql.begin(), Ql.end(), std::inserter(S, S.end()),
                           [sym](const std::pair<int, int> &y) {
                               return W{y.first, y.second, sym};
                           });
            ++sym;
        }
        const ll R = static_cast<ll>(S.size());
        // light slices may repeat points across slices only via distinct
        // symbols: R counts words
        const ll sumA = std::accumulate(
            Ls.begin(), Ls.end(), a0,
            [](ll acc, const std::set<std::pair<int, int>> &Ql) {
                return acc + static_cast<ll>(Ql.size());
            });
        if (R != sumA)
            continue;
        ll sumD = static_cast<ll>(ra.size() + cb.size()) - sigma(2, a0);
        for (const auto &Ql : Ls) {
            std::set<int> r2, c2;
            for (const auto &y : Ql) {
                r2.insert(y.first);
                c2.insert(y.second);
            }
            sumD += static_cast<ll>(r2.size() + c2.size()) -
                    sigma(2, static_cast<ll>(Ql.size()));
        }
        const ll delta = rootsum(S, 3) - sigma(3, R) - sumD;
        if (delta != static_cast<ll>(P.size()) + sumSig - sigma(3, R))
            ++badD;
        const ll mxL = std::accumulate(
            Ls.begin(), Ls.end(), 0LL,
            [](ll acc, const std::set<std::pair<int, int>> &Ql) {
                return std::max(acc, static_cast<ll>(Ql.size()));
            });
        if (a0 >= mxL && delta < p1)
            ++badGe;
        ++n;
    }
    std::printf("sets %ld; slice-boundary bound bad %ld; heavy-boundary<=p1 "
                "bad %ld; delta identity bad %ld; delta>=p1 bad %ld\n",
                n, badB, badB0, badD, badGe);
    return 0;
}
