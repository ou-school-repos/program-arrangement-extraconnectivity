// K=3 case B, ARBITRARY light slices (any sizes, overlapping, anywhere in P).
// Exact identity (any K): U(S) = |P| + sum_s U(Q_s), so
//   delta = |P| + sum_s sigma2(a_s) - sigma3(R).
// With p1 = |P \ Q0| <= t, light neighbors of x in P: <= u0 in Q0, <= p1
// elsewhere, so
//   L <= p1 + t (sigma2(a0) + Delta0 + p1),  drop >= t,
//   delta >= max(p1, a0 + p1 + sigma2(a0) + sigma2(t) - sigma3(a0+t)) =: dlb
//   (sigma2 subadditive-ish
//   => sum sigma2(a_s) >= sigma2(t)... checked numerically below).
// Needed c = max over p1 of max( (p1 (t+1) + t sigma2(a0) - t)^+ / dlb^2 , t/(2
// dlb) ). g(p) = (A + B p)/(d0+p)^2 is unimodal in p, so p in {0, t, floor/ceil
// p*} is exact. Also verifies the identity and the L bound on random sets.
// Usage: k3_general_light [lo hi]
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
    std::mt19937 rng(11);
    long badF = 0, badL = 0, badS = 0;
    for (int it = 0; it < iters; ++it) {
        std::set<W> S;
        std::set<std::pair<int, int>> Q0;
        const int m = 2 + static_cast<int>(rng() % 5);
        auto rp = [&](int mm) {
            return std::pair<int, int>{
                static_cast<int>(rng() % static_cast<unsigned>(mm)),
                static_cast<int>(rng() % static_cast<unsigned>(mm))};
        };
        const int n0 = 4 + static_cast<int>(rng() % 12);
        for (int i = 0; i < n0; ++i)
            Q0.insert(rp(m));
        std::transform(Q0.begin(), Q0.end(), std::inserter(S, S.end()),
                       [](const std::pair<int, int> &y) {
                           return W{y.first, y.second, 0};
                       });
        const int b = 1 + static_cast<int>(rng() % 4);
        std::set<std::pair<int, int>> Pset = Q0;
        std::vector<std::set<std::pair<int, int>>> Ls(
            static_cast<std::size_t>(b));
        for (int s = 0; s < b; ++s) {
            const int sz = 1 + static_cast<int>(rng() % 4);
            for (int i = 0; i < sz; ++i) {
                const auto y = rp(m + 1);
                Ls[static_cast<std::size_t>(s)].insert(y);
                S.insert(W{y.first, y.second, s + 1});
                Pset.insert(y);
            }
        }
        const ll R = static_cast<ll>(S.size());
        const ll a0 = static_cast<ll>(Q0.size());
        std::set<int> ra, cb;
        for (const auto &y : Q0) {
            ra.insert(y.first);
            cb.insert(y.second);
        }
        ll sumSig = sigma(2, a0),
           sumD = static_cast<ll>(ra.size() + cb.size()) - sigma(2, a0);
        ll lightN = 0;
        for (const auto &Ql : Ls) {
            std::set<int> r2, c2;
            for (const auto &y : Ql) {
                r2.insert(y.first);
                c2.insert(y.second);
            }
            const ll a = static_cast<ll>(Ql.size());
            sumSig += sigma(2, a);
            sumD += static_cast<ll>(r2.size() + c2.size()) - sigma(2, a);
            lightN += a;
        }
        const ll D = rootsum(S, 3) - sigma(3, R);
        const ll delta = D - sumD;
        if (delta != static_cast<ll>(Pset.size()) + sumSig - sigma(3, R))
            ++badF;
        // sum sigma2(a_s), light part, vs sigma2(t)
        ll lightSig = sumSig - sigma(2, a0);
        if (lightSig < sigma(2, lightN))
            ++badS;
        // L (grid model) vs bound, using rook boundary per slice
        auto bd = [&](const std::set<std::pair<int, int>> &Q) {
            ll c = 0;
            for (const auto &y : Pset)
                if (!Q.count(y))
                    c += std::any_of(Q.begin(), Q.end(), [&y](const auto &u) {
                        return u.first == y.first || u.second == y.second;
                    });
            return c;
        };
        const ll L = std::accumulate(
            Ls.begin(), Ls.end(), bd(Q0),
            [&bd](ll acc, const std::set<std::pair<int, int>> &Ql) {
                return acc + bd(Ql);
            });
        // note: light slices may overlap Q0/each other; t counts slice sizes
        const ll p1 = static_cast<ll>(
            std::count_if(Pset.begin(), Pset.end(),
                          [&Q0](const auto &y) { return !Q0.count(y); }));
        const ll U0 = static_cast<ll>(ra.size() + cb.size());
        if (L > p1 + lightN * (U0 + p1))
            ++badL;
    }
    std::printf(
        "identity bad %ld, L-bound bad %ld, sigma2(t)<=sum sigma2 bad %ld\n",
        badF, badL, badS);
}
int main(int argc, char **argv) {
    const ll lo = argc > 1 ? atoll(argv[1]) : 2;
    const ll hi = argc > 2 ? atoll(argv[2]) : 1500;
    if (lo == 2)
        verify(20000);
    std::vector<ll> s2(static_cast<std::size_t>(2 * hi + 2)), s3(s2.size());
    for (ll m = 0; m < static_cast<ll>(s2.size()); ++m) {
        s2[static_cast<std::size_t>(m)] = sigma(2, m);
        s3[static_cast<std::size_t>(m)] = sigma(3, m);
    }
    double worstC = 0;
    ll wa = 0, wt = 0, wp = 0, zero = 0, big = 0, bigMaxA = 0;
    for (ll a = lo; a <= hi; ++a)
        for (ll t = 1; t < a; ++t) {
            ll d = 0;
            while ((1LL << d) < a + t)
                ++d;
            if (a <= (1LL << (d - 1)))
                continue;
            const ll sa = s2[static_cast<std::size_t>(a)],
                     st = s2[static_cast<std::size_t>(t)];
            const ll d0 = a + sa + st - s3[static_cast<std::size_t>(a + t)];
            const ll A = t * sa - t, B = t + 1;
            ll cand[4] = {0, t, 0, 0};
            const ll ps = d0 - (2 * A + B - 1) / B;
            cand[2] = std::max(0LL, std::min(t, ps));
            cand[3] = std::max(0LL, std::min(t, ps + 1));
            for (ll p : cand) {
                const ll dlb = std::max(p, d0 + p);
                const ll num = A + B * p;
                if (dlb <= 0) {
                    if (num > 0) {
                        ++zero;
                        std::printf("dlb<=0: a0=%lld t=%lld p1=%lld num=%lld\n",
                                    a, t, p, num);
                    }
                    continue;
                }
                const double c1 = num > 0 ? static_cast<double>(num) /
                                                static_cast<double>(dlb * dlb)
                                          : 0.0;
                const double c2 =
                    static_cast<double>(t) / (2.0 * static_cast<double>(dlb));
                const double c = std::max(c1, c2);
                if (c > 2.0) {
                    ++big;
                    bigMaxA = std::max(bigMaxA, a);
                }
                if (c > worstC) {
                    worstC = c;
                    wa = a;
                    wt = t;
                    wp = p;
                }
            }
        }
    std::printf("max c %.3f at a0=%lld t=%lld p1=%lld; rows with dlb<=0 and "
                "num>0: %lld; c>2: %lld rows, last a0=%lld\n",
                worstC, wa, wt, wp, zero, big, bigMaxA);
    return 0;
}
