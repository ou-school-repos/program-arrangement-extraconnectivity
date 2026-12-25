// K=3, one singleton light slice (t=1), exact formula check.
// S = Q0 x {0}  U  {x} x {1}.  delta = |P| + 2 + sigma2(a0) - sigma3(a0+1)
// exactly
// (|P| = a0 + 1 - o, o = [x in Q0]).  Bound used: L <= 1 + sigma2(a0) + D0
// (o=0), L <= sigma2(a0) + D0 - 2 (o=1), drop = ceil(log2(a0+1)).  For each a0
// >= 2 prints delta, and the c needed with D0 = 0:  c >= (Lbound -
// drop)/delta^2  (delta>=1); lists a0 with delta = 0.  Usage: k3_t1_check
// [maxA]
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
// Verify the exact delta formula and the L bound on random planar Q0 plus one
// point.
static long verify(int iters) {
    std::mt19937 rng(5);
    long bad = 0, badF = 0, badL = 0;
    for (int it = 0; it < iters; ++it) {
        std::set<std::pair<int, int>> Q0;
        const int n0 = 2 + static_cast<int>(rng() % 14),
                  m = 2 + static_cast<int>(rng() % 6);
        for (int i = 0; i < n0; ++i)
            Q0.insert({static_cast<int>(rng() % static_cast<unsigned>(m)),
                       static_cast<int>(rng() % static_cast<unsigned>(m))});
        if (Q0.size() < 2)
            continue;
        const std::pair<int, int> x{
            static_cast<int>(rng() % static_cast<unsigned>(m + 1)),
            static_cast<int>(rng() % static_cast<unsigned>(m + 1))};
        std::set<W> S;
        std::transform(Q0.begin(), Q0.end(), std::inserter(S, S.end()),
                       [](const std::pair<int, int> &y) {
                           return W{y.first, y.second, 0};
                       });
        S.insert(W{x.first, x.second, 1});
        const ll a0 = static_cast<ll>(Q0.size());
        const ll o = Q0.count(x) ? 1 : 0;
        std::set<int> ra, cb;
        for (const auto &y : Q0) {
            ra.insert(y.first);
            cb.insert(y.second);
        }
        const ll D = rootsum(S, 3) - sigma(3, a0 + 1);
        const ll D0 = static_cast<ll>(ra.size() + cb.size()) - sigma(2, a0);
        const ll delta = D - D0;
        const ll P = a0 + 1 - o;
        if (delta != P + 2 + sigma(2, a0) - sigma(3, a0 + 1))
            ++badF;
        // direct L: boundaries inside P of Q0 and of {x}
        std::set<std::pair<int, int>> Pset = Q0;
        Pset.insert(x);
        ll L = 0;
        for (const auto &y : Pset)
            if (!Q0.count(y)) {
                bool adj = false;
                for (const auto &u : Q0)
                    if (u.first == y.first || u.second == y.second)
                        adj = true;
                L += adj;
            }
        L += static_cast<ll>(
            std::count_if(Q0.begin(), Q0.end(), [&x](const auto &y) {
                return y != x && (y.first == x.first || y.second == x.second);
            }));
        const ll Lb = o ? sigma(2, a0) + D0 - 2 : 1 + sigma(2, a0) + D0;
        if (L > Lb)
            ++badL;
    }
    std::printf("formula bad %ld, L-bound bad %ld\n", badF, badL);
    return bad;
}
int main(int argc, char **argv) {
    std::printf("formula/bound violations on random sets: %ld\n",
                verify(20000));
    const ll maxA = argc > 1 ? atoll(argv[1]) : 3000;
    double worstC = 0;
    ll worstA = 0;
    for (ll a = 2; a <= maxA; ++a) {
        ll d = 0;
        while ((1LL << d) < a + 1)
            ++d;
        for (int o = 0; o <= 1; ++o) {
            const ll P = a + 1 - o;
            const ll delta = P + 2 + sigma(2, a) - sigma(3, a + 1);
            const ll Lb = o ? sigma(2, a) - 2 : 1 + sigma(2, a);
            if (delta <= 0) {
                std::printf("a0=%lld o=%d: delta=%lld Lb=%lld drop=%lld %s\n",
                            a, o, delta, Lb, d,
                            Lb <= d ? "ok" : "NEEDS ARGUMENT");
                continue;
            }
            const double c = Lb > d ? static_cast<double>(Lb - d) /
                                          static_cast<double>(delta * delta)
                                    : 0.0;
            if (c > worstC) {
                worstC = c;
                worstA = a;
            }
        }
    }
    std::printf("max c needed (D0=0 worst case, delta>=1): %.3f at a0=%lld\n",
                worstC, worstA);
    return 0;
}
