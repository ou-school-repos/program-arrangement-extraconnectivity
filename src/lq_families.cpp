// L_q(S) = |bd_q(S) ∩ ∪_{p≠q} bd_p(S)| on structured sets in A(n,K) for large
// K:
//   star   : a center word plus K words changing one coordinate to a fresh
//   symbol cube   : the first R points (binary counting order) of the subcube
//   prod_p {a_p, b_p}
// For each coordinate q reports L_q, Delta = U - sigma_K(R), the ratio
// L_q/(R+Delta^2) and the one-slice step quantities  num = 2 L_q - 2 (CL(R) -
// sum CL(a_s)),  den = Delta^2 - sum Delta(Q_s)^2. Build: g++ -O2 -std=c++17 -o
// lq_families src/lq_families.cpp ; Usage: lq_families [K ...]
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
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
// boundary sets per coordinate of a word set over n symbols
static std::vector<std::set<W>> boundaries(const std::set<W> &S, int n, int K) {
    std::vector<std::set<W>> bd(K);
    for (const W &w : S)
        for (int p = 0; p < K; ++p)
            for (int t = 0; t < n; ++t) {
                if (std::find(w.begin(), w.end(), t) != w.end())
                    continue;
                W w2 = w;
                w2[p] = t;
                if (!S.count(w2))
                    bd[p].insert(w2);
            }
    return bd;
}
static ll rootCount(const std::set<W> &S, int K) {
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
static void report(const char *name, const std::set<W> &S, int n, int K) {
    const ll R = static_cast<ll>(S.size());
    const ll delta = rootCount(S, K) - sigma(K, R);
    auto bd = boundaries(S, n, K);
    double worstRatio = 0, bestRatio = 1e18, worstC = -1e18, bestC = 1e18;
    ll worstL = 0;
    std::map<W, int>
        cnt; // number of coordinates through which a boundary word is reached
    for (int p = 0; p < K; ++p)
        for (const W &w : bd[p])
            ++cnt[w];
    for (int q = 0; q < K; ++q) {
        const ll Lq = std::count_if(bd[q].begin(), bd[q].end(),
                                    [&](const W &w) { return cnt[w] >= 2; });
        std::map<int, std::set<W>> sl;
        for (const W &w : S) {
            W v = w;
            const int s = v[q];
            v.erase(v.begin() + q);
            sl[s].insert(v);
        }
        ll sumCL = 0, sumD2 = 0;
        for (const auto &kv : sl) {
            ll Uq = 0;
            for (int pp = 0; pp < K - 1; ++pp) {
                std::set<W> r;
                for (W w : kv.second) {
                    w[pp] = -1;
                    r.insert(w);
                }
                Uq += static_cast<ll>(r.size());
            }
            const ll a = static_cast<ll>(kv.second.size());
            const ll dq = Uq - sigma(K - 1, a);
            sumCL += CL(a);
            sumD2 += dq * dq;
        }
        const double den0 = static_cast<double>(R + delta * delta);
        const double ratio = static_cast<double>(Lq) / den0;
        const ll num = 2 * Lq - 2 * (CL(R) - sumCL);
        const ll den = delta * delta - sumD2;
        const double c =
            den > 0 ? static_cast<double>(num) / den : (num > 0 ? 1e9 : -1e9);
        if (ratio > worstRatio) {
            worstRatio = ratio;
            worstL = Lq;
        }
        bestRatio = std::min(bestRatio, ratio);
        worstC = std::max(worstC, c);
        bestC = std::min(bestC, c);
    }
    std::printf("%-6s K=%2d R=%3lld Delta=%3lld  L/(R+D^2): worst %.3f "
                "(L=%lld) best %.3f   "
                "C' needed: worst %.3f best %.3f\n",
                name, K, R, delta, worstRatio, worstL, bestRatio, worstC,
                bestC);
    std::fflush(stdout);
}
int main(int argc, char **argv) {
    std::vector<int> Ks;
    for (int i = 1; i < argc; ++i)
        Ks.push_back(std::atoi(argv[i]));
    if (Ks.empty())
        Ks = {4, 8, 16};
    for (int K : Ks) {
        // star: each leaf changes its own coordinate p to its own fresh symbol
        // K+p
        {
            std::set<W> S;
            W c(K);
            for (int i = 0; i < K; ++i)
                c[i] = i;
            S.insert(c);
            for (int p = 0; p < K; ++p) {
                W w = c;
                w[p] = K + p;
                S.insert(w);
            }
            report("star", S, 2 * K, K);
        }
        // cube prefix: coordinate p in {2p, 2p+1}; R points in binary counting
        // order
        for (int d : {2, 3, 4, 5}) {
            if (d > K)
                continue;
            for (int extra : {0, 1}) {
                const int R = (1 << d) + extra;
                std::set<W> S;
                for (int x = 0; x < R; ++x) {
                    W w(K);
                    for (int p = 0; p < K; ++p)
                        w[p] = 2 * p + ((p < 6 ? (x >> p) : 0) & 1);
                    S.insert(w);
                }
                report(extra ? "cube+1" : "cube", S, 2 * K, K);
            }
        }
    }
    return 0;
}
