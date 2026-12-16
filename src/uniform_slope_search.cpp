// Local search for counterexamples to a K-uniform slope inequality
//   2X <= C (R log2(R+1) + D^2),  D = U(W) - sigma_K(R),
// and for the diagonal ratio X / (R D), maximising both over R-sets of A(n,K).
// Build: g++ -O2 -std=c++17 -o uniform_slope_search
// src/uniform_slope_search.cpp Usage: uniform_slope_search ITERS [SEED]
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using ll = long long;
using W = std::string; // one byte per coordinate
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
static bool injective(const W &v) {
    bool seen[256] = {};
    for (unsigned char c : v) {
        if (seen[c])
            return false;
        seen[c] = true;
    }
    return true;
}
static void eval(const std::vector<W> &S, ll &D, ll &X, ll sig) {
    int K = static_cast<int>(S[0].size());
    ll U = 0;
    for (int p = 0; p < K; p++) {
        std::unordered_set<W> roots;
        for (W v : S) {
            v[p] = '\xff';
            roots.insert(v);
        }
        U += roots.size();
    }
    D = U - sig;
    std::unordered_set<W> in(S.begin(), S.end());
    std::unordered_map<W, unsigned> ext;
    for (size_t a = 0; a < S.size(); a++)
        for (size_t b = 0; b < S.size(); b++) {
            int d[3], nd = 0;
            for (int p = 0; p < K && nd < 3; p++)
                if (S[a][p] != S[b][p])
                    d[nd++] = p;
            if (nd != 2)
                continue;
            for (int k = 0; k < 2; k++) { // corner: a changed at d[k] to b
                W w = S[a];
                w[d[k]] = S[b][d[k]];
                if (injective(w) && !in.count(w)) {
                    ext[w] |= 1u << d[k];
                    ext[w] |= 1u << d[1 - k];
                }
            }
        }
    X = 0;
    for (auto &e : ext)
        X += __builtin_popcount(e.second) - 1;
}
int main(int argc, char **argv) {
    long iters = argc > 1 ? atol(argv[1]) : 3000;
    std::mt19937 rng(argc > 2 ? atoi(argv[2]) : 1);
    for (int K : {3, 4, 6, 8, 12, 16, 20})
        for (int R : {8, 16, 32, 64}) {
            double best[2] = {0, 0};
            ll atD[2] = {0, 0}, atX[2] = {0, 0};
            ll sig = sigma(K, R);
            for (int obj = 0; obj < 2; obj++)
                for (int rs = 0; rs < 3; rs++) {
                    int extra = rs; // private symbols per coordinate - 2
                    auto sym = [&](int p) {
                        return char(p * (2 + extra) + rng() % (2 + extra));
                    };
                    // seed: distinct points of a private box
                    std::vector<W> S;
                    std::unordered_set<W> have;
                    while ((int)S.size() < R) {
                        W v(K, 0);
                        size_t i = S.size();
                        for (int p = 0; p < K; p++) {
                            int b = 2 + extra;
                            v[p] = char(p * b + i % b);
                            i /= b;
                        }
                        while (!have.insert(v).second)
                            v[rng() % K] = sym(static_cast<int>(rng() % K));
                        S.push_back(v);
                    }
                    auto score = [&](ll D, ll X) {
                        double den = obj == 0
                                         ? double(R) * std::log2(R + 1.0) +
                                               double(D) * double(D)
                                         : double(R) * static_cast<double>(
                                                           std::max<ll>(D, 1));
                        return (obj == 0 ? 2.0 : 1.0) * static_cast<double>(X) /
                               den;
                    };
                    ll D, X;
                    eval(S, D, X, sig);
                    double cur = score(D, X);
                    for (long it = 0; it < iters; it++) {
                        auto T = S;
                        int moves = 1 + rng() % 2;
                        for (int m = 0; m < moves; m++) {
                            int i = static_cast<int>(rng() % R),
                                j = static_cast<int>(rng() % R),
                                p = static_cast<int>(rng() % K);
                            W v = T[j];
                            // a neighbour of another point; symbols may be
                            // shared between coordinates
                            v[p] = rng() % 4 ? sym(p) : T[rng() % R][rng() % K];
                            if (rng() % 2) {
                                int q = static_cast<int>(rng() % K);
                                v[q] = sym(q);
                            }
                            if (injective(v) &&
                                std::find(T.begin(), T.end(), v) == T.end())
                                T[i] = v;
                        }
                        ll d2, x2;
                        eval(T, d2, x2, sig);
                        double s2 = score(d2, x2);
                        if (s2 >= cur)
                            S = T, cur = s2, D = d2, X = x2;
                        if (cur > best[obj])
                            best[obj] = cur, atD[obj] = D, atX[obj] = X;
                    }
                }
            printf("K=%2d R=%2d  2X/(RlogR+D^2)=%.3f (D=%lld X=%lld)  "
                   "X/(RD)=%.3f (D=%lld X=%lld)\n",
                   K, R, best[0], atD[0], atX[0], best[1], atD[1], atX[1]);
            fflush(stdout);
        }
}
