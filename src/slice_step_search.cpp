// Adversarial test of the one-slice step for a K-uniform slope bound.
//
// Slice S along coordinate p: Q_s (= `sliceAt`, coordinate p deleted), P their
// union (= `projectionPool`), b_s = |sliceBoundary s Q_s cap P|, so that
// X(S) = sum_s X(Q_s) + sum_s b_s (`cross_collisions_slice_recurrence`).
// D(S) = U(S) - sigma_K(|S|), D_s the same for Q_s in K-1 coordinates.
//
// COMPOSE: 2 sum_s b_s <= C (R lg R - sum r_s lg r_s + D^2 - sum D_s^2).
//   This telescopes: if it holds for some p in every non-singleton S, then
//   2X <= C (R lg R + D^2) for all S.
// SPLIT: sum_{s != s0} b_s <= C ((R - r_{s0}) lg R + D_{s0}), s0 a largest
//   slice (the form proposed for the induction; b_{s0} <= |P| - r_{s0} always).
//
// The induction may choose p, so each set is scored by the best coordinate
// (minimum ratio over non-constant p); the search maximises that score.
//
// Build: g++ -O2 -std=c++17 -o slice_step_search src/slice_step_search.cpp
// Usage: slice_step_search ITERS [SEED]
//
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
struct Step {
    double compose = 1e18, split = 1e18;
};
static ll roots(const std::vector<W> &S) {
    if (S.empty())
        return 0;
    ll U = 0;
    for (size_t p = 0; p < S[0].size(); p++) {
        std::unordered_set<W> r;
        for (W v : S) {
            v[p] = '\xff';
            r.insert(v);
        }
        U += r.size();
    }
    return U;
}
// ratios for slicing along p; false if the coordinate is constant
static bool step(const std::vector<W> &S, int p, ll D, Step &out, ll *sumB,
                 std::map<unsigned char, std::vector<W>> *keep) {
    const int K = static_cast<int>(S[0].size());
    const int R = static_cast<int>(S.size());
    std::map<unsigned char, std::vector<W>> Q;
    std::unordered_set<W> P;
    for (const W &v : S) {
        W q = v;
        q.erase(p, 1);
        Q[static_cast<unsigned char>(v[p])].push_back(q);
        P.insert(q);
    }
    if (Q.size() < 2)
        return false;
    ll B = 0, B0 = 0, M = 0, D0 = 0;
    double ent = R * std::log2(double(R)), sq = double(D) * double(D);
    for (auto &kv : Q) {
        const char s = static_cast<char>(kv.first);
        const auto &q = kv.second;
        const ll r = q.size();
        const ll d = roots(q) - sigma(K - 1, r);
        std::unordered_set<W> in(q.begin(), q.end());
        ll b = 0;
        for (const W &w : P) {
            if (in.count(w) || w.find(s) != W::npos)
                continue;
            for (const W &u : q) {
                int diff = 0;
                for (int i = 0; i < K - 1 && diff < 2; i++)
                    diff += u[i] != w[i];
                if (diff == 1) {
                    b++;
                    break;
                }
            }
        }
        B += b;
        ent -= r * std::log2(double(r));
        sq -= double(d) * double(d);
        if (r > M)
            M = r, B0 = b, D0 = d;
    }
    const double den = ent + sq;
    const double den2 = double(R - M) * std::log2(double(R)) + double(D0);
    out.compose = 2.0 * B / den;
    out.split = double(B - B0) / den2;
    if (sumB)
        *sumB = B;
    if (keep)
        *keep = Q;
    return true;
}
static Step best_step(const std::vector<W> &S) {
    const int K = static_cast<int>(S[0].size());
    const ll D = roots(S) - sigma(K, S.size());
    Step best;
    for (int p = 0; p < K; p++) {
        Step t;
        if (step(S, p, D, t, nullptr, nullptr)) {
            best.compose = std::min(best.compose, t.compose);
            best.split = std::min(best.split, t.split);
        }
    }
    return best;
}
// X(S) = sum X(Q_s) + sum b_s on every coordinate of S
static bool recurrence_holds(const std::vector<W> &S) {
    const int K = static_cast<int>(S[0].size());
    ll D, X;
    eval(S, D, X, sigma(K, S.size()));
    for (int p = 0; p < K; p++) {
        Step t;
        ll B = 0;
        std::map<unsigned char, std::vector<W>> Q;
        if (!step(S, p, D, t, &B, &Q))
            continue;
        for (const auto &kv : Q) {
            ll d, x;
            eval(kv.second, d, x, 0);
            B += x;
        }
        if (B != X)
            return false;
    }
    return true;
}
int main(int argc, char **argv) {
    const long iters = argc > 1 ? atol(argv[1]) : 2000;
    std::mt19937 rng(argc > 2 ? atoi(argv[2]) : 1);
    for (int K : {2, 3, 4, 6, 8, 12, 16, 20})
        for (int R : {8, 16, 32, 64}) {
            double best[2] = {0, 0};
            std::vector<W> wit[2];
            for (int obj = 0; obj < 2; obj++)
                for (int rs = 0; rs < 3; rs++) {
                    int b = 2 + rs;
                    while (ipw(b, K) < R)
                        b++;
                    auto sym = [&](int p) { return char(p * b + rng() % b); };
                    std::vector<W> S;
                    std::unordered_set<W> have;
                    while ((int)S.size() < R) {
                        W v(K, 0);
                        size_t i = S.size();
                        for (int p = 0; p < K; p++) {
                            v[p] = char(p * b + i % b);
                            i /= b;
                        }
                        while (!have.insert(v).second) {
                            int p = static_cast<int>(rng() % K);
                            v[p] = sym(p);
                        }
                        S.push_back(v);
                    }
                    auto score = [&](const std::vector<W> &T) {
                        Step t = best_step(T);
                        double v = obj == 0 ? t.compose : t.split;
                        return v > 1e17 ? 0.0 : v;
                    };
                    double cur = score(S);
                    for (long it = 0; it < iters; it++) {
                        auto T = S;
                        const int moves = 1 + rng() % 2;
                        for (int m = 0; m < moves; m++) {
                            int i = static_cast<int>(rng() % R),
                                j = static_cast<int>(rng() % R),
                                p = static_cast<int>(rng() % K);
                            W v = T[j];
                            v[p] = rng() % 4 ? sym(p) : T[rng() % R][rng() % K];
                            if (rng() % 2) {
                                int q = static_cast<int>(rng() % K);
                                v[q] = sym(q);
                            }
                            if (injective(v) &&
                                std::find(T.begin(), T.end(), v) == T.end())
                                T[i] = v;
                        }
                        const double s2 = score(T);
                        if (s2 >= cur)
                            S = T, cur = s2;
                        if (cur > best[obj])
                            best[obj] = cur, wit[obj] = S;
                    }
                }
            const bool ok =
                recurrence_holds(wit[0]) && recurrence_holds(wit[1]);
            printf("K=%2d R=%2d  COMPOSE=%.3f  SPLIT=%.3f  recurrence=%s\n", K,
                   R, best[0], best[1], ok ? "ok" : "FAIL");
            fflush(stdout);
        }
}
