// Checks for docs/k-uniform-slope.md (dimension-uniform collision bound).
// f(m) = max edges of an m-point hypercube set, e(S) = K R - U(S),
// D*(S) = f(R) - e(S), Delta(S) = U(S) - sigma_K(R).
// Mode "arith N": f(a) >= a log2(a)/2 - 0.2076 a and f(a) <= a log2(a)/2 (a <=
// N);
//   K R - f(R) <= sigma_K(R), equality for R <= 2^K; sigma_K(R) <= 3 K R / 4
//   for R >= 2^K; ceil(log2 R)^2 <= 1.8 R.
// Mode "box d1 d2 ...": every nonempty subset; "rand K n seed": random sets.
// For each set:
//   (U1) every degree in G[S] <= 2 ceil(log2 R) + 6 D*;
//   (U2) if every coordinate has a slice > 7R/8 then D* >= 0.29 R, and
//        Delta >= K R / 8 when R >= 2^K;
//   (U3) every b_q <= 3 + 4 delta*_q, and b_q <= 3 + 8 R^(1/K) + 8 delta_q (K
//   >= 2); (U4) max_c P_c <= max(24 sigma_K(R)/K, 2 Delta)   (K >= 2); (U5)
//   sum_c (longest c-line - 1) <= 44 (sqrt R + Delta) if K <= 4 or R >= 2^K;
//   (U6) D*(P) <= D*(S), Delta(P) <= Delta(S) for the projections P;
//   (U7) X <= 37 CL(R) + 12 D*^2, and X <= R^2;
//   (U8) 3 X <= 2 R if D* = 0, else X <= R (24 log2 D* + 42) + 12 D*^2;
// and reports the largest X / (CL(R) + Delta^2).
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iterator>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>
typedef long long ll;
typedef std::vector<int> Pt;
static std::vector<std::vector<ll>> sg; // sg[k][m] = sigma_k(m)
static std::vector<ll> f;
static ll ipw(ll b, int e) {
    ll r = 1;
    while (e-- > 0)
        r *= b;
    return r;
}
static void build(int K, int N) {
    f.assign(static_cast<size_t>(N) + 1, 0);
    for (int m = 1; m <= N; ++m)
        f[m] = f[m - 1] + __builtin_popcount(static_cast<unsigned>(m - 1));
    sg.assign(static_cast<size_t>(K) + 1,
              std::vector<ll>(static_cast<size_t>(N) + 1, 0));
    for (int k = 1; k <= K; ++k) {
        ll s = 1, box = 1, u = k;
        int i = 0;
        for (int m = 1; m <= N; ++m) {
            while (m >= box / s * (s + 1)) {
                box = box / s * (s + 1);
                if (++i == k) {
                    i = 0;
                    ++s;
                }
                u = (k - i) * ipw(s + 1, i) * ipw(s, k - i - 1);
                if (i > 0)
                    u += i * ipw(s + 1, i - 1) * ipw(s, k - i);
            }
            sg[k][m] = u + (m > box && k > 1 ? sg[k - 1][m - box] : 0);
        }
    }
}
static int clog(ll a) {
    int d = 0;
    while ((1LL << d) < a)
        ++d;
    return d;
}
static ll fails[9], nsets, nstuck;
static double worst = 0;
static ll worstR = 0, worstD = 0;
static Pt drop(const Pt &v, int c) {
    Pt w = v;
    w.erase(w.begin() + c);
    return w;
}
static ll usum(const std::set<Pt> &S, int K) {
    ll U = 0;
    for (int c = 0; c < K; ++c) {
        std::set<Pt> p;
        std::transform(S.begin(), S.end(), std::inserter(p, p.end()),
                       [c](const Pt &v) { return drop(v, c); });
        U += static_cast<ll>(p.size());
    }
    return U;
}
static void check(const std::set<Pt> &S, int K) {
    const ll R = static_cast<ll>(S.size());
    if (R < 2)
        return;
    ++nsets;
    const double eps = 1e-9, r = static_cast<double>(R);
    std::vector<std::map<Pt, int>> line(K);
    std::vector<std::map<int, int>> sl(K);
    ll U = 0, M = 0, lam = 0;
    for (int c = 0; c < K; ++c) {
        int longest = 0;
        for (const Pt &v : S) {
            longest = std::max(longest, ++line[c][drop(v, c)]);
            ++sl[c][v[c]];
        }
        U += static_cast<ll>(line[c].size());
        M = std::max(M, static_cast<ll>(line[c].size()));
        lam += longest - 1;
    }
    const ll Ds = f[R] - (K * R - U), D = U - sg[K][R];
    const bool big = R >= (1LL << K);
    bool stuck = true;
    for (int q = 0; q < K; ++q) {
        ll top = 0;
        const ll P = static_cast<ll>(line[q].size());
        ll ds = P - R + f[R], dl = P - sg[K][R];
        for (const auto &kv : sl[q]) {
            top = std::max(top, static_cast<ll>(kv.second));
            ds -= f[kv.second];
            dl += K > 1 ? sg[K - 1][kv.second] : 0;
        }
        stuck = stuck && 8 * (R - top) < R;
        const ll b = static_cast<ll>(sl[q].size());
        fails[3] += b > 3 + 4 * ds;
        fails[3] += K >= 2 && static_cast<double>(b) >
                                  3 + 8 * std::pow(r, 1.0 / K) +
                                      8 * static_cast<double>(dl) + eps;
        if (K > 1) {
            std::set<Pt> pr;
            std::transform(line[q].begin(), line[q].end(),
                           std::inserter(pr, pr.end()),
                           [](const auto &kv) { return kv.first; });
            const ll up = usum(pr, K - 1);
            fails[6] += f[P] - ((K - 1) * P - up) > Ds || up - sg[K - 1][P] > D;
        }
    }
    for (const Pt &v : S) {
        ll dg = 0;
        for (int c = 0; c < K; ++c)
            dg += line[c][drop(v, c)] - 1;
        fails[1] += dg > 2 * clog(R) + 6 * Ds;
    }
    if (stuck) {
        ++nstuck;
        fails[2] +=
            static_cast<double>(Ds) < 0.29 * r || (big && 8 * D < K * R);
    }
    if (K >= 2)
        fails[4] += static_cast<double>(M) >
                    std::max(24.0 * static_cast<double>(sg[K][R]) / K,
                             2.0 * static_cast<double>(D)) +
                        eps;
    if (K >= 2 && (K <= 4 || big))
        fails[5] += static_cast<double>(lam) >
                    44 * (std::sqrt(r) + static_cast<double>(D));
    // X = sum over w outside S of (directions with a neighbor in S) - 1
    std::map<Pt, int> cnt;
    for (int c = 0; c < K; ++c)
        for (const auto &kv : line[c])
            for (const auto &sv : sl[c]) {
                // only used values can give two directions
                Pt w(static_cast<size_t>(K));
                for (int j = 0; j < K; ++j)
                    w[j] = j == c ? sv.first : kv.first[j < c ? j : j - 1];
                if (!S.count(w))
                    ++cnt[w];
            }
    const ll X = std::accumulate(
        cnt.begin(), cnt.end(), 0LL,
        [](ll acc, const auto &kv) { return acc + kv.second - 1; });
    const ll cl = R * clog(R);
    fails[7] += X > 37 * cl + 12 * Ds * Ds || X > R * R;
    const double es = static_cast<double>(Ds);
    fails[8] += Ds == 0
                    ? 3 * X > 2 * R
                    : static_cast<double>(X) >
                          r * (24 * std::log2(es) + 42) + 12 * es * es + eps;
    const double ratio =
        static_cast<double>(X) / static_cast<double>(cl + D * D);
    if (ratio > worst) {
        worst = ratio;
        worstR = R;
        worstD = D;
    }
}
int main(int argc, char **argv) {
    const std::string mode = argc > 1 ? argv[1] : "arith";
    if (mode == "arith") {
        const int N = argc > 2 ? atoi(argv[2]) : 200000;
        build(12, N);
        ll bad = 0;
        for (int a = 1; a <= N; ++a) {
            const double h = 0.5 * a * std::log2(static_cast<double>(a));
            const double v = static_cast<double>(f[a]);
            bad += v > h + 1e-6 || v < h - 0.2076 * a - 1e-6;
            bad += static_cast<double>(clog(a)) * clog(a) > 1.8 * a + 1e-9;
            for (ll k = 1; k <= 12; ++k) {
                const ll low = k * a - f[a];
                bad += sg[k][a] < low || (a <= (1LL << k) && sg[k][a] != low);
                bad += a >= (1LL << k) && 4 * sg[k][a] > 3 * k * a;
            }
        }
        printf("arith N=%d: %lld failures\n", N, bad);
        return bad != 0;
    }
    if (mode == "box") {
        const int K = argc - 2;
        std::vector<int> d(K);
        int V = 1;
        for (int c = 0; c < K; ++c)
            V *= d[c] = atoi(argv[2 + c]);
        build(K, V + 1);
        std::vector<Pt> all;
        for (int x = 0; x < V; ++x) {
            Pt p(K);
            int y = x;
            for (int c = 0; c < K; ++c) {
                p[c] = y % d[c];
                y /= d[c];
            }
            all.push_back(p);
        }
        for (ll m = 1; m < (1LL << V); ++m) {
            std::set<Pt> S;
            for (int x = 0; x < V; ++x)
                if (m >> x & 1)
                    S.insert(all[x]);
            check(S, K);
        }
    } else {
        const int K = atoi(argv[2]), n = atoi(argv[3]);
        std::mt19937 g(static_cast<unsigned>(atoi(argv[4])));
        auto rnd = [&](int m) {
            return static_cast<int>(g() % static_cast<unsigned>(m));
        };
        build(K, 20000);
        for (int it = 0; it < n; ++it) {
            // sparse/dense box of random active dimension, plus stars, lines,
            // far points
            std::set<Pt> S;
            const int act = 1 + rnd(K);
            Pt dim(K, 1), p(K, 0);
            ll V = 1;
            const bool star =
                K >= 8 && rnd(3) == 0; // union of a few balls, no box
            for (int j = 0; j < act && !star; ++j) {
                const int c = rnd(K),
                          w = 2 + (rnd(3) == 0 ? rnd(K <= 4 ? 5 : 2) : 0);
                if (dim[c] == 1 && V * w <= 400) {
                    dim[c] = w;
                    V *= w;
                }
            }
            const int keep = rnd(3) == 0 ? 20 + rnd(80) : 100;
            for (;;) {
                if (rnd(100) < keep)
                    S.insert(p);
                int c = 0;
                while (c < K && ++p[c] == dim[c])
                    p[c++] = 0;
                if (c == K)
                    break;
            }
            const int extra = rnd(3) == 0 ? rnd(60) : rnd(8), kind = rnd(4),
                      c0 = rnd(K);
            for (int j = 0; j < extra; ++j) {
                Pt v(K, 0);
                if (kind == 0) { // star at the corner
                    v[rnd(K)] = 1 + rnd(20);
                } else if (kind == 1) { // one long line
                    v[c0] = 1 + j;
                } else if (kind == 2) { // attached to random box points
                    for (int c = 0; c < K; ++c)
                        v[c] = rnd(dim[c]);
                    v[rnd(K)] = 10 + rnd(4);
                } else if (kind == 4) { // two steps from the center
                    v[rnd(K)] = 1 + rnd(6);
                    v[rnd(K)] = 1 + rnd(6);
                } else { // far points
                    for (int c = 0; c < K; ++c)
                        v[c] = 20 + rnd(30);
                }
                S.insert(v);
            }
            check(S, K);
        }
    }
    printf("sets %lld (stuck %lld): failures U1 %lld U2 %lld U3 %lld U4 %lld "
           "U5 %lld U6 %lld "
           "U7 %lld U8 %lld; max X/(CL+Delta^2) = %.4f (R=%lld, Delta=%lld)\n",
           nsets, nstuck, fails[1], fails[2], fails[3], fails[4], fails[5],
           fails[6], fails[7], fails[8], worst, worstR, worstD);
    return 0;
}
