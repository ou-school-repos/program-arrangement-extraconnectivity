// Gate for the small-deficit slope bound. For random and clustered R-sets of
// A(n,K), with U = number of roots, Delta = U - sigma_K(R) and I_pq = external
// vertices reached through both lines p and q, checks
//   I_pq <= 4R + Delta^2   and   2X <= K(K-1)(4R + Delta^2).
//
// Build:
//   g++ -O2 -std=c++17 -o codim2_overlap_check src/codim2_overlap_check.cpp
// Usage:
//   codim2_overlap_check [TRIALS] [SEED]
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <set>
#include <vector>
using V = std::vector<int>;
static long ipw(long b, int e) {
    long r = 1;
    while (e-- > 0)
        r *= b;
    return r;
}
static long chain(int n, long t) {
    long s = t / n;
    int i = t % n;
    return ipw(s + 1, i) * ipw(s, n - i);
}
static long sigma(int n, long m) {
    if (m == 0)
        return 0;
    if (n == 1)
        return 1;
    long t = 0;
    for (long u = 0; u <= n * (m + 1); u++)
        if (chain(n, u) <= m)
            t = u;
    long s = t / n;
    int i = t % n;
    long r = 0;
    if (i > 0)
        r += i * ipw(s + 1, i - 1) * ipw(s, n - i);
    r += (n - i) * ipw(s + 1, i) * ipw(s, n - i - 1);
    return r + sigma(n - 1, m - chain(n, t));
}
int main(int argc, char **argv) {
    long trials = argc > 1 ? atol(argv[1]) : 200000;
    std::mt19937 rng(argc > 2 ? atoi(argv[2]) : 1);
    long bad = 0, small = 0;
    double worst = 0;
    for (long it = 0; it < trials; it++) {
        int K = 2 + rng() % 3, R = 1 + rng() % 30;
        int side = 1 + rng() % 6, n = K * side + K + 3;
        bool shared = rng() & 1; // shared alphabet stresses injectivity
        int pool = shared ? side + K : n;
        std::set<V> S;
        auto rnd = [&]() {
            V v(K);
            for (;;) {
                for (int p = 0; p < K; p++)
                    v[p] = shared ? rng() % pool : p * side + rng() % side;
                V t = v;
                std::sort(t.begin(), t.end());
                if (std::adjacent_find(t.begin(), t.end()) == t.end())
                    return v;
            }
        };
        long cap = shared ? 1000000 : ipw(side, K);
        R = std::min<long>(R, cap);
        bool grow = rng() % 3; // grow along lines for low-deficit sets
        for (int tries = 0; (int)S.size() < R && tries < 100000; tries++) {
            if (!grow || S.empty() || rng() % 5 == 0) {
                S.insert(rnd());
                continue;
            }
            // prefer points completing many existing roots
            V best;
            int bs = -1;
            for (int c = 0; c < 12; c++) {
                auto i = S.begin();
                std::advance(i, rng() % S.size());
                V v = *i;
                int p = rng() % K;
                v[p] = shared ? rng() % pool : p * side + rng() % side;
                V t = v;
                std::sort(t.begin(), t.end());
                if (std::adjacent_find(t.begin(), t.end()) != t.end() ||
                    S.count(v))
                    continue;
                int score = 0;
                for (const V &u : S) {
                    int diff = 0;
                    for (int q = 0; q < K; q++)
                        diff += u[q] != v[q];
                    score += diff == 1;
                }
                if (score > bs)
                    bs = score, best = v;
            }
            if (bs >= 0)
                S.insert(best);
        }
        R = S.size();
        long U = 0;
        for (int p = 0; p < K; p++) {
            std::set<V> roots;
            for (V v : S) {
                v[p] = -1;
                roots.insert(v);
            }
            U += roots.size();
        }
        long D = U - sigma(K, R);
        std::map<V, unsigned> ext;
        for (const V &v : S)
            for (int p = 0; p < K; p++)
                for (int y = 0; y < n; y++) {
                    if (std::find(v.begin(), v.end(), y) != v.end())
                        continue;
                    V w = v;
                    w[p] = y;
                    if (!S.count(w))
                        ext[w] |= 1u << p;
                }
        long X = 0;
        std::map<std::pair<int, int>, long> I;
        for (auto &e : ext) {
            X += __builtin_popcount(e.second) - 1;
            for (int p = 0; p < K; p++)
                for (int q = p + 1; q < K; q++)
                    if ((e.second >> p & 1) && (e.second >> q & 1))
                        I[{p, q}]++;
        }
        long B = 4L * R + D * D;
        if (D < 0 || 2 * X > (long)K * (K - 1) * B)
            bad++;
        for (const auto &e : I) {
            if (e.second > B)
                bad++;
            worst = std::max(worst, (double)e.second / B);
        }
        if (D <= 3)
            small++;
    }
    printf(
        "trials=%ld low-deficit(<=3)=%ld violations=%ld max I/(4R+D^2)=%.3f\n",
        trials, small, bad, worst);
    return bad != 0;
}
