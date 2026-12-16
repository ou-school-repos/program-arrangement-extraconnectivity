// Annealing search for violations of the hull-slope conjecture at fixed (k, R).
//
// Maximizes  f(V) = X(V) - C0 - mu*(Dmax - D(V))  over R-sets V of A(n,k), n =
// k*R (the frozen alphabet).  mu* = mu_diag predicts f <= 0 at mu = mu_diag,
// where (Dmax, C0) is the top hull point (e.g. a d-box: (E(R), 0)).  A positive
// f is a counterexample to that value of mu; f == 0 only at the top (and
// diagonal) points means no violation was found (evidence, not proof).
//
//   g++ -O2 -std=c++17 -o anneal_slope src/anneal_slope.cpp
//   ./anneal_slope K R MU DMAX C0 [ITERS=200000] [RESTARTS=20] [SEED=1]
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iterator>
#include <numeric>
#include <random>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Vert = std::vector<int>;

static int K, R, NSYM;

static uint64_t key(const Vert &v) {
    return std::accumulate(v.begin(), v.end(), uint64_t{0},
                           [](uint64_t h, int x) {
                               return h * 257 + static_cast<uint64_t>(x + 1);
                           });
}

// returns D and X for the set
static void eval(const std::vector<Vert> &V, int &D, int &X) {
    std::unordered_set<uint64_t> in;
    in.reserve(V.size() * 2);
    std::transform(V.begin(), V.end(), std::inserter(in, in.end()),
                   [](const Vert &v) { return key(v); });
    long sumRoots = 0;
    for (int p = 0; p < K; ++p) {
        std::unordered_set<uint64_t> roots;
        for (const auto &v : V) {
            uint64_t h = 0;
            for (int q = 0; q < K; ++q)
                if (q != p)
                    h = h * 257 + (uint64_t)(v[q] + 1);
            roots.insert(h);
        }
        sumRoots += (long)roots.size();
    }
    D = (int)((long)V.size() * K - sumRoots);
    std::unordered_map<uint64_t, uint32_t> mask; // w -> bitmask of directions
    mask.reserve(V.size() * K * 4);
    for (const auto &v : V) {
        for (int p = 0; p < K; ++p) {
            Vert w = v;
            for (int y = 0; y < NSYM; ++y) {
                bool used = std::any_of(v.begin(), v.end(),
                                        [&](int c) { return c == y; });
                if (used)
                    continue;
                w[p] = y;
                uint64_t kk = key(w);
                if (in.count(kk))
                    continue;
                mask[kk] |= (1u << p);
            }
        }
    }
    long x = 0;
    for (auto &kv : mask)
        x += __builtin_popcount(kv.second) - 1;
    X = (int)x;
}

int main(int argc, char **argv) {
    if (argc < 6) {
        std::fprintf(stderr,
                     "usage: %s K R MU DMAX C0 [ITERS] [RESTARTS] [SEED]\n",
                     argv[0]);
        return 2;
    }
    K = std::atoi(argv[1]);
    R = std::atoi(argv[2]);
    const double mu = std::atof(argv[3]);
    const int dmax = std::atoi(argv[4]);
    const int c0 = std::atoi(argv[5]);
    const long iters = argc > 6 ? std::atol(argv[6]) : 200000;
    const int restarts = argc > 7 ? std::atoi(argv[7]) : 20;
    std::mt19937_64 rng(argc > 8 ? std::atol(argv[8]) : 1);
    NSYM = K * R;
    std::uniform_real_distribution<double> U(0, 1);

    auto randomVertex = [&](int pool) {
        Vert v;
        while ((int)v.size() < K) {
            int y = (int)(rng() % pool);
            if (std::find(v.begin(), v.end(), y) == v.end())
                v.push_back(y);
        }
        return v;
    };

    double best = -1e18;
    int bestD = -1, bestX = -1;
    for (int r = 0; r < restarts; ++r) {
        std::vector<Vert> V;
        std::unordered_set<uint64_t> seen;
        int pool = (r % 2 == 0) ? K + 3 : NSYM;
        if (r % 4 == 3) {
            // diagonal-style seed: shared k-2 tail, fresh first two symbols
            for (int i = 0; i < R; ++i) {
                Vert v(K);
                v[0] = K + 2 * i;
                v[1] = K + 2 * i + 1;
                for (int q = 2; q < K; ++q)
                    v[q] = q - 2;
                V.push_back(v);
                seen.insert(key(v));
            }
        } else {
            while ((int)V.size() < R) {
                Vert v = randomVertex(pool);
                if (seen.insert(key(v)).second)
                    V.push_back(v);
            }
        }
        int D, X;
        eval(V, D, X);
        double cur = X - c0 - mu * (dmax - D);
        for (long it = 0; it < iters; ++it) {
            double temp = 3.0 * (1.0 - (double)it / iters) + 0.05;
            std::vector<Vert> W = V;
            int idx = (int)(rng() % R);
            const Vert &base = V[rng() % R];
            Vert w = base;
            int p = (int)(rng() % K);
            int y = (int)(rng() % ((rng() & 1) ? K + 4 : NSYM));
            bool ok = true;
            for (int q = 0; q < K; ++q)
                if (q != p && w[q] == y)
                    ok = false;
            if (!ok)
                continue;
            w[p] = y;
            uint64_t kw = key(w);
            bool dup = false;
            for (int i = 0; i < R; ++i)
                if (i != idx && key(W[i]) == kw)
                    dup = true;
            if (dup)
                continue;
            W[idx] = w;
            int D2, X2;
            eval(W, D2, X2);
            double f = X2 - c0 - mu * (dmax - D2);
            if (f >= cur || U(rng) < std::exp((f - cur) / temp)) {
                V.swap(W);
                cur = f;
                D = D2;
                X = X2;
                if (cur > best) {
                    best = cur;
                    bestD = D;
                    bestX = X;
                }
            }
        }
    }
    std::printf("K=%d R=%d mu=%g: best f=%g at (D,X)=(%d,%d)%s\n", K, R, mu,
                best, bestD, bestX, best > 1e-9 ? "  <-- VIOLATION" : "");
    return 0;
}
