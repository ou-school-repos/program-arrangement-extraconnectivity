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

// Direct hashing of vertices avoids the base-257 overflow/aliasing of a packed
// uint64 key: for K >= 8, 257^K exceeds 2^64 and symbols >= 256 collide.
struct VertHash {
    std::size_t operator()(const Vert &v) const noexcept {
        uint64_t h = 1469598103934665603ULL; // FNV-1a offset basis
        for (int x : v) {
            h ^= static_cast<uint64_t>(x) + 0x9e3779b97f4a7c15ULL;
            h *= 1099511628211ULL;
            h ^= h >> 32;
        }
        // splitmix64 finalizer
        h ^= h >> 30;
        h *= 0xbf58476d1ce4e5b9ULL;
        h ^= h >> 27;
        h *= 0x94d049bb133111ebULL;
        h ^= h >> 31;
        return static_cast<std::size_t>(h);
    }
};

// returns D and X for the set
static void eval(const std::vector<Vert> &V, int &D, int &X) {
    std::unordered_set<Vert, VertHash> in;
    in.reserve(V.size() * 2);
    in.insert(V.begin(), V.end());

    long sumRoots = 0;
    for (int p = 0; p < K; ++p) {
        std::unordered_set<Vert, VertHash> roots;
        roots.reserve(V.size() * 2);
        for (const auto &v : V) {
            Vert r;
            r.reserve(K - 1);
            for (int q = 0; q < K; ++q)
                if (q != p)
                    r.push_back(v[q]);
            roots.insert(std::move(r));
        }
        sumRoots += static_cast<long>(roots.size());
    }
    D = static_cast<int>(static_cast<long>(V.size()) * K - sumRoots);

    // For each external vertex w, record the coordinate directions p in which
    // w is adjacent to some vertex of V.  X = sum_w (mult_V(w) - 1).
    std::unordered_map<Vert, uint64_t, VertHash> mask; // w -> bitmask of dirs
    mask.reserve(V.size() * K * 4);
    for (const auto &v : V) {
        for (int p = 0; p < K; ++p) {
            Vert w = v;
            for (int y = 0; y < NSYM; ++y) {
                if (std::find(v.begin(), v.end(), y) != v.end())
                    continue;
                w[p] = y;
                if (in.count(w))
                    continue;
                mask[w] |= (uint64_t{1} << p);
            }
        }
    }
    long x = 0;
    for (const auto &kv : mask) {
        int m = __builtin_popcountll(kv.second);
        if (m > 1)
            x += m - 1;
    }
    X = static_cast<int>(x);
}

// Box initial segment: with side s minimal such that s^K >= R, write q in base
// s and give coordinate p the private symbols s*p .. s*p+s-1, so every vertex
// is injective and the R vertices are distinct. For R = 2^d, d <= K, this is
// the d-box.
static std::vector<Vert> hammingBallSeed() {
    int s = 2;
    auto holds = [&](int side) {
        long long c = 1;
        for (int p = 0; p < K && c < R; ++p)
            c *= side;
        return c >= R;
    };
    while (!holds(s))
        ++s;
    std::vector<Vert> V;
    V.reserve(R);
    for (int q = 0; q < R; ++q) {
        Vert v(K);
        for (int p = 0, x = q; p < K; ++p, x /= s)
            v[p] = s * p + x % s;
        V.push_back(v);
    }
    return V;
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
        pool = std::max(1, std::min(pool, NSYM));
        Vert v;
        while (static_cast<int>(v.size()) < K) {
            int y = static_cast<int>(rng() % pool);
            if (std::find(v.begin(), v.end(), y) == v.end())
                v.push_back(y);
        }
        return v;
    };

    double best = -1e18;
    int bestD = -1, bestX = -1;
    for (int r = 0; r < restarts; ++r) {
        std::vector<Vert> V;
        std::unordered_set<Vert, VertHash> seen;
        int pool = (r % 2 == 0) ? std::min(K + 3, NSYM) : NSYM;
        if (r % 4 == 0) {
            // Hamming-ball / d-box seed (top hull point for powers of two).
            V = hammingBallSeed();
            std::copy(V.begin(), V.end(), std::inserter(seen, seen.end()));
        } else if (r % 4 == 1) {
            // Perturbed box/Hamming seed: replace 1..3 vertices.
            V = hammingBallSeed();
            int pert = 1 + static_cast<int>(rng() % 3);
            for (int t = 0; t < pert && R > 0; ++t)
                V[rng() % R] = randomVertex(NSYM);
            // Deduplicate while keeping size R.
            std::vector<Vert> W;
            std::copy_if(V.begin(), V.end(), std::back_inserter(W),
                         [&](const Vert &v) { return seen.insert(v).second; });
            while (static_cast<int>(W.size()) < R) {
                Vert v = randomVertex(NSYM);
                if (seen.insert(v).second)
                    W.push_back(v);
            }
            V.swap(W);
        } else if (r % 4 == 3) {
            // Diagonal-style seed, all symbols in [0, NSYM): for K = 2 pair
            // two private symbols per vertex; for K >= 3 use two blocks of R
            // private first/second symbols and a shared (K-2)-symbol tail.
            for (int i = 0; i < R; ++i) {
                Vert v(K);
                if (K == 2) {
                    v[0] = 2 * i;
                    v[1] = 2 * i + 1;
                } else {
                    v[0] = i;
                    v[1] = R + i;
                    for (int q = 2; q < K; ++q)
                        v[q] = 2 * R + (q - 2);
                }
                V.push_back(v);
                seen.insert(v);
            }
        } else {
            while (static_cast<int>(V.size()) < R) {
                Vert v = randomVertex(pool);
                if (seen.insert(v).second)
                    V.push_back(v);
            }
        }
        int D, X;
        eval(V, D, X);
        for (const auto &v : V) {
            auto t = v;
            std::sort(t.begin(), t.end());
            if (std::adjacent_find(t.begin(), t.end()) != t.end() ||
                t.back() >= NSYM) {
                std::fprintf(stderr, "invalid seed vertex\n");
                return 3;
            }
        }
        if (std::unordered_set<Vert, VertHash>(V.begin(), V.end()).size() !=
            static_cast<std::size_t>(R)) {
            std::fprintf(stderr, "duplicate seed vertex\n");
            return 3;
        }
        double cur = X - c0 - mu * (dmax - D);
        if (cur > best) {
            best = cur;
            bestD = D;
            bestX = X;
        }
        for (long it = 0; it < iters; ++it) {
            double temp = 3.0 * (1.0 - static_cast<double>(it) /
                                           static_cast<double>(iters)) +
                          0.05;
            std::vector<Vert> W = V;
            int idx = static_cast<int>(rng() % R);
            const Vert &base = V[rng() % R];
            Vert w = base;
            int p = static_cast<int>(rng() % K);
            int ypool = std::min((rng() & 1) ? K + 4 : NSYM, NSYM);
            int y = static_cast<int>(rng() % std::max(1, ypool));
            bool ok = true;
            for (int q = 0; q < K; ++q)
                if (q != p && w[q] == y)
                    ok = false;
            if (!ok)
                continue;
            w[p] = y;
            bool dup = false;
            for (int i = 0; i < R; ++i)
                if (i != idx && W[i] == w)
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
