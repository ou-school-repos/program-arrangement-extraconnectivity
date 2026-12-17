// Falsification test for the general (n,k) extra-connectivity candidate
//
//   H(r) = (r k - E(r)) (n - k) - C(r),  C(r) = r - 1 + BL(r) - E(r),
//   kappa_g(A(n,k)) = min_{g+1 <= r <= 2^d} H(r),  d = min(k, n-k),
//                                                  for g + 1 <= 2^d,
//
// E = `E_seq`, BL = `sum_bit_length`, C = `C_constant`.
//
//   hb_conjecture_check k2 NMAX
//       exact comparison with the proved `kappa_two_formula`.
//   hb_conjecture_check anneal n k RMIN RMAX ITERS [SEED]
//       local search for min |boundary(S)|, |S| = r.  The result is an upper
//       bound on Phi_{n,k}(r); "BELOW" flags a set under the candidate floor
//       min_{r <= s <= 2^k} H(s).
//
// Build: g++ -O3 -std=c++17 -o hb_conjecture_check src/hb_conjecture_check.cpp
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <numeric>
#include <random>
#include <vector>
using ll = long long;
static ll E(ll r) {
    ll e = 0;
    for (ll i = 0; i < r; i++)
        e += __builtin_popcountll(i);
    return e;
}
static ll BL(ll r) {
    ll e = 0;
    for (ll i = 1; i < r; i++)
        e += 64 - __builtin_clzll(i);
    return e;
}
static ll H(ll r, int n, int k) {
    return (r * k - E(r)) * (n - k) - (r - 1 + BL(r) - E(r));
}
static int bitlen(ll x) { return x ? 64 - __builtin_clzll(x) : 0; }
static ll floorH(ll lo, int n, int k) {
    ll best = -1;
    for (ll r = lo; r <= (1LL << std::min(k, n - k)); r++)
        if (best < 0 || H(r, n, k) < best)
            best = H(r, n, k);
    return best;
}

static int k2(int nmax) {
    int bad = 0, total = 0;
    for (int n = 2; n <= nmax; n++)
        for (int g = 0; g < 4; g++) {
            if (n < 2 + bitlen(g) || g + 1 > (1 << std::min(2, n - 2)))
                continue;
            int s = 0;
            while (s * s < 4 * (g + 1))
                s++;
            auto rect = [&](ll t) { return (n - 1) * t - 2 * (t * t / 4); };
            const ll exact = std::min(rect(s), rect(n)),
                     cand = floorH(g + 1, n, 2);
            total++;
            if (exact != cand) {
                bad++;
                printf("n=%d g=%d exact=%lld candidate=%lld\n", n, g, exact,
                       cand);
            }
        }
    printf("k=2: %d cases, %d mismatches\n", total, bad);
    return 0;
}

struct ArrangementGraph {
    int n, k, V, deg;
    std::vector<int> adj;
    std::vector<std::vector<int>> word;
    std::map<std::vector<int>, int> id;
    ArrangementGraph(int n_, int k_) : n(n_), k(k_) {
        std::vector<int> w;
        gen(w, 0);
        V = static_cast<int>(word.size());
        deg = k * (n - k);
        for (const auto &v : word) {
            const int used =
                std::accumulate(v.begin(), v.end(), 0,
                                [](int acc, int s) { return acc | (1 << s); });
            for (int p = 0; p < k; p++)
                for (int s = 0; s < n; s++)
                    if (!(used >> s & 1)) {
                        auto u = v;
                        u[p] = s;
                        adj.push_back(id.at(u));
                    }
        }
    }
    void gen(std::vector<int> &w, int used) {
        if ((int)w.size() == k) {
            id[w] = static_cast<int>(word.size());
            word.push_back(w);
            return;
        }
        for (int s = 0; s < n; s++)
            if (!(used >> s & 1)) {
                w.push_back(s);
                gen(w, used | 1 << s);
                w.pop_back();
            }
    }
};

struct AnnealState {
    const ArrangementGraph &G;
    std::vector<int> cnt, pos, S;
    ll bd = 0;
    explicit AnnealState(const ArrangementGraph &g)
        : G(g), cnt(g.V, 0), pos(g.V, -1) {}
    void add(int v) {
        if (cnt[v] > 0)
            bd--;
        pos[v] = static_cast<int>(S.size());
        S.push_back(v);
        for (int i = 0; i < G.deg; i++) {
            const int u = G.adj[(size_t)v * G.deg + i];
            if (cnt[u]++ == 0 && pos[u] < 0)
                bd++;
        }
    }
    void remove(int v) {
        for (int i = 0; i < G.deg; i++) {
            const int u = G.adj[(size_t)v * G.deg + i];
            if (--cnt[u] == 0 && pos[u] < 0)
                bd--;
        }
        const int last = S.back();
        S[pos[v]] = last;
        pos[last] = pos[v];
        S.pop_back();
        pos[v] = -1;
        if (cnt[v] > 0)
            bd++;
    }
};

static void anneal(int n, int k, int rmin, int rmax, long iters, int seed) {
    ArrangementGraph G(n, k);
    std::mt19937 rng(seed);
    std::uniform_real_distribution<double> unit(0, 1);
    printf("A(%d,%d) V=%d seed=%d\n    r  found  H(r)  floor\n", n, k, G.V,
           seed);
    for (int r = rmin; r <= rmax && r <= G.V / 2; r++) {
        ll best = -1;
        for (int rs = 0; rs < 6; rs++) {
            AnnealState st(G);
            if (rs < 2 && n >= 2 * k && r <= (1 << k)) {
                // cube order: coordinate p uses symbol p or p + k
                for (int i = 0; i < r; i++) {
                    std::vector<int> w(k);
                    for (int p = 0; p < k; p++)
                        w[p] = p + ((i >> p & 1) ? k : 0);
                    st.add(G.id.at(w));
                }
            } else {
                // greedy growth from a random vertex
                st.add(static_cast<int>(rng() % G.V));
                while ((int)st.S.size() < r) {
                    int pick = -1, score = 1 << 30;
                    for (int t = 0; t < 60; t++) {
                        const int u = st.S[rng() % st.S.size()];
                        const int v = G.adj[(size_t)u * G.deg + rng() % G.deg];
                        if (st.pos[v] >= 0)
                            continue;
                        st.add(v);
                        const int b = static_cast<int>(st.bd);
                        st.remove(v);
                        if (b < score)
                            score = b, pick = v;
                    }
                    if (pick >= 0)
                        st.add(pick);
                }
            }
            if (best < 0 || st.bd < best)
                best = st.bd;
            double T = 6.0;
            const double cool = std::pow(0.05 / T, 1.0 / double(iters));
            for (long it = 0; it < iters; it++, T *= cool) {
                if ((int)st.S.size() < 2)
                    break;
                const int out = st.S[rng() % st.S.size()];
                int u = st.S[rng() % st.S.size()];
                int in = G.adj[(size_t)u * G.deg + rng() % G.deg];
                if (rng() % 2) // distance-2 proposal
                    in = G.adj[(size_t)in * G.deg + rng() % G.deg];
                if (st.pos[in] >= 0)
                    continue;
                const ll before = st.bd;
                st.remove(out);
                st.add(in);
                const ll delta = st.bd - before;
                if (delta > 0 && unit(rng) >= std::exp(-double(delta) / T)) {
                    st.remove(in);
                    st.add(out);
                } else if (st.bd < best)
                    best = st.bd;
            }
        }
        const int d = std::min(k, n - k);
        if (r <= (1 << d)) {
            const ll f = floorH(r, n, k);
            printf("%5d %6lld %5lld %6lld%s\n", r, best, H(r, n, k), f,
                   best < f ? "  BELOW" : "");
        } else {
            const ll cube = H(1LL << d, n, k);
            printf("%5d %6lld %5lld  cube=%lld%s\n", r, best, H(r, n, k), cube,
                   best < cube ? "  BELOW_CUBE" : "");
        }
        fflush(stdout);
    }
}

int main(int argc, char **argv) {
    if (argc >= 3 && !std::strcmp(argv[1], "k2"))
        return k2(atoi(argv[2]));
    if (argc >= 7 && !std::strcmp(argv[1], "anneal")) {
        anneal(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]),
               atol(argv[6]), argc > 7 ? atoi(argv[7]) : 1);
        return 0;
    }
    std::puts("usage: k2 NMAX | anneal n k RMIN RMAX ITERS [SEED]");
    return 1;
}
