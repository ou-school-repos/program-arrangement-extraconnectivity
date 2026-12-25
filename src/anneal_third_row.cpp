// Annealing search for sets beating the third-row witness in A(k+m, k).
//
// For |S| = D = 2m+2+s, maximizes 2e(S).  The witness (two parallel lines
// joined by m edges plus s words of a third) gives T0 = 2m^2+4m+s^2+3s, i.e.
// boundary W(k) = D*k*m - T0.  A larger 2e(S) refutes the formula at (m,s,k)
// (also requires the complement to stay large, which holds for these sizes).
// Evidence only: a miss is not a proof.
//
//   g++ -O2 -std=c++17 -o anneal_third_row src/anneal_third_row.cpp
//   ./anneal_third_row K M S [ITERS=400000] [RESTARTS=8] [SEED=1] [EXTRA=0]
//   (EXTRA enlarges |S| to 2m+2+s+EXTRA; the boundary is compared with the
//   witness's)
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <random>
#include <vector>

namespace {

int K, M, N;
std::vector<std::vector<int>> verts;
std::vector<std::vector<int>> adj;

void build() {
    std::vector<int> cur;
    std::vector<char> used(N, 0);
    auto rec = [&](auto &&self) -> void {
        if (static_cast<int>(cur.size()) == K) {
            verts.push_back(cur);
            return;
        }
        for (int x = 0; x < N; ++x) {
            if (used[x])
                continue;
            used[x] = 1;
            cur.push_back(x);
            self(self);
            cur.pop_back();
            used[x] = 0;
        }
    };
    rec(rec);
    std::map<std::vector<int>, int> id;
    for (std::size_t i = 0; i < verts.size(); ++i)
        id[verts[i]] = static_cast<int>(i);
    adj.assign(verts.size(), {});
    for (std::size_t i = 0; i < verts.size(); ++i) {
        std::vector<char> in(N, 0);
        for (int x : verts[i])
            in[x] = 1;
        for (int p = 0; p < K; ++p)
            for (int y = 0; y < N; ++y) {
                if (in[y])
                    continue;
                auto w = verts[i];
                w[p] = y;
                adj[i].push_back(id[w]);
            }
    }
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 4) {
        std::fprintf(stderr, "usage: %s K M S [ITERS] [RESTARTS] [SEED]\n",
                     argv[0]);
        return 2;
    }
    K = std::atoi(argv[1]);
    M = std::atoi(argv[2]);
    const int s = std::atoi(argv[3]);
    const long iters = argc > 4 ? std::atol(argv[4]) : 400000;
    const int restarts = argc > 5 ? std::atoi(argv[5]) : 8;
    std::mt19937_64 rng(argc > 6 ? std::atol(argv[6]) : 1);
    N = K + M;
    build();
    const int V = static_cast<int>(verts.size());
    const int D0 = 2 * M + 2 + s;
    const int D = D0 + (argc > 7 ? std::atoi(argv[7]) : 0);
    const long t0 = 2L * M * M + 4L * M + 1L * s * s + 3L * s;
    long best = 0;
    for (int r = 0; r < restarts; ++r) {
        std::vector<char> in(V, 0);
        std::vector<int> mem, cnt(V, 0); // cnt = neighbors inside S
        std::vector<int> pos(V, -1);
        auto add = [&](int v) {
            in[v] = 1;
            pos[v] = static_cast<int>(mem.size());
            mem.push_back(v);
            for (int w : adj[v])
                ++cnt[w];
        };
        auto del = [&](int v) {
            in[v] = 0;
            int p = pos[v];
            mem[p] = mem.back();
            pos[mem[p]] = p;
            mem.pop_back();
            pos[v] = -1;
            for (int w : adj[v])
                --cnt[w];
        };
        // grow a random connected start
        add(static_cast<int>(rng() % V));
        while (static_cast<int>(mem.size()) < D) {
            int v = mem[rng() % mem.size()];
            int w = adj[v][rng() % adj[v].size()];
            if (!in[w])
                add(w);
        }
        long e2 =
            std::accumulate(mem.begin(), mem.end(), 0L,
                            [&](long acc, int v) { return acc + cnt[v]; });
        for (long it = 0; it < iters; ++it) {
            double T = 2.0 * (1.0 - static_cast<double>(it) / iters) + 0.05;
            int out = mem[rng() % mem.size()];
            int cand;
            if (rng() % 8 == 0)
                cand = static_cast<int>(rng() % V);
            else {
                int v = mem[rng() % mem.size()];
                cand = adj[v][rng() % adj[v].size()];
            }
            if (in[cand])
                continue;
            // delta of 2e: remove out (lose 2*cnt[out]), add cand
            long loss = 2L * cnt[out];
            int c = cnt[cand];
            const bool adjc = std::find(adj[out].begin(), adj[out].end(),
                                        cand) != adj[out].end();
            if (adjc)
                --c;
            long delta = 2L * c - loss;
            if (delta >= 0 || std::exp(delta / T) >
                                  std::uniform_real_distribution<>(0, 1)(rng)) {
                del(out);
                add(cand);
                e2 += delta;
                if (e2 > best)
                    best = e2;
            }
        }
    }
    // compare boundaries: size D set vs the size-D0 witness boundary
    const long bnd = 1L * D * K * M - best;
    const long wit = 1L * D0 * K * M - t0;
    std::printf("k=%d m=%d s=%d size=%d bnd=%ld witness=%ld %s\n", K, M, s, D,
                bnd, wit,
                bnd < wit ? "BEATS" : (bnd == wit ? "ties" : "above"));
    return bnd < wit ? 1 : 0;
}
