// Is N(S_r) really an (r-1)-extra cut of A(n,k)?  S_r = first r points of the
// binary cube on d = min(k, n-k) coordinates (coordinate i uses symbols 2i,
// 2i+1; the other coordinates are frozen).  For every 2 <= k < n and
// 1 <= r <= 2^d with n!/(n-k)! <= MAXV, delete N[S_r] and report the component
// sizes of what is left.  A line is printed when some component has < r points
// (then this construction does not give an upper bound at g = r-1).
//
// Build: g++ -O3 -std=c++17 -o hb_upper_check src/hb_upper_check.cpp
// Run:   ./hb_upper_check [MAXV=2000000]
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>

// H(r) = (rk - E(r))(n-k) - C(r), C(r) = (r-1) + sum_{i<r} bitlen(i) - E(r)
static long long H(int r, int n, int k) {
    long long E = 0, BL = 0;
    for (int i = 0; i < r; i++) {
        E += __builtin_popcount(i);
        BL += i ? 32 - __builtin_clz(i) : 0;
    }
    return (long long)(r * k - E) * (n - k) - ((r - 1) + BL - E);
}

int main(int argc, char **argv) {
    const long long maxv = argc > 1 ? atoll(argv[1]) : 2000000;
    int cases = 0, bad = 0, mismatch = 0, cores = 0, badCore = 0;
    for (int n = 3; n <= 12; n++)
        for (int k = 2; k < n; k++) {
            long long size = 1;
            for (int i = 0; i < k; i++)
                size *= n - i;
            if (size > maxv)
                continue;
            std::vector<std::string> V;
            std::string w;
            auto gen = [&](auto &&self, unsigned used) -> void {
                if ((int)w.size() == k) {
                    V.push_back(w);
                    return;
                }
                for (int s = 0; s < n; s++)
                    if (!(used >> s & 1)) {
                        w += char(s);
                        self(self, used | 1u << s);
                        w.pop_back();
                    }
            };
            gen(gen, 0);
            std::unordered_map<std::string, int> id;
            for (int i = 0; i < (int)V.size(); i++)
                id[V[i]] = i;
            auto nbrs = [&](int v, auto &&f) {
                std::string x = V[v];
                const unsigned used = std::accumulate(
                    x.begin(), x.end(), 0u,
                    [](unsigned acc, char c) { return acc | (1u << c); });
                for (int p = 0; p < k; p++) {
                    const char old = x[p];
                    for (int s = 0; s < n; s++)
                        if (!(used >> s & 1)) {
                            x[p] = char(s);
                            f(id.at(x));
                        }
                    x[p] = old;
                }
            };
            const int d = k < n - k ? k : n - k;
            // Core lemma candidate: U = {x : at least 2 coordinates lie
            // outside their pool} is connected and has >= 2^d points.  Pools
            // are {2p,2p+1} for p < d and {d+p} for p >= d.
            if (k >= 3 && n - k >= 2) {
                std::vector<char> seen(V.size(), 0);
                for (int v = 0; v < (int)V.size(); v++) {
                    int off = 0;
                    for (int p = 0; p < k; p++) {
                        const int s = V[v][p];
                        off +=
                            p < d ? s != 2 * p && s != 2 * p + 1 : s != d + p;
                    }
                    seen[v] = off < 2; // excluded from the search
                }
                long long comps = 0, total = 0;
                std::vector<int> q;
                for (int v = 0; v < (int)V.size(); v++) {
                    if (seen[v])
                        continue;
                    q.assign(1, v);
                    seen[v] = 1;
                    for (size_t h = 0; h < q.size(); h++)
                        nbrs(q[h], [&](int u) {
                            if (!seen[u])
                                seen[u] = 1, q.push_back(u);
                        });
                    comps++;
                    total += q.size();
                }
                cores++;
                if (comps != 1 || total < 1 << d) {
                    badCore++;
                    printf("core n=%d k=%d comps=%lld size=%lld\n", n, k, comps,
                           total);
                }
            }
            for (int r = 1; r <= 1 << d; r++) {
                std::vector<char> mark(V.size(), 0); // 1 = in S, 2 = in N(S)
                std::vector<int> S;
                for (int m = 0; m < r; m++) {
                    std::string x;
                    for (int i = 0; i < d; i++)
                        x += char(2 * i + (m >> i & 1));
                    for (int j = 0; j < k - d; j++)
                        x += char(2 * d + j);
                    S.push_back(id.at(x));
                    mark[S.back()] = 1;
                }
                long long boundary = 0;
                for (int v : S)
                    nbrs(v, [&](int u) {
                        if (!mark[u])
                            mark[u] = 2, boundary++;
                    });
                std::vector<char> seen(mark.begin(), mark.end());
                long long comps = 0, smallest = -1;
                std::vector<int> q;
                for (int v = 0; v < (int)V.size(); v++) {
                    if (seen[v])
                        continue;
                    q.assign(1, v);
                    seen[v] = 1;
                    for (size_t h = 0; h < q.size(); h++)
                        nbrs(q[h], [&](int u) {
                            if (!seen[u])
                                seen[u] = 1, q.push_back(u);
                        });
                    comps++;
                    if (smallest < 0 || (long long)q.size() < smallest)
                        smallest = q.size();
                }
                cases++;
                if (boundary != H(r, n, k)) {
                    mismatch++;
                    printf("H mismatch n=%d k=%d r=%d |N(S)|=%lld H=%lld\n", n,
                           k, r, boundary, H(r, n, k));
                }
                // S itself is connected (a cube initial segment) and has r
                // points, so only the rest needs checking.
                if (comps == 0 || smallest < r) {
                    bad++;
                    printf(
                        "n=%d k=%d r=%d |N(S)|=%lld comps=%lld smallest=%lld\n",
                        n, k, r, boundary, comps, smallest);
                } else if (comps > 1)
                    printf("note n=%d k=%d r=%d: %lld components besides S, "
                           "smallest %lld\n",
                           n, k, r, comps, smallest);
            }
        }
    printf("%d cases, %d failures, %d with |N(S)| != H(r)\n", cases, bad,
           mismatch);
    printf("%d cores (k>=3, n-k>=2), %d disconnected or too small\n", cores,
           badCore);
}
