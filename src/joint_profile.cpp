// Exhaustive joint profile of A(n,k) for tiny n,k (at most 32 vertices):
// for every vertex subset S, R=|S|, U=sum_p |pi_p(S)|, e=edges inside S,
// B=vertex boundary, X = sum_p |bd_p(S)| - B (collision excess).
// Prints, per (R,U): max e, min B, max X, and checks the identity
//   B = (n-k+1) U - k R - X.
// Build: g++ -O2 -std=c++17 -o joint_profile src/joint_profile.cpp
// Usage: joint_profile N K
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using u32 = uint32_t;
int main(int argc, char **argv) {
    if (argc < 3) {
        std::fprintf(stderr, "usage: joint_profile N K\n");
        return 1;
    }
    const int n = std::atoi(argv[1]);
    const int k = std::atoi(argv[2]);
    std::vector<std::vector<int>> words;
    std::vector<int> cur;
    auto gen = [&](auto &&self, unsigned used) -> void {
        if (static_cast<int>(cur.size()) == k) {
            words.push_back(cur);
            return;
        }
        for (int s = 0; s < n; ++s)
            if (!(used >> s & 1)) {
                cur.push_back(s);
                self(self, used | 1u << s);
                cur.pop_back();
            }
    };
    gen(gen, 0);
    const int V = static_cast<int>(words.size());
    if (V > 32) {
        std::fprintf(stderr, "too many vertices (%d)\n", V);
        return 1;
    }
    std::vector<u32> nb(V, 0);
    std::vector<std::vector<u32>> lines(k);
    for (int p = 0; p < k; ++p) {
        std::map<std::vector<int>, u32> m;
        for (int v = 0; v < V; ++v) {
            std::vector<int> key = words[v];
            key[p] = -1;
            m[key] |= 1u << v;
        }
        for (auto &kv : m) {
            lines[p].push_back(kv.second);
            for (int v = 0; v < V; ++v)
                if (kv.second >> v & 1)
                    nb[v] |= kv.second & ~(1u << v);
        }
    }
    struct Rec {
        int e = -1, B = 1 << 30, X = -1;
    };
    std::map<std::pair<int, int>, Rec> best;
    long bad = 0;
    const uint64_t total = 1ull << V;
    for (uint64_t mm = 1; mm < total; ++mm) {
        const u32 S = static_cast<u32>(mm);
        int R = __builtin_popcount(S);
        int e2 = 0;
        u32 un = 0;
        for (u32 t = S; t; t &= t - 1) {
            int v = __builtin_ctz(t);
            e2 += __builtin_popcount(nb[v] & S);
            un |= nb[v];
        }
        const int B = __builtin_popcount(un & ~S);
        int U = 0, sumbd = 0;
        for (int p = 0; p < k; ++p) {
            u32 occ = 0;
            for (u32 L : lines[p])
                if (L & S) {
                    ++U;
                    occ |= L;
                }
            sumbd += __builtin_popcount(occ & ~S);
        }
        const int X = sumbd - B;
        if (B != (n - k + 1) * U - k * R - X)
            ++bad;
        Rec &r = best[{R, U}];
        if (e2 / 2 > r.e)
            r.e = e2 / 2;
        if (B < r.B)
            r.B = B;
        if (X > r.X)
            r.X = X;
    }
    std::printf("A(%d,%d): V=%d identity violations=%ld\n", n, k, V, bad);
    // Per-coordinate convexity bound on 2e given (R, U): coordinate p has u_p
    // occupied lines of capacity c = n-k+1 (line sizes at most c); maximize
    // over u_0+...+u_{k-1} = U by dynamic programming.
    const int c = n - k + 1;
    // u lines of sizes in [1, c] summing to R: sum s(s-1) <= q c (c-1) + r
    // (r+1) with q = floor((R-u)/(c-1)), r = (R-u) mod (c-1)  (and 0 when c =
    // 1).
    auto f = [&](int R, int u) -> int {
        if (c == 1)
            return 0;
        const int ex = R - u, q = ex / (c - 1), r = ex % (c - 1);
        return q * c * (c - 1) + r * (r + 1);
    };
    std::printf("R U maxE minB maxX bound2e gap(bound2e-2maxE)\n");
    for (const auto &kv : best) {
        const int R = kv.first.first, U = kv.first.second;
        const int lo = (R + c - 1) / c;
        std::vector<long> dp(U + 1, -1);
        dp[0] = 0;
        for (int p = 0; p < k; ++p) {
            std::vector<long> nd(U + 1, -1);
            for (int a = 0; a <= U; ++a)
                if (dp[a] >= 0)
                    for (int u = lo; u <= R && a + u <= U; ++u)
                        nd[a + u] = std::max(nd[a + u], dp[a] + f(R, u));
            dp = nd;
        }
        const long bound = dp[U];
        std::printf("%d %d %d %d %d %ld %ld\n", R, U, kv.second.e, kv.second.B,
                    kv.second.X, bound, bound - 2L * kv.second.e);
    }
    return 0;
}
