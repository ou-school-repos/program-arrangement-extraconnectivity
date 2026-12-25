// Sizes-only test of the stability route for the slope window.
//
// Slicing an R-point set S in dimension K along one coordinate gives a
// partition R = a_1 + ... + a_t. Its slack is
//   s = sum_i sigma_{K-1}(a_i) + max_i a_i - sigma_K(R) >= 0,
// and a set with Delta(S) = Delta has slack at most Delta. If small slack could
// sit far from every tight (slack 0) partition, a Delta >= 1 set could not be
// moved to a Delta = 0 set by few point moves.
//
// For partitions with at most 4 parts this computes, by breadth-first search
// from the tight partitions (one move takes a point from one part to another,
// an empty part allowed), the distance of every partition to the nearest tight
// one, and prints for each slack s <= SMAX the largest distance seen, next to
// R / K^2.
//
// usage: partition_slack K RMIN RMAX [SMAX]
//        partition_slack moves K a_1 a_2 ...  (slack and moves to the nearest
//        tight partition, any number of parts)
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <numeric>
#include <unordered_map>
#include <vector>

namespace {
using Part = std::array<int, 4>; // sorted descending, zero padded
std::vector<std::vector<long long>> sg;

// sigma_k(a) = sigma_k(I) + sigma_{k-1}(a - I), I the largest closed size <= a
void build(int K, int N) {
    sg.assign(K + 1, std::vector<long long>(N + 1, 0));
    for (int a = 1; a <= N; ++a)
        sg[1][a] = 1;
    for (int k = 2; k <= K; ++k)
        for (int a = 1; a <= N; ++a) {
            int s = 1;
            while (true) {
                long long p = 1;
                for (int c = 0; c < k; ++c)
                    p *= s + 1;
                if (p > a)
                    break;
                ++s;
            }
            long long I = 1;
            int i = 0;
            for (int c = 0; c < k; ++c)
                I *= s;
            while (i < k && I / s * (s + 1) <= a) {
                I = I / s * (s + 1);
                ++i;
            }
            // closed box: i sides s+1, k-i sides s
            const long long face1 = I / (s + 1), face0 = I / s;
            sg[k][a] = i * face1 + (k - i) * face0 + sg[k - 1][a - I];
        }
}

long long key(const Part &p) {
    return ((((long long)p[0] * 2048 + p[1]) * 2048 + p[2]) * 2048) + p[3];
}

Part norm(Part p) {
    std::sort(p.begin(), p.end(), [](int x, int y) { return x > y; });
    return p;
}
// Moves from the partition v to the nearest tight partition, with any number
// of parts: half the L1 distance of the sorted vectors (zero padded), as one
// move takes a point from one part to another. Dynamic program over the first
// |v| parts of w by (remaining sum, cap, L1 so far) of the least value of
// w_1 + sum sigma_{K-1}(w_i); the parts of w beyond |v| face zeros, cost their
// sum, and contribute their least sigma sum G[rem][cap].
int movesToTight(int K, std::vector<int> v) {
    std::sort(v.begin(), v.end(), [](int x, int y) { return x > y; });
    const int R = std::accumulate(v.begin(), v.end(), 0);
    const long long target = sg[K][R], INF = 1LL << 50;
    std::vector<std::vector<long long>> G(R + 1,
                                          std::vector<long long>(R + 1, INF));
    for (int c = 0; c <= R; ++c)
        G[0][c] = 0;
    for (int r = 1; r <= R; ++r)
        for (int c = 1; c <= R; ++c)
            for (int t = 1; t <= std::min(r, c); ++t)
                G[r][c] = std::min(G[r][c], sg[K - 1][t] + G[r - t][t]);
    const int CM = 2 * R + 1; // L1 so far
    auto idx = [&](int r, int c, int l) {
        return ((size_t)r * (R + 1) + c) * CM + l;
    };
    std::vector<long long> cur((size_t)(R + 1) * (R + 1) * CM, INF), nxt;
    cur[idx(R, R, 0)] = 0;
    for (size_t i = 0; i < v.size(); ++i) {
        nxt.assign(cur.size(), INF);
        for (int r = 0; r <= R; ++r)
            for (int c = 0; c <= R; ++c)
                for (int l = 0; l < CM; ++l) {
                    const long long b = cur[idx(r, c, l)];
                    if (b >= INF)
                        continue;
                    for (int w = 0; w <= std::min(r, c); ++w) {
                        if (w == 0 && r > 0 && i == 0)
                            continue;
                        const int nl = l + std::abs(w - v[i]);
                        if (nl >= CM)
                            continue;
                        long long val = b;
                        if (w > 0)
                            val += sg[K - 1][w] + (i == 0 ? w : 0);
                        // after a zero part every later part is zero
                        const int nc = w == 0 ? 0 : w;
                        long long &t = nxt[idx(r - w, nc, nl)];
                        t = std::min(t, val);
                    }
                }
        cur.swap(nxt);
    }
    int best = 1 << 30;
    for (int r = 0; r <= R; ++r)
        for (int c = 0; c <= R; ++c)
            for (int l = 0; l < CM; ++l) {
                const long long b = cur[idx(r, c, l)];
                if (b >= INF || G[r][c] >= INF)
                    continue;
                if (b + G[r][c] == target)
                    best = std::min(best, (l + r) / 2);
            }
    return best;
}
} // namespace

int main(int argc, char **argv) {
    if (argc > 3 && !strcmp(argv[1], "moves")) { // moves K a_1 a_2 ...
        const int K = atoi(argv[2]);
        std::vector<int> v;
        int R = 0;
        for (int i = 3; i < argc; ++i) {
            v.push_back(atoi(argv[i]));
            R += v.back();
        }
        build(K, R);
        const long long sl = std::accumulate(
            v.begin(), v.end(),
            *std::max_element(v.begin(), v.end()) - sg[K][R],
            [K](long long acc, int x) { return acc + sg[K - 1][x]; });
        printf("K=%d R=%d slack=%lld moves to tight (any parts)=%d\n", K, R, sl,
               movesToTight(K, v));
        return 0;
    }
    if (argc < 4)
        return fprintf(stderr, "usage: partition_slack K RMIN RMAX [SMAX]\n"),
               1;
    const int K = atoi(argv[1]), r0 = atoi(argv[2]), r1 = atoi(argv[3]);
    const int smax = argc > 4 ? atoi(argv[4]) : 2 * K;
    if (K < 2 || r1 < r0 || r1 > 2000)
        return fprintf(stderr, "need K >= 2, RMIN <= RMAX <= 2000\n"), 2;
    build(K, r1);
    for (int R = r0; R <= r1; ++R) {
        std::vector<Part> all;
        for (int a = 1; a <= R; ++a)
            for (int b = 0; b <= std::min(a, R - a); ++b)
                for (int c = 0; c <= std::min(b, R - a - b); ++c) {
                    const int d = R - a - b - c;
                    if (d <= c && (d == 0 || c > 0) && (c == 0 || b > 0))
                        all.push_back({a, b, c, d});
                }
        std::unordered_map<long long, int> dist;
        dist.reserve(all.size() * 2);
        std::deque<Part> q;
        auto slack = [&](const Part &p) {
            // sg[.][0] = 0, so empty parts add nothing
            return std::accumulate(
                p.begin(), p.end(), (long long)p[0] - sg[K][R],
                [K](long long acc, int x) { return acc + sg[K - 1][x]; });
        };
        for (const Part &p : all)
            if (slack(p) == 0) {
                dist[key(p)] = 0;
                q.push_back(p);
            }
        while (!q.empty()) {
            const Part p = q.front();
            q.pop_front();
            const int dp = dist[key(p)];
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j)
                    if (i != j && p[i] > 0) {
                        Part n = p;
                        --n[i];
                        ++n[j];
                        n = norm(n);
                        if (dist.emplace(key(n), dp + 1).second)
                            q.push_back(n);
                    }
        }
        std::vector<int> worst(smax + 1, -1);
        std::vector<Part> arg(smax + 1);
        for (const Part &p : all) {
            const long long s = slack(p);
            if (s < 0)
                return fprintf(stderr, "negative slack at R=%d\n", R), 3;
            if (s <= smax && dist[key(p)] > worst[s]) {
                worst[s] = dist[key(p)];
                arg[s] = p;
            }
        }
        printf("K=%d R=%d R/K^2=%.1f  max dist by slack:", K, R,
               (double)R / (K * K));
        for (int s = 1; s <= smax; ++s)
            printf(" %d", worst[s]);
        int sw = 1;
        for (int s = 1; s <= smax; ++s)
            if (worst[s] > worst[sw])
                sw = s;
        printf("  (worst s=%d at %d+%d+%d+%d)\n", sw, arg[sw][0], arg[sw][1],
               arg[sw][2], arg[sw][3]);
    }
    return 0;
}
