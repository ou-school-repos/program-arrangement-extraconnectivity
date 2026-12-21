// Joint (defect, collision, internal-edge) state enumerator for tiny A(n,k).
//
// For every nonempty vertex subset S of A(n,k) (injective words, adjacent iff
// they differ in one coordinate) this computes
//   R   = |S|
//   U   = sum_p |pi_p(S)|            (occupied p-lines, summed over coords)
//   D   = k*R - U                    (root defect; sigma_k(R) = min U over R)
//   2e  = internal edges (x2)
//   B   = external vertex boundary
//   X   = sum_p |bd_p(S)| - B        (collision excess)
// and records the JOINT image: for each (R, U, X) the maximum 2e over all
// subsets attaining it, plus a witness subset.  Unlike src/joint_profile.cpp,
// which reports max e, min B and max X separately per (R, U) (possibly
// attained by different S), the coordinates are kept together, so the output
// is the realizable (D, X, 2e) region for each size R -- the state profile
// shared by Papers 1-3 (defect spectrum, collision extrema, edge extrema).
//
// Consistency checks on every subset (exact integer):
//   B = (n-k+1) U - k R - X          (each p-line has exactly n-k+1 words);
//   when c = n-k+1 = 2:  2e = 2(kR - U)  (a line meets S in 0, 1 or 2 words,
//   so D = e exactly -- the A(4,3) identity behind Paper 3 Thm 2.1 at m = 1);
//   when c = 1: 2e = 0.
//
// Evidence only: this is an exhaustive exact-integer scan, not a proof.  Any
// claim derived from its output needs a proof or a documented computer check.
//
// usage: state_enumerator N K [--full] [--witness]
//   --full     print every achieved (R, U, X) row, not just the Pareto frontier
//   --witness  attach a witnessing subset (word indices) to each frontier row
// Build: make bin/state_enumerator

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <vector>

using u64 = std::uint64_t;

int main(int argc, char **argv) {
    if (argc < 3) {
        std::fprintf(stderr,
                     "usage: state_enumerator N K [--full] [--witness]\n");
        return 1;
    }
    const int n = std::atoi(argv[1]);
    const int k = std::atoi(argv[2]);
    bool full = false, with_wit = false;
    for (int i = 3; i < argc; ++i) {
        if (!std::strcmp(argv[i], "--full"))
            full = true;
        else if (!std::strcmp(argv[i], "--witness"))
            with_wit = true;
        else {
            std::fprintf(stderr, "unknown flag %s\n", argv[i]);
            return 1;
        }
    }
    if (n < 1 || k < 1 || k > n) {
        std::fprintf(stderr, "need 1 <= k <= n\n");
        return 1;
    }

    // All injective words of length k over [n].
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
    if (V == 0 || V > 32) {
        std::fprintf(stderr, "V=%d out of range (need 1..32)\n", V);
        return 1;
    }
    const int c = n - k + 1;

    // p-lines: words agreeing on all coordinates except p (cliques of size c);
    // nb[v]: all line-mates of v (the arrangement-graph neighborhood).
    std::vector<std::vector<u64>> lines(k);
    std::vector<u64> nb(V, 0);
    for (int p = 0; p < k; ++p) {
        std::map<std::vector<int>, u64> m;
        for (int v = 0; v < V; ++v) {
            std::vector<int> key = words[v];
            key[p] = -1;
            m[key] |= 1ull << v;
        }
        for (auto &kv : m) {
            lines[p].push_back(kv.second);
            for (int v = 0; v < V; ++v)
                if (kv.second >> v & 1)
                    nb[v] |= kv.second & ~(1ull << v);
        }
    }
    const int maxU = k * static_cast<int>(lines[0].size());
    const int maxX = k * V; // sumbd <= k * V
    const size_t strideU = static_cast<size_t>(maxU) + 1;
    const size_t strideX = static_cast<size_t>(maxX) + 1;
    const size_t cells = static_cast<size_t>(V + 1) * strideU * strideX;
    auto idx = [&](int R, int U, int X) -> size_t {
        return (static_cast<size_t>(R) * strideU + U) * strideX + X;
    };
    std::vector<int> bestE(cells, -1);
    std::vector<u64> wit(cells, 0);

    long bad_id = 0, bad_d = 0;
    const u64 total = 1ull << V;
    for (u64 S = 1; S < total; ++S) {
        const int R = __builtin_popcountll(S);
        u64 un = 0;
        long e2 = 0;
        for (u64 t = S; t; t &= t - 1) {
            const int v = __builtin_ctzll(t);
            e2 += __builtin_popcountll(nb[v] & S);
            un |= nb[v];
        }
        const int B = __builtin_popcountll(un & ~S);
        int U = 0, sumbd = 0;
        for (int p = 0; p < k; ++p) {
            u64 occ = 0;
            for (u64 L : lines[p])
                if (L & S) {
                    ++U;
                    occ |= L;
                }
            sumbd += __builtin_popcountll(occ & ~S);
        }
        const int X = sumbd - B;
        if (B != c * U - k * R - X)
            ++bad_id;
        if (c == 2 && e2 != 2L * (k * R - U))
            ++bad_d; // D = e exactly
        if (c == 1 && e2 != 0)
            ++bad_d;
        const size_t i = idx(R, U, X);
        if (e2 > bestE[i]) {
            bestE[i] = static_cast<int>(e2);
            wit[i] = S;
        }
    }

    std::printf("# state_enumerator A(%d,%d) V=%d lines/coord=%zu c=%d\n", n, k,
                V, lines[0].size(), c);
    std::printf("# identity violations=%ld (B = c*U - k*R - X); line-cap "
                "violations=%ld\n",
                bad_id, bad_d);
    auto print_witness = [&](u64 S) {
        if (!with_wit)
            return;
        std::printf(" w:");
        for (u64 t = S; t; t &= t - 1)
            std::printf(" %d", __builtin_ctzll(t));
    };

    if (full) {
        std::printf("# R U D X maxE2\n");
        for (int R = 0; R <= V; ++R)
            for (int U = 0; U <= maxU; ++U)
                for (int X = 0; X <= maxX; ++X) {
                    const int e = bestE[idx(R, U, X)];
                    if (e >= 0)
                        std::printf("%d %d %d %d %d\n", R, U, k * R - U, X, e);
                }
    }

    // Pareto frontier at fixed (R, U): points (X, 2e) with no other achieved
    // point dominating them in both coordinates.  This is the collision-vs-edge
    // tradeoff curve at fixed defect D = kR - U.
    std::printf("# pareto (R,U): R U D X maxE2\n");
    for (int R = 0; R <= V; ++R)
        for (int U = 0; U <= maxU; ++U) {
            std::vector<std::pair<int, int>> pts; // (X, 2e)
            for (int X = 0; X <= maxX; ++X) {
                const int e = bestE[idx(R, U, X)];
                if (e >= 0)
                    pts.push_back({X, e});
            }
            if (pts.empty())
                continue;
            // Keep maximal points under componentwise <= (both coordinates
            // maximized): sweep X descending, retain strictly improving 2e.
            std::sort(pts.begin(), pts.end(), [](const auto &a, const auto &b) {
                return a.first > b.first;
            });
            int best = -1;
            for (auto &pt : pts) {
                if (pt.second > best) {
                    best = pt.second;
                    std::printf("%d %d %d %d %d", R, U, k * R - U, pt.first,
                                pt.second);
                    print_witness(wit[idx(R, U, pt.first)]);
                    std::printf("\n");
                }
            }
        }

    // Per-R summary: sigma_k(R) = min U (max defect), max U, max X, max 2e.
    std::printf("# per R: R sigma_k(R) maxU maxX maxE2\n");
    for (int R = 1; R <= V; ++R) {
        int minU = -1, hU = -1, hX = -1, hE = -1;
        for (int U = 0; U <= maxU; ++U)
            for (int X = 0; X <= maxX; ++X) {
                const int e = bestE[idx(R, U, X)];
                if (e < 0)
                    continue;
                if (minU < 0 || U < minU)
                    minU = U;
                if (U > hU)
                    hU = U;
                if (X > hX)
                    hX = X;
                if (e > hE)
                    hE = e;
            }
        if (minU >= 0)
            std::printf("%d %d %d %d %d\n", R, minU, hU, hX, hE);
    }
    return (bad_id || bad_d) ? 2 : 0;
}
