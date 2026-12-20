// How far can one slicing direction be from the size-only phi bound?
//
// For S in A(m+3,3), slicing along one coordinate gives slices Q_s in
// A(m+2,2) with sizes q_s, projection Pi (the occupied lines) of size P and
// R = |S| = sum_s q_s.  The size-only bound of scan_level_sets is
//
//   phi = (m+1)P - R + sum_s max(0, Phi(q_s) + q_s - P),
//
// with Phi(q) the exact profile of A(m+2,2) (finite_slice_bound.hpp,
// boundary_profile_two_small / _large).  If S has no full line in that
// direction then every line holds at most m words, so R <= m P.
//
// This program minimizes phi over all tuples that a real set could produce
// in one direction:
//
//   1 <= q_s <= min(P, (m+2)(m+1)),   exactly t slices, t <= m+3,
//   R = sum q_s,   P <= R <= m P,   R <= |V|/2,   R >= 2h.
//
// R >= 2h holds for every non-clique S of minimum degree >= h: take
// non-adjacent x, y in S.  Each has at least h neighbors in S, and two
// non-adjacent words of A(n,k) have at most 2 common neighbors (Hamming
// distance 2 gives the two mixed words, more gives none), so
//   |S| >= 2 + (h - 2) + (h - 2) + 2 = 2h.
// Cliques are handled separately: a clique of size r lies in a line, r >= h+1,
// and its vertex boundary is at least
//   (m+1-r) + 2 m r >= (m+1-(h+1)) + 2 m (h+1) = (2h+3)m - h = T.
// (A fiber clique with r <= m has no full line, so this case is real; the
// scans skip cliques.)  Hence only non-cliques matter for R >= 2h.
//
// Two more necessary conditions are checked on the (P,R) pairs where phi
// alone is below T = (2h+3)m - h:
//
// (a) Level-set bound.  With c the multiplicity on Omega = A(m+3,2),
//     L_t = {c >= t} and M(y) = max_{x in N[y]} c(x),
//       |dS| >= sum_{t=2}^{m+1} Phi_{m+3,2}(|L_t|) + sum_{y in Pi} (m+1-M(y))
//     (docs/2026-12-19-levelset-audit.md).  Without a full line M(y) <= m,
//     so the second sum is >= P and, with l_t = |L_t| <= P summing to R-P,
//       |dS| >= P + min sum_{t=2}^m Phi_{m+3,2}(l_t) =: level(P,R).
//
// (b) Slice degree.  A word of Q_s has at most min(t-1, m+1) neighbors
//     outside its slice (the other occupied slices), hence internal degree at
//     least h' = max(0, h - min(t-1, m+1)).  If Q_s is not a clique then two
//     non-adjacent words with h' neighbors each and at most 2 common neighbors
//     give q_s >= 2h'.  So q_s < 2h' forces Q_s to be a line clique:
//     h'+1 <= q_s <= m+1 and |dQ_s| = q_s(m-1)+m+1 instead of Phi(q_s).
//
// The program reports, for every m <= M and 2 <= h <= m, the smallest phi and
// the (P,R) window where phi < T, and how many of those survive (a) and (b).
// It is a relaxation: it ignores how the slice images overlap inside the
// projection, so a surviving failure is a candidate shape, not a real set.
//
// Build: make bin/scan_partition_dp
// Usage: bin/scan_partition_dp [M] [-v]
//   M   largest m (default 8)
//   -v  print, for h = m, the failing R interval of every P
#include "finite_slice_bound.hpp"

#include <algorithm>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

int main(int argc, char **argv) {
    int M = 8;
    bool verbose = false;
    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "-v") == 0)
            verbose = true;
        else
            M = std::atoi(argv[i]);
    }
    if (M < 2)
        M = 2;

    const int INF = INT_MAX / 4;
    const long long BIG = 1LL << 50;
    long long totalSurviving = 0;
    for (int m = 2; m <= M; ++m) {
        const int n = m + 3;
        const int sliceMax = (m + 2) * (m + 1);
        const int lineMax = (m + 3) * (m + 2);
        const long long V = static_cast<long long>(n) * (m + 2) * (m + 1);
        const long long half = V / 2;
        const int halfI = static_cast<int>(half);
        const int maxSlices = m + 3;

        std::vector<int> slicePhi(static_cast<std::size_t>(sliceMax) + 1);
        for (int q = 1; q <= sliceMax; ++q)
            slicePhi[static_cast<std::size_t>(q)] =
                static_cast<int>(arrangement::finite::profile_two(m + 2, q));

        std::vector<int> F(static_cast<std::size_t>(sliceMax) + 1);
        for (int q = 1; q <= sliceMax; ++q)
            F[static_cast<std::size_t>(q)] =
                slicePhi[static_cast<std::size_t>(q)] + q;

        // best[P][R] = min over tuples of sum_s max(0, F(q_s) - P).
        std::vector<std::vector<int>> best(
            static_cast<std::size_t>(lineMax) + 1,
            std::vector<int>(static_cast<std::size_t>(half) + 1, INF));

        for (int P = 1; P <= lineMax; ++P) {
            const int qcap = std::min(P, sliceMax);
            const long long rmax =
                std::min({static_cast<long long>(m) * P, half,
                          static_cast<long long>(maxSlices) * qcap});
            if (rmax < P)
                continue;
            const int Rmax = static_cast<int>(rmax);
            std::vector<int> dp(static_cast<std::size_t>(Rmax) + 1, INF);
            std::vector<int> ndp(static_cast<std::size_t>(Rmax) + 1, INF);
            dp[0] = 0;
            for (int t = 1; t <= maxSlices; ++t) {
                std::fill(ndp.begin(), ndp.end(), INF);
                bool any = false;
                for (int R = t; R <= Rmax; ++R) {
                    const int qhi = std::min(qcap, R);
                    int value = INF;
                    for (int q = 1; q <= qhi; ++q) {
                        const int prev = dp[static_cast<std::size_t>(R - q)];
                        if (prev >= INF)
                            continue;
                        const int w =
                            std::max(0, F[static_cast<std::size_t>(q)] - P);
                        value = std::min(value, prev + w);
                    }
                    ndp[static_cast<std::size_t>(R)] = value;
                    if (value < best[static_cast<std::size_t>(P)]
                                    [static_cast<std::size_t>(R)]) {
                        best[static_cast<std::size_t>(P)]
                            [static_cast<std::size_t>(R)] = value;
                        any = true;
                    }
                }
                dp.swap(ndp);
                if (!any && t > 1)
                    break;
            }
        }

        // level(P, R): the level-set bound, with the ordering of the l_t
        // dropped (a relaxation).  Cached per P up to |V|/2 - P.
        std::vector<std::vector<long long>> levelCache(
            static_cast<std::size_t>(lineMax) + 1);
        std::vector<char> levelReady(static_cast<std::size_t>(lineMax) + 1, 0);
        const auto levelBound = [&](int P, int R) -> long long {
            const int S = R - P;
            if (S < 0)
                return 0;
            auto &vec = levelCache[static_cast<std::size_t>(P)];
            if (!levelReady[static_cast<std::size_t>(P)]) {
                const int top = halfI - P;
                std::vector<long long> dp(static_cast<std::size_t>(top) + 1,
                                          BIG);
                dp[0] = 0;
                for (int part = 0; part < m - 1; ++part) {
                    std::vector<long long> ndp(
                        static_cast<std::size_t>(top) + 1, BIG);
                    for (int s = 0; s <= top; ++s) {
                        if (dp[static_cast<std::size_t>(s)] >= BIG)
                            continue;
                        const int qmax = std::min(P, top - s);
                        for (int q = 0; q <= qmax; ++q) {
                            auto &cell = ndp[static_cast<std::size_t>(s + q)];
                            cell = std::min(
                                cell,
                                dp[static_cast<std::size_t>(s)] +
                                    arrangement::finite::profile_two(m + 3, q));
                        }
                    }
                    dp.swap(ndp);
                }
                vec = std::move(dp);
                levelReady[static_cast<std::size_t>(P)] = 1;
            }
            return static_cast<long long>(P) + vec[static_cast<std::size_t>(S)];
        };

        std::printf("m=%d: |V|=%lld half=%lld sliceMax=%d lineMax=%d\n", m, V,
                    half, sliceMax, lineMax);
        for (int h = 2; h <= m; ++h) {
            const long long T = (2LL * h + 3) * m - h;
            long long minPhi = LLONG_MAX;
            int bp = -1, br = -1;
            long long failing = 0, surviving = 0;
            int pmin = INT_MAX, pmax = -1;
            long long rmin = LLONG_MAX, rmax = -1;
            for (int P = 1; P <= lineMax; ++P) {
                long long minAtP = LLONG_MAX;
                int minRAtP = -1;
                std::vector<int> targets;
                for (int R = std::max(P, 2 * h); R <= halfI; ++R) {
                    const int cost = best[static_cast<std::size_t>(P)]
                                         [static_cast<std::size_t>(R)];
                    if (cost >= INF)
                        continue;
                    const long long phi =
                        static_cast<long long>(m + 1) * P - R + cost;
                    if (phi < minPhi) {
                        minPhi = phi;
                        bp = P;
                        br = R;
                    }
                    if (phi < minAtP)
                        minAtP = phi, minRAtP = R;
                    if (phi < T) {
                        ++failing;
                        targets.push_back(R);
                        pmin = std::min(pmin, P);
                        pmax = std::max(pmax, P);
                        rmin = std::min(rmin, static_cast<long long>(R));
                        rmax = std::max(rmax, static_cast<long long>(R));
                    }
                }
                if (verbose && h == m && minAtP < T)
                    std::printf("    P=%d: min phi=%lld at R=%d\n", P, minAtP,
                                minRAtP);
                if (targets.empty())
                    continue;

                // (b) per-t DP with the slice-degree constraint.
                const int Rmax = targets.back();
                std::vector<char> bad(static_cast<std::size_t>(Rmax) + 1, 0);
                std::vector<long long> bestPhi(
                    static_cast<std::size_t>(Rmax) + 1, LLONG_MAX);
                std::vector<int> bestT(static_cast<std::size_t>(Rmax) + 1, -1);
                std::vector<int> dp(static_cast<std::size_t>(Rmax) + 1, INF);
                std::vector<int> ndp(static_cast<std::size_t>(Rmax) + 1, INF);
                dp[0] = 0;
                for (int t = 1; t <= maxSlices; ++t) {
                    const int outside = std::min(t - 1, m + 1);
                    const int hp = std::max(0, h - outside);
                    const int twohp = 2 * hp;
                    std::fill(ndp.begin(), ndp.end(), INF);
                    for (int R = t; R <= Rmax; ++R) {
                        const int qhi = std::min({P, sliceMax, R});
                        int value = INF;
                        for (int q = 1; q <= qhi; ++q) {
                            const int prev =
                                dp[static_cast<std::size_t>(R - q)];
                            if (prev >= INF)
                                continue;
                            int base = slicePhi[static_cast<std::size_t>(q)];
                            if (q < twohp) {
                                // Q_s must be a line clique.
                                if (q < hp + 1 || q > m + 1)
                                    continue;
                                base = std::max(base, q * (m - 1) + m + 1);
                            }
                            const int w = std::max(0, base + q - P);
                            value = std::min(value, prev + w);
                        }
                        ndp[static_cast<std::size_t>(R)] = value;
                        if (value < INF) {
                            const long long phi =
                                static_cast<long long>(m + 1) * P - R + value;
                            if (phi < bestPhi[static_cast<std::size_t>(R)]) {
                                bestPhi[static_cast<std::size_t>(R)] = phi;
                                bestT[static_cast<std::size_t>(R)] = t;
                            }
                            if (phi < T)
                                bad[static_cast<std::size_t>(R)] = 1;
                        }
                    }
                    dp.swap(ndp);
                }
                for (int R : targets) {
                    const std::size_t ri = static_cast<std::size_t>(R);
                    const long long lv = levelBound(P, R);
                    const bool survives = bad[ri] && lv < T;
                    if (verbose && h == m)
                        std::printf("    P=%d R=%d: min_t phi=%lld at t=%d, "
                                    "level=%lld, %s\n",
                                    P, R, bestT[ri] < 0 ? -1LL : bestPhi[ri],
                                    bestT[ri], lv,
                                    survives ? "survives" : "closed");
                    if (survives) {
                        ++surviving;
                        if (verbose && h != m)
                            std::printf("    survives: P=%d R=%d\n", P, R);
                    }
                }
            }
            std::printf("  h=%d T=%lld: min phi=%lld at P=%d R=%d | failing "
                        "(P,R) pairs %lld, P in [%d,%d], R in [%lld,%lld]; "
                        "surviving level+slice-degree %lld\n",
                        h, T, minPhi, bp, br, failing, failing ? pmin : 0,
                        failing ? pmax : 0, failing ? rmin : 0,
                        failing ? rmax : 0, surviving);
            totalSurviving += surviving;
        }
    }
    return totalSurviving == 0 ? 0 : 1;
}
