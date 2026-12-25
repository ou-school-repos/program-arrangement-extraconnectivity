// Equality in the Paper 3 edit bound, exhaustively on small arrangements.
//
// N = n-k+1 is the number of words on a coordinate line.  With f_L = |S cap L|,
//   psi(S) - D_mid(S) = floor(N/2) * sum_L min(f_L-1, N-f_L)
// (Incidence.psi_eq_midlineDeficit_add), so equality in
//   floor(N/2)|S xor (T u I)| + D_mid(S) <= psi(S)
// for the best T (union of full lines) and I (line-independent) is equivalent
// to
//   d(S) = sum_L min(f_L-1, N-f_L),
// where d(S) = min |S xor (T u I)|.  T u I is *not* the family of sets meeting
// every line in {0,1,N} words: in A(4,2) (N=3), row 0 u {(1,2)} meets column 2
// in two words.  The correct description is that F is a seed iff F minus the
// union of the full lines contained in F is line-independent.  This tool
// computes d(S) by a hypercube BFS from all seeds T u I and compares it with
// the per-line sum.
//
// Equality in the edge-vertex theorem is stronger than d(S) = L(S): the gap is
//   X(S) + D_mid(S) + floor(N/2) (L(S) - d(S)),
// with X = cross_collisions and D_mid = midlineDeficit, so exact equality also
// needs X(S) = 0 and D_mid(S) = 0.  Pass --exact-gap to report that locus.
//
// Build: make bin/scan_edit_equality
// Usage: bin/scan_edit_equality n k [profile]
//   profile: if given, dump the equality sets whose sorted occupied line sizes
//            contain this string (for example "2,2,").
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <iterator>
#include <map>
#include <numeric>
#include <string>
#include <vector>

namespace {

using Mask = std::uint32_t;

int popcount(Mask x) { return __builtin_popcount(x); }

struct Arrangement {
    int n, k, N;
    std::vector<std::vector<int>> words; // injective words
    std::vector<Mask> lines;             // coordinate lines as vertex masks

    Arrangement(int n_, int k_) : n(n_), k(k_), N(n_ - k_ + 1) {
        int total = 1;
        for (int i = 0; i < k; ++i)
            total *= n;
        for (int v = 0; v < total; ++v) {
            int x = v;
            std::vector<int> w(static_cast<std::size_t>(k));
            for (int q = k - 1; q >= 0; --q) {
                w[static_cast<std::size_t>(q)] = x % n;
                x /= n;
            }
            bool injective = true;
            for (int a = 0; a < k; ++a)
                for (int b = a + 1; b < k; ++b)
                    if (w[static_cast<std::size_t>(a)] ==
                        w[static_cast<std::size_t>(b)])
                        injective = false;
            if (injective)
                words.push_back(std::move(w));
        }
        for (int p = 0; p < k; ++p) {
            std::map<std::vector<int>, Mask> groups;
            for (int v = 0; v < static_cast<int>(words.size()); ++v) {
                std::vector<int> key;
                for (int q = 0; q < k; ++q)
                    if (q != p)
                        key.push_back(words[static_cast<std::size_t>(v)]
                                           [static_cast<std::size_t>(q)]);
                groups[key] |= Mask{1} << v;
            }
            std::transform(groups.begin(), groups.end(),
                           std::back_inserter(lines),
                           [](const auto &group) { return group.second; });
        }
    }

    int vertices() const { return static_cast<int>(words.size()); }

    void show(Mask S) const {
        for (int v = 0; v < vertices(); ++v) {
            if (!(S >> v & 1))
                continue;
            std::printf(" (");
            for (int q = 0; q < k; ++q) {
                std::printf("%d", words[static_cast<std::size_t>(v)]
                                       [static_cast<std::size_t>(q)]);
                if (q + 1 < k)
                    std::printf(",");
            }
            std::printf(")");
        }
    }
};

} // namespace

int main(int argc, char **argv) {
    if (argc < 3) {
        std::fprintf(stderr, "usage: %s n k [profile]\n", argv[0]);
        return 1;
    }
    const int n = std::atoi(argv[1]);
    const int k = std::atoi(argv[2]);
    if (k < 1 || k > n) {
        std::fprintf(stderr, "need 1 <= k <= n\n");
        return 1;
    }
    const Arrangement arr(n, k);
    const int Vn = arr.vertices();
    if (Vn > 25) {
        std::fprintf(stderr,
                     "A(%d,%d) has %d vertices; this scan handles at most 25\n",
                     n, k, Vn);
        return 1;
    }
    const Mask full = Mask{1} << Vn;
    const int N = arr.N;

    std::printf("A(%d,%d): N=%d, vertices=%d\n", n, k, N, Vn);

    // For N <= 2 every line has at most two words, so every set is admissible
    // (|S cap L| in {0,1,N}) and both sides are zero.
    if (N <= 2) {
        std::printf("  N <= 2: every one of the %u sets has equality\n", full);
        return 0;
    }

    // Unions of full lines.
    std::vector<Mask> unions{0};
    {
        std::vector<char> seen(full, 0);
        seen[0] = 1;
        for (std::size_t head = 0; head < unions.size(); ++head)
            for (Mask L : arr.lines) {
                const Mask grown = unions[head] | L;
                if (!seen[grown]) {
                    seen[grown] = 1;
                    unions.push_back(grown);
                }
            }
    }

    // Line-independent sets: at most one vertex per line.
    std::vector<Mask> sparse;
    for (Mask S = 0; S < full; ++S) {
        const bool ok =
            std::none_of(arr.lines.begin(), arr.lines.end(),
                         [S](Mask L) { return popcount(S & L) > 1; });
        if (ok)
            sparse.push_back(S);
    }

    std::printf("  unions=%zu independent=%zu\n", unions.size(), sparse.size());

    // BFS distance to the nearest T u I.
    const std::uint8_t INF = 255;
    std::vector<std::uint8_t> dist(full, INF);
    std::vector<Mask> queue;
    queue.reserve(full);
    for (Mask T : unions)
        for (Mask I : sparse) {
            const Mask seed = T | I;
            if (dist[seed] == INF) {
                dist[seed] = 0;
                queue.push_back(seed);
            }
        }
    for (std::size_t head = 0; head < queue.size(); ++head) {
        const Mask cur = queue[head];
        const std::uint8_t next_dist = static_cast<std::uint8_t>(dist[cur] + 1);
        for (int v = 0; v < Vn; ++v) {
            const Mask next = cur ^ (Mask{1} << v);
            if (dist[next] == INF) {
                dist[next] = next_dist;
                queue.push_back(next);
            }
        }
    }

    long long equality = 0, below = 0, above = 0;
    std::map<int, long long> slack;
    std::map<std::string, std::pair<long long, long long>> profiles;
    std::vector<Mask> examples;
    for (Mask S = 0; S < full; ++S) {
        int per_line = 0;
        std::vector<int> sizes;
        for (Mask L : arr.lines) {
            const int f = popcount(S & L);
            if (f) {
                sizes.push_back(f);
                per_line += std::min(f - 1, N - f);
            }
        }
        std::sort(sizes.begin(), sizes.end());
        std::string profile;
        for (int f : sizes) {
            profile += std::to_string(f);
            profile += ',';
        }
        auto &entry = profiles[profile];
        ++entry.first;
        const int d = dist[S];
        ++slack[d - per_line];
        if (d == per_line) {
            ++equality;
            ++entry.second;
            if (examples.size() < 8)
                examples.push_back(S);
        } else if (d < per_line) {
            ++below;
        } else {
            ++above;
        }
    }
    std::printf("  equality %lld, d<L %lld, d>L %lld (d>L must be 0)\n",
                equality, below, above);
    std::printf("  slack (d-L):");
    for (const auto &e : slack)
        std::printf(" %d:%lld", e.first, e.second);
    std::printf("\n  profiles (occupied line sizes -> sets/equality):\n");
    for (auto &e : profiles)
        std::printf("    %-24s %7lld / %7lld%s\n", e.first.c_str(),
                    e.second.first, e.second.second,
                    e.second.first == e.second.second ? "  all equality" : "");
    std::printf("  equality examples:");
    for (Mask S : examples) {
        std::printf("\n   ");
        arr.show(S);
    }
    std::printf("\n");

    if (argc > 3 && std::string(argv[3]) == "--exact-gap") {
        // Exact equality in the edge-vertex theorem needs X = 0, D_mid = 0
        // and d = L, where
        //   X = total_coord_edges - external_neighbors (cross_collisions),
        //   D_mid = sum over occupied lines of
        //           (f-1)(N-f) - N/2 * min(f-1, N-f).
        std::vector<std::vector<Mask>> root(
            static_cast<std::size_t>(k),
            std::vector<Mask>(static_cast<std::size_t>(Vn), 0));
        std::vector<Mask> nbr(static_cast<std::size_t>(Vn), 0);
        for (int v = 0; v < Vn; ++v)
            for (int w = 0; w < Vn; ++w) {
                int diff = 0, at = -1;
                for (int q = 0; q < k; ++q)
                    if (arr.words[static_cast<std::size_t>(v)]
                                 [static_cast<std::size_t>(q)] !=
                        arr.words[static_cast<std::size_t>(w)]
                                 [static_cast<std::size_t>(q)]) {
                        ++diff;
                        at = q;
                    }
                if (diff == 0)
                    for (int p = 0; p < k; ++p)
                        root[static_cast<std::size_t>(p)]
                            [static_cast<std::size_t>(v)] |= Mask{1} << w;
                else if (diff == 1) {
                    nbr[static_cast<std::size_t>(v)] |= Mask{1} << w;
                    root[static_cast<std::size_t>(at)]
                        [static_cast<std::size_t>(v)] |= Mask{1} << w;
                }
            }
        const Mask inside = full - 1;
        // Proposed exact-equality classification for A(n,2), N >= 3:
        // empty, everything, singletons, opposite pairs {(i,j),(j,i)}, one
        // full line, and one-line midpoint cliques of size floor/ceil((N+1)/2).
        const bool classify = k == 2;
        const auto inClassified = [&](Mask S) {
            if (S == Mask{0} || S == inside)
                return true;
            if (popcount(S) == 1)
                return true;
            if (std::any_of(arr.lines.begin(), arr.lines.end(),
                            [S](Mask L) { return S == L; }))
                return true;
            for (Mask L : arr.lines) {
                if (S & ~L)
                    continue;
                const int c = popcount(S);
                if (c == (N + 1) / 2 || c == (N + 2) / 2)
                    return true;
            }
            if (popcount(S) == 2) {
                int v = -1, w = -1;
                for (int i = 0; i < Vn; ++i)
                    if (S >> i & 1) {
                        if (v < 0)
                            v = i;
                        else
                            w = i;
                    }
                if (v >= 0 && w >= 0 &&
                    arr.words[static_cast<std::size_t>(v)][0] ==
                        arr.words[static_cast<std::size_t>(w)][1] &&
                    arr.words[static_cast<std::size_t>(v)][1] ==
                        arr.words[static_cast<std::size_t>(w)][0])
                    return true;
            }
            return false;
        };
        long long exact = 0, eq_not_exact = 0, x_only = 0, dmid_only = 0,
                  both = 0, exactOutside = 0;
        std::vector<Mask> exact_examples;
        for (Mask S = 0; S < full; ++S) {
            int per_line = 0;
            long long dmid = 0;
            for (Mask L : arr.lines) {
                const int f = popcount(S & L);
                if (!f)
                    continue;
                per_line += std::min(f - 1, N - f);
                dmid += (f - 1) * (N - f) - N / 2 * std::min(f - 1, N - f);
            }
            long long total = 0;
            for (int p = 0; p < k; ++p) {
                Mask ru = 0;
                for (int v = 0; v < Vn; ++v)
                    if (S >> v & 1)
                        ru |= root[static_cast<std::size_t>(p)]
                                  [static_cast<std::size_t>(v)];
                total += popcount(ru & ~S & inside);
            }
            Mask nbrU = 0;
            for (int v = 0; v < Vn; ++v)
                if (S >> v & 1)
                    nbrU |= nbr[static_cast<std::size_t>(v)];
            const long long X = total - popcount(nbrU & ~S & inside);
            if (dist[S] != per_line)
                continue;
            if (X == 0 && dmid == 0) {
                ++exact;
                if (classify && !inClassified(S))
                    ++exactOutside;
                if (exact_examples.size() < 12)
                    exact_examples.push_back(S);
            } else {
                ++eq_not_exact;
                if (X > 0 && dmid > 0)
                    ++both;
                else if (X > 0)
                    ++x_only;
                else
                    ++dmid_only;
            }
        }
        std::printf("  exact gap (X=0, D_mid=0, d=L): %lld\n", exact);
        std::printf("  d=L but not exact: %lld (X>0 only %lld, D_mid>0 only "
                    "%lld, both %lld)\n",
                    eq_not_exact, x_only, dmid_only, both);
        if (classify) {
            long long family = 0;
            for (Mask S = 0; S < full; ++S)
                family += inClassified(S) ? 1 : 0;
            std::printf("  classification: family %lld, exact %lld, exact "
                        "outside family %lld\n",
                        family, exact, exactOutside);
        }
        std::printf("  exact examples:");
        for (Mask S : exact_examples) {
            std::printf("\n   ");
            arr.show(S);
        }
        std::printf("\n");

        // Check the corrected seed characterization: F is T u I for some union
        // T of full lines and line-independent I iff F minus its full lines is
        // line-independent.
        long long seeds = 0, matches = 0;
        for (Mask F = 0; F < full; ++F) {
            const Mask tmax = std::accumulate(
                arr.lines.begin(), arr.lines.end(), Mask{0},
                [F](Mask acc, Mask L) { return (F & L) == L ? acc | L : acc; });
            const Mask rem = F & ~tmax;
            bool indep = true;
            for (Mask L : arr.lines)
                if (popcount(rem & L) > 1)
                    indep = false;
            const bool is_seed = dist[F] == 0;
            seeds += is_seed ? 1 : 0;
            matches += (is_seed == indep) ? 1 : 0;
        }
        std::printf("  seeds %lld, agree with 'remainder line-independent': "
                    "%lld of %u\n",
                    seeds, matches, full);
    }

    if (argc > 3 && std::string(argv[3]) != "--exact-gap") {
        const std::string want = argv[3];
        std::printf("  equality sets with profile containing \"%s\":\n",
                    want.c_str());
        for (Mask S = 0; S < full; ++S) {
            int per_line = 0;
            std::vector<int> sizes;
            for (Mask L : arr.lines) {
                const int f = popcount(S & L);
                if (f) {
                    sizes.push_back(f);
                    per_line += std::min(f - 1, N - f);
                }
            }
            std::sort(sizes.begin(), sizes.end());
            std::string profile;
            for (int f : sizes) {
                profile += std::to_string(f);
                profile += ',';
            }
            if (profile.find(want) == std::string::npos || dist[S] != per_line)
                continue;
            std::printf("   ");
            arr.show(S);
            std::printf("\n");
        }
    }
    return 0;
}
