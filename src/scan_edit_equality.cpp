// Equality in the Paper 3 edit bound, exhaustively on small arrangements.
//
// N = n-k+1 is the number of words on a coordinate line.  With f_L = |S cap L|,
//   psi(S) - D_mid(S) = floor(N/2) * sum_L min(f_L-1, N-f_L)
// (Incidence.psi_eq_midlineDeficit_add), so equality in
//   floor(N/2)|S xor (T u I)| + D_mid(S) <= psi(S)
// for the best T (union of full lines) and I (line-independent) is equivalent
// to
//   d(S) = sum_L min(f_L-1, N-f_L),
// where d(S) = min |S xor (T u I)|.  Equivalently (T u I is exactly a set F
// with |F cap L| in {0,1,N} for every line L), d(S) is the distance from S to
// that family.  This tool computes d(S) by a hypercube BFS from all seeds T u I
// and compares it with the per-line sum.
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
    if (argc > 3) {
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
