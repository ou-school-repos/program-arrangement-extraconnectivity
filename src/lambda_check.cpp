// Independent check of lambda_{m+j}(A(m+k,k)) = (m+1)(k-1)m + j*k*m - j(j+1).
//
// lambda_h is the least edge boundary of a vertex set S such that S and its
// complement are connected and both have at least h+1 vertices (merging
// components of an optimal cut reduces to this two-part form).  This is the
// meaning of IsExtraEdgeCut in proofs/Arrangement/EdgeZeroSlackCuts.lean.
//
// usage: lambda_check exact m k       exhaustive, needs (m+k)!/m! <= 32 words
//        lambda_check anneal m k [steps=300000] [seed=1]   upper bound only
#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <string>
#include <vector>

namespace {

using Word = std::vector<int>;

void enumerate(int n, int k, Word &cur, std::vector<bool> &used,
               std::vector<Word> &out) {
    if (static_cast<int>(cur.size()) == k) {
        out.push_back(cur);
        return;
    }
    for (int s = 0; s < n; ++s) {
        if (used[s])
            continue;
        used[s] = true;
        cur.push_back(s);
        enumerate(n, k, cur, used, out);
        cur.pop_back();
        used[s] = false;
    }
}

std::vector<std::vector<int>> build(int n, int k) {
    std::vector<Word> words;
    Word cur;
    std::vector<bool> used(n, false);
    enumerate(n, k, cur, used, words);
    int nv = static_cast<int>(words.size());
    std::vector<std::vector<int>> nbrs(nv);
    for (int a = 0; a < nv; ++a)
        for (int b = a + 1; b < nv; ++b) {
            int diff = 0;
            for (int i = 0; i < k; ++i)
                diff += words[a][i] != words[b][i];
            if (diff == 1) {
                nbrs[a].push_back(b);
                nbrs[b].push_back(a);
            }
        }
    return nbrs;
}

long formula(long m, long k, long j) {
    if (j == m + 1) // two parallel full lines: (2m+2)km - 2m(m+2)
        return (2 * m + 2) * k * m - 2 * m * (m + 2);
    return (m + 1) * (k - 1) * m + j * k * m - j * (j + 1);
}

bool connected(const std::vector<std::vector<int>> &nbrs,
               const std::vector<char> &in, char side) {
    int nv = static_cast<int>(nbrs.size());
    int start = -1, total = 0;
    for (int v = 0; v < nv; ++v)
        if (in[v] == side) {
            ++total;
            if (start < 0)
                start = v;
        }
    if (total == 0)
        return false;
    std::vector<int> stack{start};
    std::vector<char> seen(nv, 0);
    seen[start] = 1;
    int count = 0;
    while (!stack.empty()) {
        int v = stack.back();
        stack.pop_back();
        ++count;
        for (int w : nbrs[v])
            if (in[w] == side && !seen[w]) {
                seen[w] = 1;
                stack.push_back(w);
            }
    }
    return count == total;
}

int boundary(const std::vector<std::vector<int>> &nbrs,
             const std::vector<char> &in) {
    int b = 0;
    for (std::size_t v = 0; v < nbrs.size(); ++v)
        if (in[v])
            b = std::accumulate(nbrs[v].begin(), nbrs[v].end(), b,
                                [&in](int acc, int w) { return acc + !in[w]; });
    return b;
}

void report(int m, int k, const std::vector<int> &bestAt, int nv) {
    for (int j = 1; j <= std::min(m + 1, 9); ++j) {
        int h = m + j;
        int best = 1 << 30;
        if (h + 1 <= nv / 2)
            best = std::accumulate(
                bestAt.begin() + h + 1, bestAt.begin() + nv / 2 + 1, best,
                [](int acc, int x) { return std::min(acc, x); });
        bool applies = m >= j || (j == m + 1 && m >= 4);
        std::printf("lambda_{m+%d}: computed %d, formula %ld %s%s\n", j, best,
                    formula(m, k, j),
                    best == formula(m, k, j) ? "MATCH" : "DIFFERENT",
                    applies ? "" : " (outside proved range)");
    }
}

int exact(int m, int k) {
    auto nbrs = build(m + k, k);
    int nv = static_cast<int>(nbrs.size());
    if (nv > 32) {
        std::fprintf(stderr, "%d words: too many for exact mode\n", nv);
        return 2;
    }
    std::vector<uint32_t> adj(nv, 0);
    for (int v = 0; v < nv; ++v)
        for (int w : nbrs[v])
            adj[v] |= 1u << w;
    std::vector<int> bestAt(nv / 2 + 2, 1 << 30);
    std::vector<char> in(nv);
    for (int r = 2; r <= nv / 2; ++r) {
        uint64_t x = (1ull << r) - 1, limit = 1ull << nv;
        int &best = bestAt[r];
        while (x < limit) {
            uint32_t S = static_cast<uint32_t>(x);
            uint32_t notS = ~S;
            int b = 0;
            for (uint32_t t = S; t && b < best; t &= t - 1)
                b += std::popcount(adj[__builtin_ctz(t)] & notS);
            if (b < best) {
                for (int v = 0; v < nv; ++v)
                    in[v] = (S >> v) & 1;
                if (connected(nbrs, in, 1) && connected(nbrs, in, 0))
                    best = b;
            }
            uint64_t c = x & -x, rr = x + c;
            x = (((rr ^ x) >> 2) / c) | rr;
        }
    }
    report(m, k, bestAt, nv);
    return 0;
}

int anneal(int m, int k, long steps, unsigned seed) {
    auto nbrs = build(m + k, k);
    int nv = static_cast<int>(nbrs.size());
    std::mt19937_64 rng(seed);
    std::vector<int> bestAt(nv / 2 + 2, 1 << 30);
    for (int r = m + 2; r <= std::min(nv / 2, 3 * m + 8); ++r) {
        for (int restart = 0; restart < 6; ++restart) {
            std::vector<char> in(nv, 0);
            std::vector<int> perm(nv);
            for (int i = 0; i < nv; ++i)
                perm[i] = i;
            std::shuffle(perm.begin(), perm.end(), rng);
            for (int i = 0; i < r; ++i)
                in[perm[i]] = 1;
            int cur = boundary(nbrs, in);
            for (long s = 0; s < steps; ++s) {
                double temp = 3.0 * (1.0 - double(s) / steps) + 0.05;
                int a = static_cast<int>(rng() % nv),
                    b = static_cast<int>(rng() % nv);
                if (in[a] == in[b])
                    continue;
                int delta = std::accumulate(
                    nbrs[a].begin(), nbrs[a].end(), 0, [&](int acc, int w) {
                        return acc + (in[w] == in[a] ? 1 : -1);
                    });
                delta = std::accumulate(
                    nbrs[b].begin(), nbrs[b].end(), delta, [&](int acc, int w) {
                        return acc + (in[w] == in[b] ? 1 : -1);
                    });
                delta += 0; // adjacency of a and b is corrected below
                bool adjab = std::find(nbrs[a].begin(), nbrs[a].end(), b) !=
                             nbrs[a].end();
                if (adjab)
                    delta += 2; // the shared edge stays a boundary edge
                bool take = delta <= 0 ||
                            std::exp(-delta / temp) >
                                std::uniform_real_distribution<>(0, 1)(rng);
                if (!take)
                    continue;
                std::swap(in[a], in[b]);
                cur += delta;
                if (cur < bestAt[r] && connected(nbrs, in, 1) &&
                    connected(nbrs, in, 0))
                    bestAt[r] = cur;
            }
        }
    }
    std::printf("A(%d,%d): %d words (annealing, upper bounds only)\n", m + k, k,
                nv);
    report(m, k, bestAt, nv);
    return 0;
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 4)
        return 2;
    std::string mode = argv[1];
    int m = std::atoi(argv[2]), k = std::atoi(argv[3]);
    if (mode == "exact")
        return exact(m, k);
    long steps = argc > 4 ? std::atol(argv[4]) : 300000;
    unsigned seed = argc > 5 ? std::atoi(argv[5]) : 1;
    return anneal(m, k, steps, seed);
}
