// Search for the largest number of edges inside a set of R words of A(m+k,k).
//
// Lemma two-lines and Lemma small-set give exact values for R <= 2m+2, and they
// do not depend on k.  For R = 2m+3 the extremal value is open.  This program
// runs simulated annealing on A(n,k) with n = m+k and prints the best 2|E(S)|
// found, so that the k = 2 value (known exactly from the A(n,2) profile) can be
// compared with k >= 3.  A larger value at k >= 3 would be a counterexample to
// k-independence.
//
// usage: edge_profile_search m k R [restarts=40] [steps=400000] [seed=1]
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <random>
#include <vector>

namespace {

using Word = std::vector<int>;

struct Graph {
    std::vector<Word> words;
    std::vector<std::vector<int>> nbrs;
};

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

Graph build(int n, int k) {
    Graph g;
    Word cur;
    std::vector<bool> used(n, false);
    enumerate(n, k, cur, used, g.words);
    std::map<Word, int> index;
    for (size_t i = 0; i < g.words.size(); ++i)
        index[g.words[i]] = static_cast<int>(i);
    g.nbrs.assign(g.words.size(), {});
    for (size_t i = 0; i < g.words.size(); ++i) {
        for (int p = 0; p < k; ++p) {
            for (int s = 0; s < n; ++s) {
                if (s == g.words[i][p])
                    continue;
                Word w = g.words[i];
                w[p] = s;
                auto it = index.find(w);
                if (it != index.end())
                    g.nbrs[i].push_back(it->second);
            }
        }
    }
    return g;
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 4) {
        std::fprintf(stderr, "usage: %s m k R [restarts] [steps] [seed]\n",
                     argv[0]);
        return 2;
    }
    const int m = std::atoi(argv[1]);
    const int k = std::atoi(argv[2]);
    const int R = std::atoi(argv[3]);
    const int restarts = argc > 4 ? std::atoi(argv[4]) : 40;
    const int steps = argc > 5 ? std::atoi(argv[5]) : 400000;
    const unsigned seed =
        argc > 6 ? static_cast<unsigned>(std::atoi(argv[6])) : 1U;
    const Graph g = build(m + k, k);
    const int nv = static_cast<int>(g.words.size());
    if (R >= nv)
        return 2;
    std::mt19937_64 rng(seed);
    int best = -1;
    for (int rs = 0; rs < restarts; ++rs) {
        std::vector<int> perm(nv);
        for (int i = 0; i < nv; ++i)
            perm[i] = i;
        std::shuffle(perm.begin(), perm.end(), rng);
        std::vector<char> in(nv, 0);
        std::vector<int> members(perm.begin(), perm.begin() + R);
        std::vector<int> pos(nv, -1);
        for (int i = 0; i < R; ++i) {
            in[members[i]] = 1;
            pos[members[i]] = i;
        }
        std::vector<int> din(nv, 0);
        for (int v = 0; v < nv; ++v) {
            for (int w : g.nbrs[v])
                din[v] += in[w];
        }
        int edges =
            std::accumulate(members.begin(), members.end(), 0,
                            [&din](int acc, int v) { return acc + din[v]; }) /
            2;
        for (int step = 0; step < steps; ++step) {
            const double temp =
                2.0 * (1.0 - static_cast<double>(step) / steps) + 0.05;
            const int ui = static_cast<int>(rng() % R);
            const int u = members[ui];
            int v;
            if (rng() % 4 != 0) {
                const int a = members[rng() % R];
                const auto &nb = g.nbrs[a];
                v = nb[rng() % nb.size()];
            } else {
                v = static_cast<int>(rng() % nv);
            }
            if (in[v])
                continue;
            const int adj = std::find(g.nbrs[u].begin(), g.nbrs[u].end(), v) !=
                                    g.nbrs[u].end()
                                ? 1
                                : 0;
            const int delta = din[v] - din[u] - adj;
            const double r = static_cast<double>(rng() % 1000000) / 1e6;
            if (delta >= 0 || r < std::exp(delta / temp)) {
                in[u] = 0;
                for (int w : g.nbrs[u])
                    --din[w];
                in[v] = 1;
                for (int w : g.nbrs[v])
                    ++din[w];
                members[ui] = v;
                edges += delta;
            }
            if (edges > best) {
                best = edges;
            }
        }
    }
    std::printf("m=%d k=%d R=%d  best 2|E|=%d (|E|=%d)\n", m, k, R, 2 * best,
                best);
    return 0;
}
