// Enumerate connected R-sets of A(n,k) containing the fixed vertex (0,1,..,k-1)
// and report, per R: the minimum U = sum of unique roots, the minimum boundary
// among sets attaining it, and the overall minimum boundary (with the U it
// occurs at).  Tests whether minimum boundary is attained at minimum U (the
// large-slack "subset-root monotonicity" reduction). Build: g++ -O2 -std=c++17
// -o min_unique_roots src/min_unique_roots.cpp Usage: ./min_unique_roots K N
// RMAX [UCAP] With UCAP, only sets with U <= UCAP are kept at every level.
// Removing a non-cut vertex never raises U, so the kept family is complete for
// all connected sets with U <= UCAP.
#include <bits/stdc++.h>
using namespace std;
int K, N;
vector<vector<int>> verts; // id -> tuple
map<vector<int>, int> idOf;
vector<vector<int>> nbr; // adjacency
int main(int argc, char **argv) {
    if (argc < 4 || argc > 5 || atoi(argv[1]) < 1 ||
        atoi(argv[2]) < atoi(argv[1]) || atoi(argv[3]) < 1) {
        fprintf(stderr, "usage: %s K N RMAX [UCAP] (1<=K<=N, RMAX>=1)\n",
                argv[0]);
        return 2;
    }
    K = atoi(argv[1]);
    N = atoi(argv[2]);
    int RMAX = atoi(argv[3]);
    long UCAP = argc > 4 ? atol(argv[4]) : LONG_MAX;
    vector<int> t(K);
    function<void(int, vector<bool> &)> gen = [&](int p, vector<bool> &used) {
        if (p == K) {
            idOf[t] = static_cast<int>(verts.size());
            verts.push_back(t);
            return;
        }
        for (int s = 0; s < N; s++)
            if (!used[s]) {
                used[s] = true;
                t[p] = s;
                gen(p + 1, used);
                used[s] = false;
            }
    };
    vector<bool> used(N, false);
    gen(0, used);
    int V = static_cast<int>(verts.size());
    nbr.assign(V, {});
    for (int v = 0; v < V; v++)
        for (int p = 0; p < K; p++)
            for (int y = 0; y < N; y++) {
                if (y == verts[v][p])
                    continue;
                bool ok = true;
                for (int q = 0; q < K; q++)
                    if (q != p && verts[v][q] == y)
                        ok = false;
                if (!ok)
                    continue;
                auto w = verts[v];
                w[p] = y;
                nbr[v].push_back(idOf[w]);
            }
    vector<int> start(K);
    iota(start.begin(), start.end(), 0);
    int v0 = idOf[start];
    set<vector<int>> level;
    level.insert({v0});
    for (int R = 1; R <= RMAX; R++) {
        long umin = LONG_MAX, bAtUmin = LONG_MAX, bmin = LONG_MAX, uAtBmin = 0;
        for (const auto &S : level) {
            set<int> Sset(S.begin(), S.end());
            set<int> bd;
            for (int v : S)
                for (int w : nbr[v])
                    if (!Sset.count(w))
                        bd.insert(w);
            long U = 0;
            for (int p = 0; p < K; p++) {
                set<vector<int>> roots;
                for (int v : S) {
                    auto r = verts[v];
                    r[p] = -1;
                    roots.insert(r);
                }
                U += roots.size();
            }
            long b = bd.size();
            if (U < umin) {
                umin = U;
                bAtUmin = b;
            } else if (U == umin)
                bAtUmin = min(bAtUmin, b);
            if (b < bmin || (b == bmin && U < uAtBmin)) {
                bmin = b;
                uAtBmin = U;
            }
        }
        printf(
            "R=%d sets=%zu Umin=%ld minBdAtUmin=%ld minBd=%ld (at U=%ld) %s\n",
            R, level.size(), umin, bAtUmin, bmin, uAtBmin,
            bmin == bAtUmin ? "OK" : "VIOLATION: min boundary not at min U");
        if (UCAP != LONG_MAX)
            printf(
                "  [restricted to kept sets with U<=%ld; verdict/minBd cover "
                "only those]\n",
                UCAP);
        fflush(stdout);
        if (R == RMAX)
            break;
        set<vector<int>> nxt;
        for (const auto &S : level) {
            set<int> Sset(S.begin(), S.end());
            for (int v : S)
                for (int w : nbr[v])
                    if (!Sset.count(w)) {
                        auto T = S;
                        T.push_back(w);
                        sort(T.begin(), T.end());
                        if (UCAP != LONG_MAX) {
                            long U = 0;
                            for (int p = 0; p < K; p++) {
                                set<vector<int>> roots;
                                for (int x : T) {
                                    auto r = verts[x];
                                    r[p] = -1;
                                    roots.insert(r);
                                }
                                U += roots.size();
                            }
                            if (U > UCAP)
                                continue;
                        }
                        nxt.insert(T);
                    }
        }
        level.swap(nxt);
    }
}
