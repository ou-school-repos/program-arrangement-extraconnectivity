// Is there a CHAIN of optimal K=3 down-sets?  I.e. optimal plane partitions P_1
// < P_2 < ...
// (|P_R| = R, each P_{R+1} = P_R plus one cell) all attaining Umin(R)?  Pass 1
// finds Umin, pass 2 collects the optimal plane partitions, then a DP finds
// chain-reachable ones. Build: g++ -O2 -std=c++17 -o plane_partition_chain
// src/plane_partition_chain.cpp Usage: ./plane_partition_chain RMAX
#include "plane_partition_enumerator.hpp"
#include <bits/stdc++.h>
using namespace std;
typedef PlanePartition PP;
int RMAX;
vector<long> best;
vector<set<PP>> opt;
// remove one removable cell (a corner); returns all PPs obtained
vector<PP> removals(const PP &p) {
    vector<PP> out;
    for (size_t i = 0; i < p.size(); i++)
        for (size_t j = 0; j < p[i].size(); j++) {
            int v = p[i][j];
            bool okR = (j + 1 >= p[i].size()) || p[i][j + 1] < v;
            bool okD =
                (i + 1 >= p.size()) || j >= p[i + 1].size() || p[i + 1][j] < v;
            if (!(okR && okD))
                continue;
            PP q = p;
            q[i][j]--;
            if (q[i][j] == 0) {
                q[i].pop_back();
                if (q[i].empty())
                    q.erase(q.begin() + i);
            }
            out.push_back(q);
        }
    return out;
}
int main(int argc, char **argv) {
    if (argc != 2 || (RMAX = atoi(argv[1])) < 1) {
        fprintf(stderr, "usage: %s RMAX (RMAX>=1)\n", argv[0]);
        return 2;
    }
    best.assign(RMAX + 1, LONG_MAX);
    enumerate_plane_partitions(RMAX, [&](const PP &, int tot, long U) {
        best[tot] = min(best[tot], U);
    });
    opt.assign(RMAX + 1, {});
    enumerate_plane_partitions(RMAX, [&](const PP &p, int tot, long U) {
        if (U == best[tot])
            opt[tot].insert(p);
    });
    vector<set<PP>> reach(RMAX + 1);
    reach[1] = opt[1];
    int firstFail = -1;
    for (int R = 2; R <= RMAX; R++) {
        for (auto &p : opt[R])
            for (auto &q : removals(p))
                if (reach[R - 1].count(q)) {
                    reach[R].insert(p);
                    break;
                }
        printf("R=%d optimal=%zu chain-reachable=%zu\n", R, opt[R].size(),
               reach[R].size());
        if (reach[R].empty() && firstFail < 0)
            firstFail = R;
    }
    printf(firstFail < 0 ? "CHAIN EXISTS up to R=%d\n"
                         : "CHAIN BREAKS at R=%d\n",
           firstFail < 0 ? RMAX : firstFail);
}
