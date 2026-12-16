// Is there a CHAIN of optimal K=3 down-sets?  I.e. optimal plane partitions P_1
// < P_2 < ...
// (|P_R| = R, each P_{R+1} = P_R plus one cell) all attaining Umin(R)?  Pass 1
// finds Umin, pass 2 collects the optimal plane partitions, then a DP finds
// chain-reachable ones. Build: g++ -O2 -std=c++17 -o plane_partition_chain
// src/plane_partition_chain.cpp Usage: ./plane_partition_chain RMAX
#include <bits/stdc++.h>
using namespace std;
typedef vector<vector<int>> PP;
int RMAX;
vector<long> best;
vector<set<PP>> opt;
bool collect = false;
PP cur;
void rec(int tot, long foot, long sumFirst, long row0sum) {
    if (tot > 0) {
        long U = foot + sumFirst + row0sum;
        if (!collect)
            best[tot] = min(best[tot], U);
        else if (U == best[tot])
            opt[tot].insert(cur);
    }
    int budget = RMAX - tot;
    if (budget <= 0 || cur.empty())
        return;
    const vector<int> prev = cur.back();
    vector<int> row;
    function<void(int, int, int)> gen = [&](int pos, int sum, int lastv) {
        if (!row.empty()) {
            cur.push_back(row);
            rec(tot + sum, foot + (long)row.size(), sumFirst + row[0], row0sum);
            cur.pop_back();
        }
        if (pos >= (int)prev.size())
            return;
        int hi = min(lastv, prev[pos]);
        for (int v = 1; v <= hi && sum + v <= budget; v++) {
            row.push_back(v);
            gen(pos + 1, sum + v, v);
            row.pop_back();
        }
    };
    gen(0, 0, INT_MAX);
}
void first(int sum, vector<int> &r0) {
    if (!r0.empty()) {
        long s0 = accumulate(r0.begin(), r0.end(), 0L);
        cur.assign(1, r0);
        rec(sum, r0.size(), r0[0], s0);
        cur.clear();
    }
    int lastv = r0.empty() ? RMAX : r0.back();
    for (int v = 1; v <= lastv && sum + v <= RMAX; v++) {
        r0.push_back(v);
        first(sum + v, r0);
        r0.pop_back();
    }
}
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
int main(int, char **argv) {
    RMAX = atoi(argv[1]);
    best.assign(RMAX + 1, LONG_MAX);
    vector<int> r0;
    first(0, r0);
    collect = true;
    opt.assign(RMAX + 1, {});
    r0.clear();
    first(0, r0);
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
