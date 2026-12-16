// Extract actual nested chains of optimal down-sets (cell-by-cell) for K=2 and
// K=3.
//   K=2: partitions (Young diagrams), U = #rows + lambda_1.
//   K=3: plane partitions, U = footprint + sum row_0 + sum of first entries.
// For each K prints, per R, #optimal / #chain-reachable (from R=1) / #viable
// (reachable AND extendable by one optimal cell up to RMAX), then ONE full
// chain to RMAX as the sequence of added cells.  Chains are evidence for
// R<=RMAX only, not a construction. Build: g++ -O2 -std=c++17 -o
// optimal_chain_extract src/optimal_chain_extract.cpp Usage:
// ./optimal_chain_extract K RMAX    (K = 2 or 3)
#include <bits/stdc++.h>
using namespace std;
typedef vector<vector<int>>
    PP; // K=3: rows of heights; K=2: each row = {lambda_i}
int K, RMAX;
vector<long> best;
vector<set<PP>> opt;
bool collect = false;
PP cur;
long Ucur(const PP &p) {
    if (K == 2)
        return (long)p.size() + p[0][0];
    long foot = 0, s0 = 0, sf = 0;
    for (auto &r : p) {
        foot += r.size();
        sf += r[0];
    }
    for (int x : p[0])
        s0 += x;
    return foot + s0 + sf;
}
int sizeOf(const PP &p) {
    int s = 0;
    for (auto &r : p)
        for (int x : r)
            s += x;
    return s;
}
void visit(const PP &p, int tot) {
    long U = Ucur(p);
    if (!collect)
        best[tot] = min(best[tot], U);
    else if (U == best[tot])
        opt[tot].insert(p);
}
void rec3(int tot) {
    visit(cur, tot);
    int budget = RMAX - tot;
    if (budget <= 0)
        return;
    const vector<int> prev = cur.back();
    vector<int> row;
    function<void(int, int, int)> gen = [&](int pos, int sum, int lastv) {
        if (!row.empty()) {
            cur.push_back(row);
            rec3(tot + sum);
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
void first3(int sum, vector<int> &r0) {
    if (!r0.empty()) {
        cur.assign(1, r0);
        rec3(sum);
        cur.clear();
    }
    int lastv = r0.empty() ? RMAX : r0.back();
    for (int v = 1; v <= lastv && sum + v <= RMAX; v++) {
        r0.push_back(v);
        first3(sum + v, r0);
        r0.pop_back();
    }
}
void rec2(int tot, int last) { // cur rows are {lambda_i}
    if (!cur.empty())
        visit(cur, tot);
    for (int v = 1; v <= last && tot + v <= RMAX; v++) {
        cur.push_back({v});
        rec2(tot + v, v);
        cur.pop_back();
    }
}
vector<PP> removals(const PP &p) {
    vector<PP> out;
    if (K == 2) {
        for (size_t i = 0; i < p.size(); i++) {
            int v = p[i][0];
            if (i + 1 < p.size() && p[i + 1][0] == v)
                continue;
            PP q = p;
            q[i][0]--;
            if (q[i][0] == 0)
                q.erase(q.begin() + i);
            out.push_back(q);
        }
        return out;
    }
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
// the cell (coordinates) that differs between p and q (q = p minus one cell)
string cellDiff(const PP &p, const PP &q) {
    if (K == 2) {
        for (size_t i = 0; i < p.size(); i++)
            if (i >= q.size() || p[i][0] != q[i][0])
                return "(" + to_string(i) + "," + to_string(p[i][0] - 1) + ")";
    } else {
        for (size_t i = 0; i < p.size(); i++)
            for (size_t j = 0; j < p[i].size(); j++) {
                int a = p[i][j],
                    b = (i < q.size() && j < q[i].size()) ? q[i][j] : 0;
                if (a != b)
                    return "(" + to_string(i) + "," + to_string(j) + "," +
                           to_string(b) + ")";
            }
    }
    return "?";
}
string show(const PP &p) {
    string s;
    for (auto &r : p) {
        s += "[";
        for (size_t j = 0; j < r.size(); j++)
            s += (j ? "," : "") + to_string(r[j]);
        s += "]";
    }
    return s;
}
int main(int argc, char **argv) {
    K = atoi(argv[1]);
    RMAX = atoi(argv[2]);
    best.assign(RMAX + 1, LONG_MAX);
    for (int pass = 0; pass < 2; pass++) {
        collect = pass == 1;
        if (collect)
            opt.assign(RMAX + 1, {});
        if (K == 2) {
            cur.clear();
            rec2(0, RMAX);
        } else {
            vector<int> r0;
            first3(0, r0);
        }
    }
    vector<set<PP>> reach(RMAX + 1), viable(RMAX + 1);
    reach[1] = opt[1];
    for (int R = 2; R <= RMAX; R++)
        for (auto &p : opt[R])
            for (auto &q : removals(p))
                if (reach[R - 1].count(q)) {
                    reach[R].insert(p);
                    break;
                }
    viable[RMAX] = reach[RMAX];
    map<PP, PP> succ; // viable p at R-1 -> a viable successor at R
    for (int R = RMAX; R >= 2; R--)
        for (auto &p : viable[R])
            for (auto &q : removals(p))
                if (reach[R - 1].count(q)) {
                    viable[R - 1].insert(q);
                    if (!succ.count(q))
                        succ[q] = p;
                }
    for (int R = 1; R <= RMAX; R++)
        printf("R=%d U=%ld optimal=%zu reachable=%zu viable=%zu\n", R, best[R],
               opt[R].size(), reach[R].size(), viable[R].size());
    if (viable[1].empty()) {
        printf("NO CHAIN to R=%d\n", RMAX);
        return 0;
    }
    PP p = *viable[1].begin();
    printf("CHAIN (cell added at each R):\nR=1 start %s\n", show(p).c_str());
    for (int R = 2; R <= RMAX; R++) {
        PP nx = succ[p];
        printf("R=%d add %s -> %s\n", R, cellDiff(nx, p).c_str(),
               show(nx).c_str());
        p = nx;
    }
}
