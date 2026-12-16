// Exact max defect F_3(R) = 3R - min sum_p |pi_p(S)| over R-sets S in A(n,3), n
// large. Reduction: injectivity is free (coordinate p value i <-> symbol 3*i+p,
// so U is the same as on the grid N^3), and compression to down-sets does not
// increase sum_p |pi_p|.  Down-sets of N^3 are plane partitions (rows =
// partitions, each row componentwise <= the previous).  For a plane partition
// with rows r_0, r_1, ...:
//   |pi_3| = number of nonzero cells = sum of row lengths,
//   |pi_1| = sum_j r_0[j],   |pi_2| = sum_i r_i[0].
// Prints F_3(R) for R=1..RMAX for comparison with slice_defect_recursion.
// Build: g++ -O2 -std=c++17 -o plane_partition_defect
// src/plane_partition_defect.cpp Usage: ./plane_partition_defect RMAX
#include <bits/stdc++.h>
using namespace std;
int RMAX;
vector<long> best; // min U per size
long long nodes = 0;
vector<int> row0;
// prev: previous row; tot: total cells so far; U parts
void rec(const vector<int> &prev, int tot, long foot, long sumFirst,
         long row0sum) {
    nodes++;
    long U = foot + sumFirst + row0sum;
    if (tot > 0 && U < best[tot])
        best[tot] = U;
    // choose next row: a nonincreasing sequence <= prev componentwise, length
    // <= prev length
    int budget = RMAX - tot;
    if (budget <= 0)
        return;
    vector<int> row;
    function<void(int, int, int)> gen = [&](int pos, int sum, int lastv) {
        // current row prefix = row (possibly empty).  Emit if nonempty.
        if (!row.empty()) {
            rec(row, tot + sum, foot + (long)row.size(), sumFirst + row[0],
                row0sum);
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
int main(int argc, char **argv) {
    RMAX = atoi(argv[1]);
    best.assign(RMAX + 1, LONG_MAX);
    // first row r_0: any partition; build it, then recurse on the later rows
    vector<int> r0;
    function<void(int, int)> gen0 = [&](int sum, int lastv) {
        if (!r0.empty()) {
            long s0 = 0;
            for (int x : r0)
                s0 += x;
            rec(r0, sum, (long)r0.size(), r0[0], s0);
        }
        for (int v = 1; v <= lastv && sum + v <= RMAX; v++) {
            r0.push_back(v);
            gen0(sum + v, v);
            r0.pop_back();
        }
    };
    gen0(0, RMAX);
    printf("K=3:");
    for (int R = 1; R <= RMAX; R++)
        printf(" %ld", 3L * R - best[R]);
    printf("\nnodes=%lld\n", nodes);
}
