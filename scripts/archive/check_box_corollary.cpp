// Exhaustive, shellability-independent check of symbol rigidity and the box
// corollary in the product space [a]^k.
//
// Enumerates every m-subset S of [a]^k containing the origin (WLOG, by
// per-coordinate symbol translation), computes the product defect
//   pdef(S) = sum_q (m - |proj_q(S)|),
// and for every S with pdef(S) = E(m) (maximum defect) checks
//   (1) sum_q (|pi_q(S)| - 1) == bit_length(m-1)      (symbol rigidity)
//   (2) at most one coordinate has 3 symbols, none has >= 4   (box corollary)
// It also reports pdef > E(m) violations (should be none) and a histogram of
// side-shapes. It does NOT assume shellability: all subsets are visited.
//
// Build: g++ -O2 -o build/check_box_corollary scripts/archive/check_box_corollary.cpp
// Usage: check_box_corollary A K MMAX
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
static int A, K, MMAX, NP;
static vector<vector<int>> cnt;         // cnt[q][projection key]
static vector<vector<int>> sym;         // sym[q][symbol] multiplicity
static vector<int> dist, nsym, pw, dig; // distinct projections, symbols
static long long Etab[64];
static map<vector<int>, long long> shapes[64];
static long long total[64], maxdef[64], bad_rigid[64], bad_box[64], over[64];
static int bitlen(int x) {
    int b = 0;
    while (x) {
        b++;
        x >>= 1;
    }
    return b;
}
static int key(int p, int q) { // drop digit q of point p
    int hi = p / pw[q + 1], lo = p % pw[q];
    return hi * pw[q] + lo;
}
static int digit(int p, int q) { return (p / pw[q]) % A; }
static void add(int p, int s) {
    for (int q = 0; q < K; q++) {
        int &c = cnt[q][key(p, q)];
        if (s > 0 && c == 0)
            dist[q]++;
        c += s;
        if (s < 0 && c == 0)
            dist[q]--;
        int &t = sym[q][digit(p, q)];
        if (s > 0 && t == 0)
            nsym[q]++;
        t += s;
        if (s < 0 && t == 0)
            nsym[q]--;
    }
}
static void visit(int m) {
    total[m]++;
    long long pd = (long long)K * m - accumulate(dist.begin(), dist.end(), 0LL);
    if (pd > Etab[m])
        over[m]++;
    if (pd != Etab[m])
        return;
    maxdef[m]++;
    int ex = 0, threes = 0, big = 0;
    vector<int> sh;
    for (int q = 0; q < K; q++) {
        ex += nsym[q] - 1;
        sh.push_back(nsym[q]);
        if (nsym[q] == 3)
            threes++;
        if (nsym[q] >= 4)
            big++;
    }
    sort(sh.rbegin(), sh.rend());
    while (!sh.empty() && sh.back() == 1)
        sh.pop_back();
    shapes[m][sh]++;
    if (ex != bitlen(m - 1))
        bad_rigid[m]++;
    if (threes > 1 || big > 0)
        bad_box[m]++;
}
static void rec(int start, int m) {
    visit(m);
    if (m == MMAX)
        return;
    for (int p = start; p < NP; p++) {
        add(p, 1);
        rec(p + 1, m + 1);
        add(p, -1);
    }
}
int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: A K MMAX\n");
        return 2;
    }
    A = atoi(argv[1]);
    K = atoi(argv[2]);
    MMAX = atoi(argv[3]);
    if (A < 1) {
        fprintf(stderr, "error: A must be >= 1 (got %d)\n", A);
        return 2;
    }
    if (K < 2) {
        fprintf(stderr, "error: K must be >= 2 (got %d); K=1 has vacuous max-defect sets\n", K);
        return 2;
    }
    if (MMAX < 1 || MMAX >= 64) {
        fprintf(stderr, "error: MMAX must be in 1..63 (got %d)\n", MMAX);
        return 2;
    }
    // Also avoid overflow of pw / NP for absurd inputs; pw[K] must fit int.
    {
        long long np = 1;
        for (int i = 0; i < K; i++) {
            np *= A;
            if (np > 100000000LL) {
                fprintf(stderr, "error: A^K is too large for exhaustive enumeration\n");
                return 2;
            }
        }
    }
    pw.assign(K + 2, 1);
    for (int i = 1; i < K + 1; i++) // pw[0..K] are the entries used
        pw[i] = pw[i - 1] * A;
    NP = pw[K];
    for (int i = 0; i < 64; i++) {
        long long s = 0;
        for (int j = 0; j < i; j++)
            s += __builtin_popcount(j);
        Etab[i] = s;
    }
    cnt.assign(K, vector<int>(pw[K - 1] + 1, 0));
    sym.assign(K, vector<int>(A, 0));
    dist.assign(K, 0);
    nsym.assign(K, 0);
    add(0, 1);
    rec(1, 1); // origin pinned
    bool ok = true;
    printf("A=%d K=%d (origin-pinned subsets)\n", A, K);
    for (int m = 1; m <= MMAX; m++) {
        printf("m=%2d subsets=%lld maxdef=%lld pdef>E=%lld rigidity_fail=%lld "
               "box_fail=%lld\n",
               m, total[m], maxdef[m], over[m], bad_rigid[m], bad_box[m]);
        for (const auto &kv : shapes[m]) {
            printf("    shape");
            for (int x : kv.first)
                printf(" %d", x);
            printf(" : %lld\n", kv.second);
        }
        if (over[m] || bad_rigid[m] || bad_box[m])
            ok = false;
    }
    printf(ok ? "ALL CHECKS PASSED\n" : "FAILURES FOUND\n");
    return ok ? 0 : 1;
}
