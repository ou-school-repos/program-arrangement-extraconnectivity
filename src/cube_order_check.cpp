// Generate initial segments of the Lev-Rudnev cube order on N_0^K directly from
// its comparator and compare defect = K*R - sum_p |pi_p| of every prefix
// against the slice recursion F_K(R) (the Lean function Fk).  Comparator:
// smaller max coordinate first; then smaller largest index attaining the max;
// then recursively compare after deleting that coordinate. Build: g++ -O2
// -std=c++17 -o cube_order_check src/cube_order_check.cpp Usage:
// ./cube_order_check KMAX RMAX SMAX     (SMAX bounds coordinates; need
// (SMAX+1)^K >= RMAX)
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> P;
bool prec(const P &x, const P &y) { // x strictly before y
    int K = x.size();
    if (K == 1)
        return x[0] < y[0];
    int sx = *max_element(x.begin(), x.end()),
        sy = *max_element(y.begin(), y.end());
    if (sx != sy)
        return sx < sy;
    int ix = 0, it = 0;
    for (int p = 0; p < K; p++) {
        if (x[p] == sx)
            ix = p;
        if (y[p] == sy)
            it = p;
    }
    if (ix != it)
        return ix < it;
    P dx, dy;
    for (int p = 0; p < K; p++)
        if (p != ix) {
            dx.push_back(x[p]);
            dy.push_back(y[p]);
        }
    return prec(dx, dy);
}
int main(int argc, char **argv) {
    if (argc != 4 || atoi(argv[1]) < 2 || atoi(argv[2]) < 1 ||
        atoi(argv[3]) < 0) {
        fprintf(stderr,
                "usage: %s KMAX RMAX SMAX (KMAX>=2, RMAX>=1, SMAX>=0)\n",
                argv[0]);
        return 2;
    }
    int KM = atoi(argv[1]), RM = atoi(argv[2]), SM = atoi(argv[3]);
    // slice recursion table
    vector<vector<long>> Fs(KM + 1, vector<long>(RM + 1, 0));
    for (int R = 1; R <= RM; R++)
        Fs[1][R] = R - 1;
    for (int K = 2; K <= KM; K++)
        for (int R = 1; R <= RM; R++) {
            vector<vector<long>> G(R + 1, vector<long>(R + 1, LONG_MIN));
            for (int c = 0; c <= R; c++)
                G[0][c] = 0;
            for (int m = 1; m <= R; m++)
                for (int c = 1; c <= R; c++) {
                    long b = G[m][c - 1];
                    if (c <= m && G[m - c][c] != LONG_MIN)
                        b = max(b, Fs[K - 1][c] + G[m - c][c]);
                    G[m][c] = b;
                }
            long best = LONG_MIN;
            for (int a1 = 1; a1 <= R; a1++)
                if (G[R - a1][a1] != LONG_MIN)
                    best = max(best, Fs[K - 1][a1] + G[R - a1][a1] + R - a1);
            Fs[K][R] = best;
        }
    long bad = 0;
    for (int K = 2; K <= KM; K++) {
        vector<P> pts;
        P x(K, 0);
        function<void(int)> gen = [&](int p) {
            if (p == K) {
                pts.push_back(x);
                return;
            }
            for (int v = 0; v <= SM; v++) {
                x[p] = v;
                gen(p + 1);
            }
        };
        gen(0);
        if ((int)pts.size() < RM) {
            fprintf(stderr, "SMAX too small: (SMAX+1)^%d < RMAX=%d\n", K, RM);
            return 2;
        }
        sort(pts.begin(), pts.end(), prec);
        vector<set<P>> proj(K);
        for (int R = 1; R <= RM && R <= (int)pts.size(); R++) {
            const P &q = pts[R - 1];
            for (int p = 0; p < K; p++) {
                P d;
                for (int t = 0; t < K; t++)
                    if (t != p)
                        d.push_back(q[t]);
                proj[p].insert(d);
            }
            long U = accumulate(proj.begin(), proj.end(), 0L,
                                [](long acc, const set<P> &s) {
                                    return acc + static_cast<long>(s.size());
                                });
            long D = (long)K * R - U;
            if (D != Fs[K][R]) {
                if (bad++ < 10)
                    printf("MISMATCH K=%d R=%d prefixdefect=%ld Fk=%ld\n", K, R,
                           D, Fs[K][R]);
            }
        }
    }
    printf("K<=%d R<=%d: %ld mismatches\n", KM, RM, bad);
    return bad ? 1 : 0;
}
