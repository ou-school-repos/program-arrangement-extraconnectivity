// Compare the closed "cube order" recurrence (claimed Lev-Rudnev /
// Bollobas-Leader form)
//   F(M + r) = F(M) + F_{K-1}(r) + r,  M = (s+1)^i s^(K-i) <= R < (s+1)^(i+1)
//   s^(K-i-1), F(M) = i s (s+1)^(i-1) s^(K-i) + (K-i)(s-1)(s+1)^i s^(K-i-1)
// against the slice recursion F_K(R) = max_{a1} F_{K-1}(a1) + G(R-a1,a1) + R -
// a1 (the Lean function Fk).  Prints mismatches; none means the closed form
// equals Fk on the range. Build: g++ -O2 -std=c++17 -o cube_order_defect
// src/cube_order_defect.cpp Usage: ./cube_order_defect KMAX RMAX
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
ll ip(ll b, int e) {
    ll r = 1;
    while (e-- > 0)
        r *= b;
    return r;
}
vector<vector<ll>> Fs; // slice recursion
ll cube(int K, ll R) {
    if (R == 0)
        return 0;
    if (K == 1)
        return R - 1;
    for (ll s = 1;; s++)
        for (int i = 0; i < K; i++) {
            ll M = ip(s + 1, i) * ip(s, K - i),
               Mn = ip(s + 1, i + 1) * ip(s, K - i - 1);
            if (M <= R && R < Mn) {
                ll FM = (i ? i * s * ip(s + 1, i - 1) * ip(s, K - i) : 0) +
                        (ll)(K - i) * (s - 1) * ip(s + 1, i) * ip(s, K - i - 1);
                return FM + cube(K - 1, R - M) + (R - M);
            }
        }
}
int main(int argc, char **argv) {
    if (argc != 3 || atoi(argv[1]) < 1 || atoi(argv[2]) < 1) {
        fprintf(stderr, "usage: %s KMAX RMAX (KMAX>=1, RMAX>=1)\n", argv[0]);
        return 2;
    }
    int KM = atoi(argv[1]), RM = atoi(argv[2]);
    Fs.assign(KM + 1, vector<ll>(RM + 1, 0));
    for (int R = 1; R <= RM; R++)
        Fs[1][R] = R - 1;
    for (int K = 2; K <= KM; K++)
        for (int R = 1; R <= RM; R++) {
            vector<vector<ll>> G(R + 1, vector<ll>(R + 1, LLONG_MIN));
            for (int c = 0; c <= R; c++)
                G[0][c] = 0;
            for (int m = 1; m <= R; m++)
                for (int c = 1; c <= R; c++) {
                    ll b = G[m][c - 1];
                    if (c <= m && G[m - c][c] != LLONG_MIN)
                        b = max(b, Fs[K - 1][c] + G[m - c][c]);
                    G[m][c] = b;
                }
            ll best = LLONG_MIN;
            for (int a1 = 1; a1 <= R; a1++)
                if (G[R - a1][a1] != LLONG_MIN)
                    best = max(best, Fs[K - 1][a1] + G[R - a1][a1] + R - a1);
            Fs[K][R] = best;
        }
    long bad = 0;
    for (int K = 1; K <= KM; K++)
        for (int R = 1; R <= RM; R++)
            if (cube(K, R) != Fs[K][R]) {
                if (bad++ < 10)
                    printf("MISMATCH K=%d R=%d cube=%lld slice=%lld\n", K, R,
                           cube(K, R), Fs[K][R]);
            }
    printf("K<=%d R<=%d: %ld mismatches\n", KM, RM, bad);
}
