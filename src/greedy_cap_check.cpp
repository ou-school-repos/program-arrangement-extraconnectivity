// Is the greedy partition (c,...,c, r mod c) optimal for  min sum
// sigma_d(parts), parts <= c, sum = r ? (If yes for all caps c, Lev-Rudnev
// Thm 2.4 reduces to a one-parameter inequality.) Build: g++ -O2 -std=c++17 -o
// greedy_cap_check src/greedy_cap_check.cpp Usage: ./greedy_cap_check DMAX RMAX
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
vector<vector<ll>> sg;
ll ipow(ll b, int e) {
    ll r = 1;
    while (e-- > 0)
        r *= b;
    return r;
}
ll boxSigma(int n, ll K, int i) {
    ll s = 0;
    if (i > 0)
        s += (ll)i * ipow(K + 1, i - 1) * ipow(K, n - i);
    s += (ll)(n - i) * ipow(K + 1, i) * ipow(K, n - i - 1);
    return s;
}
void decomp(int n, ll m, ll &K, int &i, ll &M) {
    for (K = 1;; K++)
        if (ipow(K, n) > m) {
            K--;
            break;
        }
    for (i = 0; i < n; i++)
        if (m < ipow(K + 1, i + 1) * ipow(K, n - i - 1)) {
            M = ipow(K + 1, i) * ipow(K, n - i);
            return;
        }
}
int main(int argc, char **argv) {
    if (argc != 3 || atoi(argv[1]) < 1 || atoi(argv[2]) < 1) {
        fprintf(stderr, "usage: %s DMAX RMAX (DMAX>=1, RMAX>=1)\n", argv[0]);
        return 2;
    }
    int DM = atoi(argv[1]), RM = atoi(argv[2]);
    sg.assign(DM + 2, vector<ll>(RM + 2, 0));
    for (int m = 1; m <= RM; m++)
        sg[1][m] = 1;
    for (int n = 2; n <= DM; n++)
        for (int m = 1; m <= RM; m++) {
            ll K;
            int i;
            ll M;
            decomp(n, m, K, i, M);
            sg[n][m] = boxSigma(n, K, i) + sg[n - 1][m - M];
        }
    for (int d = 1; d <= DM; d++) {
        vector<vector<ll>> H(RM + 1, vector<ll>(RM + 1, LLONG_MAX / 4));
        for (int c = 0; c <= RM; c++)
            H[0][c] = 0;
        for (int r = 1; r <= RM; r++)
            for (int c = 1; c <= RM; c++) {
                ll b = H[r][c - 1];
                if (c <= r)
                    b = min(b, sg[d][c] + H[r - c][c]);
                H[r][c] = b;
            }
        long bad = 0, tot = 0, firstR = -1, firstC = -1;
        for (int r = 1; r <= RM; r++)
            for (int c = 1; c <= r; c++) {
                ll greedy =
                    (ll)(r / c) * sg[d][c] + ((r % c) ? sg[d][r % c] : 0);
                tot++;
                if (H[r][c] != greedy) {
                    if (bad++ == 0) {
                        firstR = r;
                        firstC = c;
                    }
                }
            }
        printf("d=%d r,c<=%d: greedy-not-optimal in %ld of %ld cases (first "
               "r=%ld c=%ld)\n",
               d, RM, bad, tot, firstR, firstC);
    }
}
