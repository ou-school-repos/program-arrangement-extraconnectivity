// Arithmetic checks for the Lev-Rudnev theory (Discrete Compute Geom 60
// (2018)):
//  sigma_n(m) from recursion (9); Lemma 2.3' (i)(ii)(iii); Theorem 2.4
//  (partition inequality) sigma_n(sum m_i) <= sum sigma_{n-1}(m_i) + max m_i
//  (checked via the Fb form with a partition DP).
// Build: g++ -O2 -std=c++17 -o lev_rudnev_arith_check
// src/lev_rudnev_arith_check.cpp Usage: ./lev_rudnev_arith_check NMAX MMAX
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int NM, MM;
vector<vector<ll>> sg;
ll ipow(ll b, int e) {
    ll r = 1;
    while (e-- > 0)
        r *= b;
    return r;
}
// decompose m>=1 in dimension n: K>=1, i in [0,n-1], M=(K+1)^i K^(n-i) <= m <
// (K+1)^(i+1) K^(n-i-1)
bool decomp(int n, ll m, ll &K, int &i, ll &M) {
    for (K = 1;; K++) {
        if (ipow(K, n) > m) {
            K--;
            break;
        }
    }
    if (K < 1)
        return false;
    for (i = 0; i < n; i++) {
        ll hi = ipow(K + 1, i + 1) * ipow(K, n - i - 1);
        if (m < hi) {
            M = ipow(K + 1, i) * ipow(K, n - i);
            return true;
        }
    }
    return false;
}
ll boxSigma(int n, ll K, int i) {
    ll s = 0;
    if (i > 0)
        s += (ll)i * ipow(K + 1, i - 1) * ipow(K, n - i);
    s += (ll)(n - i) * ipow(K + 1, i) * ipow(K, n - i - 1);
    return s;
}
int main(int argc, char **argv) {
    if (argc != 3 || atoi(argv[1]) < 1 || atoi(argv[2]) < 1) {
        fprintf(stderr, "usage: %s NMAX MMAX (NMAX>=1, MMAX>=1)\n", argv[0]);
        return 2;
    }
    NM = atoi(argv[1]);
    MM = atoi(argv[2]);
    sg.assign(NM + 1, vector<ll>(MM + 1, 0));
    for (int m = 1; m <= MM; m++)
        sg[1][m] = 1;
    vector<vector<char>> closed(NM + 1, vector<char>(MM + 1, 0));
    for (int n = 2; n <= NM; n++)
        for (int m = 1; m <= MM; m++) {
            ll K;
            int i;
            ll M;
            decomp(n, m, K, i, M);
            sg[n][m] = boxSigma(n, K, i) + sg[n - 1][m - M];
            if (m == M)
                closed[n][m] = 1;
        }
    for (int m = 1; m <= MM; m++)
        closed[1][m] = 1; // every I_1(m) is a closed segment (box 1-dim)
    ll bad = 0;
    // (iii) sigma_n(m) > sigma_{n-1}(m)
    for (int n = 2; n <= NM; n++)
        for (int m = 1; m <= MM; m++)
            if (!(sg[n][m] > sg[n - 1][m])) {
                if (bad++ < 5)
                    printf("23iii fail n=%d m=%d\n", n, m);
            }
    // (ii) subadditivity strict
    for (int n = 1; n <= NM; n++)
        for (int a = 1; a <= MM; a++)
            for (int b = a; a + b <= MM; b++)
                if (!(sg[n][a + b] < sg[n][a] + sg[n][b])) {
                    if (bad++ < 5)
                        printf("23ii fail n=%d %d %d\n", n, a, b);
                }
    // (i) l1<=m1<=m2<=l2, m1+m2=l1+l2, I(l2) closed
    for (int n = 2; n <= NM; n++)
        for (int l2 = 1; l2 <= MM; l2++)
            if (closed[n][l2])
                for (int m2 = 1; m2 <= l2; m2++)
                    for (int m1 = 1; m1 <= m2; m1++) {
                        int l1 = m1 + m2 - l2;
                        if (l1 < 0 || l1 > m1)
                            continue;
                        if (!(sg[n][l1] + sg[n][l2] <= sg[n][m1] + sg[n][m2])) {
                            if (bad++ < 5)
                                printf("23i fail n=%d l2=%d m1=%d m2=%d\n", n,
                                       l2, m1, m2);
                        }
                    }
    printf("Lemma 2.3' checked, failures so far: %lld\n", bad);
    // Theorem 2.4 (Fb form): sigma_n(m) <= min_{a} sigma_{n-1}(a) + H(m-a,a) +
    // a
    for (int n = 2; n <= NM; n++) {
        vector<vector<ll>> H(MM + 1, vector<ll>(MM + 1, LLONG_MAX / 4));
        for (int c = 0; c <= MM; c++)
            H[0][c] = 0;
        for (int r = 1; r <= MM; r++)
            for (int c = 1; c <= MM; c++) {
                ll b = H[r][c - 1];
                if (c <= r)
                    b = min(b, sg[n - 1][c] + H[r - c][c]);
                H[r][c] = b;
            }
        ll nb = 0;
        for (int m = 1; m <= MM; m++)
            for (int a = 1; a <= m; a++) {
                ll rhs = sg[n - 1][a] + H[m - a][a] + a;
                if (sg[n][m] > rhs) {
                    if (nb++ < 5)
                        printf("Thm2.4 FAIL n=%d m=%d a=%d: %lld > %lld\n", n,
                               m, a, sg[n][m], rhs);
                }
            }
        printf("Thm 2.4 n=%d, m<=%d: %lld failures\n", n, MM, nb);
        bad += nb;
    }
    printf("total failures: %lld\n", bad);
    return bad ? 1 : 0;
}
