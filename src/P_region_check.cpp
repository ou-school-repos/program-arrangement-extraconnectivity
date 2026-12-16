// Arithmetic statement P(N,I,H,D):  sigma_N(H*I + D) <= I + H*sigma_{N-1}(I) +
// sigma_{N-1}(D), I a closed size in dimension N-1, H>=1, D>=0.  Find for which
// D it holds (D range, relative to F = cl*(I)-I). Build: g++ -O2 -std=c++17 -o
// P_region_check src/P_region_check.cpp Usage: ./P_region_check NMAX HMAX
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
int main(int, char **argv) {
    int NM = atoi(argv[1]), HM = atoi(argv[2]);
    int MM = 4000;
    sg.assign(NM + 1, vector<ll>(MM + 2, 0));
    for (int m = 1; m <= MM + 1; m++)
        sg[1][m] = 1;
    for (int n = 2; n <= NM; n++)
        for (int m = 1; m <= MM + 1; m++) {
            ll K;
            int i;
            ll M;
            decomp(n, m, K, i, M);
            sg[n][m] = boxSigma(n, K, i) + sg[n - 1][m - M];
        }
    for (int N = 2; N <= NM; N++) {
        // closed sizes in dim N-1
        vector<ll> cl;
        {
            set<ll> cs;
            int d = N - 1;
            for (ll K = 1; K <= 60; K++)
                for (int i = 0; i < d; i++) {
                    ll v = ipow(K + 1, i) * ipow(K, d - i);
                    if (v <= 400)
                        cs.insert(v);
                }
            cl.assign(cs.begin(), cs.end());
        }
        long viol = 0;
        ll minViolOverF = LLONG_MAX;
        for (size_t k = 0; k + 1 < cl.size(); k++) {
            ll I = cl[k], F = cl[k + 1] - I;
            for (int H = 1; H <= HM; H++) {
                for (ll D = 0; H * I + D <= MM; D++) {
                    ll lhs = sg[N][H * I + D],
                       rhs = I + H * sg[N - 1][I] + (D > 0 ? sg[N - 1][D] : 0);
                    if (lhs > rhs) { // first violation in D for this (I,H)
                        viol++;
                        if (D <= H * F)
                            printf("BAD N=%d I=%lld F=%lld H=%d: first failing "
                                   "D=%lld <= H*F=%lld\n",
                                   N, I, F, H, D, H * F);
                        minViolOverF = min(minViolOverF, D - H * F);
                        break;
                    }
                }
            }
        }
        printf("N=%d: (I,H) pairs with a failing D: %ld; min (firstFail - H*F) "
               "= %lld  [>0 means P holds for all D<=H*F]\n",
               N, viol, minViolOverF);
    }
}
