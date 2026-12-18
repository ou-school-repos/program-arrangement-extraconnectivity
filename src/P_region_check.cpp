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
int main(int argc, char **argv) {
    if (argc != 3 || atoi(argv[1]) < 2 || atoi(argv[2]) < 1) {
        fprintf(stderr, "usage: %s NMAX HMAX (NMAX>=2, HMAX>=1)\n", argv[0]);
        return 2;
    }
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
            for (ll K = 1; ipow(K, d) <= MM; K++)
                for (int i = 0; i < d; i++) {
                    ll v = ipow(K + 1, i) * ipow(K, d - i);
                    if (v <= MM)
                        cs.insert(v);
                }
            cl.assign(cs.begin(), cs.end());
        }
        long viol = 0, skipped = 0, checked = 0, noFail = 0, failBeyond = 0;
        ll minViolOverF = LLONG_MAX;
        for (size_t k = 0; k + 1 < cl.size(); k++) {
            ll I = cl[k], F = cl[k + 1] - I;
            for (int H = 1; H <= HM; H++) {
                // The scan covers D <= MM - H*I; the claim needs D <= H*F.
                if (H * (I + F) > MM) {
                    skipped++;
                    continue;
                }
                checked++;
                bool anyFail = false;
                for (ll D = 0; H * I + D <= MM; D++) {
                    ll lhs = sg[N][H * I + D],
                       rhs = I + H * sg[N - 1][I] + (D > 0 ? sg[N - 1][D] : 0);
                    if (lhs > rhs) { // first violation in D for this (I,H)
                        anyFail = true;
                        minViolOverF = min(minViolOverF, D - H * F);
                        if (D <= H * F) {
                            viol++;
                            printf("BAD N=%d I=%lld F=%lld H=%d: first failing "
                                   "D=%lld <= H*F=%lld\n",
                                   N, I, F, H, D, H * F);
                        } else {
                            failBeyond++;
                        }
                        break;
                    }
                }
                if (!anyFail)
                    noFail++;
            }
        }
        printf("N=%d: (I,H) pairs fully checked for D<=H*F: %ld; violations: "
               "%ld; holds: %ld (first failure beyond H*F: %ld, no failure "
               "through scan MM-H*I: %ld)",
               N, checked, viol, checked - viol, failBeyond, noFail);
        if (minViolOverF != LLONG_MAX)
            printf("; min (firstFail - H*F) over pairs with a failure = %lld",
                   minViolOverF);
        else
            printf("; no failing D observed");
        if (skipped)
            printf("  (%ld (I,H) pairs skipped: H*(I+F) exceeds scan MM=%d; "
                   "D<=H*F not checked)",
                   skipped, MM);
        printf("\n");
    }
}
