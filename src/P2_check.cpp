// P2(N,I,H,D,x): sigma_N(H*I + D + x) <= I + H*sigma_{N-1}(I) + sigma_{N-1}(D)
// + sigma_{N-1}(x)
//   for I closed in dim N-1, F = cl*(I)-I, H>=1, 0<=D<=H*F, 0<=x<I.   (P is the
//   case x=0.)
// Also: after greedy valid transfers (Lemma 2.3 moves on non-max slabs, cap =
// max slab), do normal forms have at most one slab smaller than I = int*(max)?
// Build: g++ -O2 -std=c++17 -o P2_check src/P2_check.cpp
// Usage: ./P2_check NMAX HMAX [RMAX_for_normal_form_test]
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
vector<vector<ll>> chainv;
ll ip(int n, ll m) {
    if (m <= 1)
        return 0;
    auto it = lower_bound(chainv[n].begin(), chainv[n].end(), m);
    return it == chainv[n].begin() ? 0 : *(it - 1);
}
ll clstar(int n, ll m) {
    auto it = find_if(chainv[n].begin(), chainv[n].end(),
                      [m](ll c) { return c > m; });
    return it == chainv[n].end() ? -1 : *it;
}
int main(int argc, char **argv) {
    int NM = atoi(argv[1]), HM = atoi(argv[2]);
    int RM = argc > 3 ? atoi(argv[3]) : 0;
    int MM = 3000;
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
    chainv.assign(NM + 1, {});
    for (int n = 1; n <= NM; n++) {
        set<ll> cs;
        for (ll K = 1; K <= 60; K++)
            for (int i = 0; i < n; i++) {
                ll v = ipow(K + 1, i) * ipow(K, n - i);
                if (v <= 100000)
                    cs.insert(v);
            }
        chainv[n] = vector<ll>(cs.begin(), cs.end());
    }
    for (int N = 2; N <= NM; N++) {
        long bad = 0, tot = 0;
        const auto &cl = chainv[N - 1];
        for (size_t k = 0; k + 1 < cl.size() && cl[k] < 120; k++) {
            ll I = cl[k], F = cl[k + 1] - I;
            for (int H = 1; H <= HM; H++)
                for (ll D = 0; D <= H * F; D++)
                    for (ll x = 0; x < I; x++) {
                        ll R = H * I + D + x;
                        if (R > MM)
                            continue;
                        tot++;
                        ll rhs = I + H * sg[N - 1][I] + (D ? sg[N - 1][D] : 0) +
                                 (x ? sg[N - 1][x] : 0);
                        if (sg[N][R] > rhs) {
                            if (bad++ < 3)
                                printf("P2 FAIL N=%d I=%lld F=%lld H=%d D=%lld "
                                       "x=%lld\n",
                                       N, I, F, H, D, x);
                        }
                    }
        }
        printf("N=%d: P2 tested %ld cases, failures %ld\n", N, tot, bad);
    }
    if (RM)
        for (int N = 3; N <= NM; N++) {
            long lists = 0, multiSmall = 0;
            for (int R = 2; R <= RM; R++) {
                vector<ll> cur;
                vector<vector<ll>> parts;
                function<void(ll, ll)> gen = [&](ll rem, ll cap) {
                    if (rem == 0) {
                        parts.push_back(cur);
                        return;
                    }
                    for (ll x = min(rem, cap); x >= 1; x--) {
                        cur.push_back(x);
                        gen(rem - x, x);
                        cur.pop_back();
                    }
                };
                gen(R, R);
                for (auto L : parts) {
                    bool moved = true;
                    while (moved) {
                        moved = false;
                        sort(L.rbegin(), L.rend());
                        ll mx = L[0];
                        for (size_t a = 1; a < L.size() && !moved; a++)
                            for (size_t b = 1; b < L.size() && !moved; b++) {
                                if (a == b || L[a] > L[b])
                                    continue;
                                ll x = L[a], y = L[b];
                                ll d =
                                    min(x - ip(N - 1, x), clstar(N - 1, y) - y);
                                if (d < 1 || y + d > mx)
                                    continue;
                                L[a] = x - d;
                                L[b] = y + d;
                                if (L[a] == 0)
                                    L.erase(L.begin() + a);
                                moved = true;
                            }
                    }
                    sort(L.rbegin(), L.rend());
                    lists++;
                    ll I = ip(N - 1, L[0]);
                    int small = static_cast<int>(count_if(
                        L.begin(), L.end(), [I](ll x) { return x < I; }));
                    if (small > 1) {
                        if (multiSmall++ < 3) {
                            printf("  >1 small slab: N=%d R=%d:", N, R);
                            for (ll x : L)
                                printf(" %lld", x);
                            printf("  (I=%lld)\n", I);
                        }
                    }
                }
            }
            printf("N=%d normal forms R<=%d: %ld lists, with >1 slab below I: "
                   "%ld\n",
                   N, RM, lists, multiSmall);
        }
}
