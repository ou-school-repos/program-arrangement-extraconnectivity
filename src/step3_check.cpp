// Section 5 / Step 3 in arithmetic form. For a slab list L (sorted, max a0) in
// dimension N with all slabs in the shell [I, a0] of a0 (I = int*(a0) in dim
// N-1, closed), put d_z = m_z - I, D = sum d_z. Theorem 2.4 in dim N-1 gives
// Phi(L) >= Psi := I + H*sigma_{N-1}(I) + sigma_{N-1}(D).  Question: when is
// Psi >= sigma_N(R)? Reports, over all such lists, the failures of Psi >=
// sigma_N(R) classified by whether D <= I. Build: g++ -O2
// -std=c++17 -o step3_check src/step3_check.cpp Usage: ./step3_check N RMAX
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
int main(int argc, char **argv) {
    if (argc != 3 || atoi(argv[1]) < 2 || atoi(argv[2]) < 2) {
        fprintf(stderr, "usage: %s N RMAX (N>=2, RMAX>=2)\n", argv[0]);
        return 2;
    }
    int N = atoi(argv[1]), RM = atoi(argv[2]);
    sg.assign(N + 1, vector<ll>(RM + 2, 0));
    for (int m = 1; m <= RM + 1; m++)
        sg[1][m] = 1;
    for (int n = 2; n <= N; n++)
        for (int m = 1; m <= RM + 1; m++) {
            ll K;
            int i;
            ll M;
            decomp(n, m, K, i, M);
            sg[n][m] = boxSigma(n, K, i) + sg[n - 1][m - M];
        }
    const ll cutoff = 4LL * (RM + 2);
    auto powCap = [&](ll b, int e) {
        ll r = 1;
        for (int j = 0; j < e; j++) {
            if (r > cutoff / b)
                return cutoff + 1;
            r *= b;
        }
        return r;
    };
    chainv.assign(N + 1, {});
    for (int n = 1; n <= N; n++) {
        set<ll> cs;
        // v = (K+1)^i K^(n-i) >= K^n; stop once K^n exceeds the cutoff.
        for (ll K = 1; K <= RM + 2; K++) {
            if (powCap(K, n) > cutoff)
                break;
            for (int i = 0; i < n; i++) {
                ll a = powCap(K + 1, i);
                ll b = powCap(K, n - i);
                if (b > cutoff || a > cutoff / b)
                    continue;
                ll v = a * b;
                if (v <= cutoff)
                    cs.insert(v);
            }
        }
        chainv[n] = vector<ll>(cs.begin(), cs.end());
    }
    long tot = 0, failDle = 0, failDgt = 0, okDgt = 0, totDle = 0;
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
        for (const auto &L : parts) {
            ll a0 = L[0];
            if (a0 < 2)
                continue;
            ll I = ip(N - 1, a0);
            if (I < 1)
                continue;
            bool ok = true;
            for (ll x : L)
                if (x < I)
                    ok = false;
            if (!ok)
                continue;
            tot++;
            ll H = L.size(), D = R - H * I;
            ll psi = I + H * sg[N - 1][I] + (D > 0 ? sg[N - 1][D] : 0);
            bool holds = psi >= sg[N][R];
            if (D <= I) {
                totDle++;
                if (!holds)
                    failDle++;
            } else {
                if (holds)
                    okDgt++;
                else
                    failDgt++;
            }
        }
    }
    printf("N=%d R<=%d: lists in a common shell=%ld; with D<=I: %ld "
           "(Psi>=sigma_N fails in %ld); with D>I: holds %ld, fails %ld\n",
           N, RM, tot, totDle, failDle, okDgt, failDgt);
}
