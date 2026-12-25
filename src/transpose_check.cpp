// Step 1.3 gate (axis swap). For a partition L of R into H positive parts
// (slabs of an N-dim set, each a size in dim N-1) with max a0 and edge
// parameter s of a0 (a0-1 in shell [chain(d s+j), ...), d=N-1), when H > s+1
// define L^T_c = sum_z alpha^{(N-1)}_c(a_z). Checks: length(L^T) <= s+1 (< H)
// and Phi_N(L^T) <= Phi_N(L), Phi = max + sum sigma_{N-1}. Build: g++ -O2
// -std=c++17 -o transpose_check src/transpose_check.cpp ; usage: N RMAX
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
ll ipw(ll b, int e) {
    ll r = 1;
    while (e-- > 0)
        r *= b;
    return r;
}
ll chainSize(int n, ll t) {
    ll s = t / n;
    int i = static_cast<int>(t % n);
    return ipw(s + 1, i) * ipw(s, n - i);
}
ll chainIdx(int n, ll m) {
    ll t = 0;
    for (ll u = 0; u <= n * (m + 1); u++)
        if (chainSize(n, u) <= m)
            t = u;
    return t;
}
ll boxSigma(int n, ll s, int i) {
    ll r = 0;
    if (i > 0)
        r += (ll)i * ipw(s + 1, i - 1) * ipw(s, n - i);
    r += (ll)(n - i) * ipw(s + 1, i) * (n - i - 1 >= 0 ? ipw(s, n - i - 1) : 1);
    return r;
}
ll sigma(int n, ll m) {
    if (m == 0)
        return 0;
    if (n == 1)
        return 1;
    ll t = chainIdx(n, m);
    return boxSigma(n, t / n, static_cast<int>(t % n)) +
           sigma(n - 1, m - chainSize(n, t));
}
// alpha for dimension D (>=1): slice c along coordinate 1 of the m-prefix
ll alpha(int D, ll c, ll m) {
    if (m == 0)
        return 0;
    if (D == 1)
        return c < m ? 1 : 0;
    int n = D;
    ll t = chainIdx(n, m), s = t / n;
    int i = static_cast<int>(t % n);
    ll B = chainSize(n, t);
    if (i == 0) {
        if (c < s)
            return ipw(s, n - 1);
        if (c == s)
            return m - B;
        return 0;
    }
    return c <= s ? B / (s + 1) + alpha(D - 1, c, m - B) : 0;
}
ll phi(int n, const vector<ll> &L) {
    ll mx = 0, t = 0;
    for (ll a : L) {
        mx = max(mx, a);
        t += sigma(n - 1, a);
    }
    return mx + t;
}
int N;
ll bad = 0, tot = 0, badlen = 0;
void rec(ll rem, ll mx, vector<ll> &L) {
    if (rem == 0) {
        ll a0 = L[0];
        int d = N - 1;
        ll u = a0 >= 2 ? chainIdx(d, a0 - 1) : 0;
        ll s = u / d;
        int H = static_cast<int>(L.size());
        if (a0 < 2 || H <= s + 1)
            return;
        tot++;
        vector<ll> T;
        for (ll c = 0; c <= a0 + 2; c++) {
            ll b = accumulate(L.begin(), L.end(), 0LL, [&](ll acc, ll a) {
                return acc + alpha(d, c, a);
            });
            if (b > 0)
                T.push_back(b);
        }
        if ((ll)T.size() > s + 1) {
            badlen++;
        }
        if (phi(N, T) > phi(N, L)) {
            if (bad++ < 5) {
                printf("FAIL L=");
                for (ll a : L)
                    printf("%lld ", a);
                printf(" T=");
                for (ll a : T)
                    printf("%lld ", a);
                printf("\n");
            }
        }
        return;
    }
    for (ll a = min(rem, mx); a >= 1; a--) {
        L.push_back(a);
        rec(rem - a, a, L);
        L.pop_back();
    }
}
int main(int argc, char **v) {
    if (argc != 3 || atoi(v[1]) < 2 || atoi(v[2]) < 2) {
        fprintf(stderr, "usage: %s N RMAX (N>=2, RMAX>=2)\n", v[0]);
        return 2;
    }
    N = atoi(v[1]);
    int RM = atoi(v[2]);
    for (int R = 2; R <= RM; R++) {
        vector<ll> L;
        rec(R, R, L);
    }
    printf("N=%d R<=%d lists(H>s+1)=%lld  Phi-fail=%lld  len-fail=%lld\n", N,
           RM, tot, bad, badlen);
    return (bad || badlen) ? 1 : 0;
}
