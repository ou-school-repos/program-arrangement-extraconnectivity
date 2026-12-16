// Test of an induction-on-R route to Lev-Rudnev Thm 2.4 (defect form).
// c_K(R) = K R - sigma_K(R). For a partition (a_1>=...>=a_q) of R let
//   V_K(list) = sum c_K(a_i) + R - a_1       (claim: V_K(list) <= c_{K+1}(R)).
// Unit removal: shrink part j by one (drop it if it hits 0). Test whether for
// every partition
//   min_j [V(list) - V(list minus a point of part j)]  <=  d_{K+1}(R) =
//   c_{K+1}(R) - c_{K+1}(R-1).
// Also reports which removal choices (smallest part / largest part / any)
// always work. Build: g++ -O2 -std=c++17 -o unit_removal_check
// src/unit_removal_check.cpp Usage: ./unit_removal_check KMAX RMAX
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
ll c(int K, ll R) { return R == 0 ? 0 : K * R - sg[K][R]; }
int KM, RM;
ll V(int K, const vector<int> &a) {
    ll R = 0, mx = 0, s = 0;
    for (int x : a) {
        R += x;
        mx = max<ll>(mx, x);
        s += c(K, x);
    }
    return s + R - mx;
}
long long viol = 0, tot = 0, failSmall = 0, failLarge = 0;
void check(int K, const vector<int> &a, int R) {
    // a is nonincreasing partition of R
    ll v = V(K, a);
    tot++;
    ll best = LLONG_MAX, dsmall = 0, dlarge = 0;
    for (size_t j = 0; j < a.size(); j++) {
        if (j > 0 && a[j] == a[j - 1])
            continue;
        vector<int> b = a;
        b[j]--;
        if (b[j] == 0)
            b.erase(b.begin() + j);
        ll d = v - V(K, b);
        best = min(best, d);
        if (j == a.size() - 1 || a[j] == a.back())
            dsmall = d;
        if (j == 0)
            dlarge = d;
    }
    ll dk = c(K + 1, R) - c(K + 1, R - 1);
    if (best > dk) {
        if (viol++ < 8) {
            printf("VIOL K=%d R=%d best=%lld d=%lld list:", K, R, best, dk);
            for (int x : a)
                printf(" %d", x);
            puts("");
        }
    }
    if (dsmall > dk)
        failSmall++;
    if (dlarge > dk)
        failLarge++;
}
void gen(int K, int R, int rem, int cap, vector<int> &a) {
    if (rem == 0) {
        check(K, a, R);
        return;
    }
    for (int x = min(rem, cap); x >= 1; x--) {
        a.push_back(x);
        gen(K, R, rem - x, x, a);
        a.pop_back();
    }
}
int main(int, char **argv) {
    KM = atoi(argv[1]);
    RM = atoi(argv[2]);
    sg.assign(KM + 2, vector<ll>(RM + 2, 0));
    for (int m = 1; m <= RM; m++)
        sg[1][m] = 1;
    for (int n = 2; n <= KM + 1; n++)
        for (int m = 1; m <= RM; m++) {
            ll K;
            int i;
            ll M;
            decomp(n, m, K, i, M);
            sg[n][m] = boxSigma(n, K, i) + sg[n - 1][m - M];
        }
    for (int K = 1; K <= KM; K++) {
        viol = tot = failSmall = failLarge = 0;
        for (int R = 2; R <= RM; R++) {
            vector<int> a;
            gen(K, R, R, R, a);
        }
        printf("K=%d R<=%d partitions=%lld: exists-j violations=%lld, "
               "smallest-part-fails=%lld, largest-part-fails=%lld\n",
               K, RM, tot, viol, failSmall, failLarge);
    }
}
